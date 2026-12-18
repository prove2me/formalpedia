-- Prove2me | solution 1 for JwsEddsaRom.rom_security
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T08:31:24.465863+00:00
-- url     : https://prove2.me/submissions/2c204fe2-f623-4baf-b4d3-f489ac9c9415

import Definitions.hex_76.hex_03.Def_JwsEddsaRom
import Mathlib.Algebra.Order.Chebyshev

/-! The general forking lemma (Bellare–Neven 2006), finite-sum part. -/

open scoped ENNReal
open CryptologyCity

namespace CCFork

section Comb

variable {H : Type*} {q : ℕ}

/-- `mix i v u` agrees with `v` below `i` and with `u` from `i` on. -/
def mix (i : Fin q) (v u : Fin q → H) : Fin q → H := fun j => if j < i then v j else u j

@[simp] lemma mix_mix_left (i : Fin q) (v u u' : Fin q → H) : mix i (mix i v u) u' = mix i v u' := by
  funext j; unfold mix; split_ifs <;> rfl

lemma mix_apply_self (i : Fin q) (v u : Fin q → H) : mix i v u i = u i := by
  simp [mix]

lemma swap_involutive (i : Fin q) :
    Function.Involutive fun vu : (Fin q → H) × (Fin q → H) => (mix i vu.1 vu.2, mix i vu.2 vu.1) := by
  rintro ⟨v, u⟩
  ext j <;> simp only [mix] <;> split_ifs <;> rfl

variable (μ : H → ℝ)

/-- Product weight. -/
def w (v : Fin q → H) : ℝ := ∏ j, μ (v j)

lemma w_swap (i : Fin q) (v u : Fin q → H) :
    w μ (mix i v u) * w μ (mix i u v) = w μ v * w μ u := by
  unfold w
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [mix]; split_ifs <;> ring

variable [Fintype H]

lemma sum_w (hμ : ∑ c, μ c = 1) : ∑ v : Fin q → H, w μ v = 1 := by
  unfold w
  rw [← Fintype.prod_sum (fun (_ : Fin q) c => μ c)]
  simp [hμ]

/-- Reindex a double sum by the suffix swap. -/
lemma sum_swap (i : Fin q) (F : (Fin q → H) → (Fin q → H) → ℝ) :
    ∑ v, ∑ u, w μ v * w μ u * F (mix i v u) (mix i u v) = ∑ v, ∑ u, w μ v * w μ u * F v u := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ((swap_involutive i).toPerm _) _ _ fun vu => ?_
  simp only [Function.Involutive.coe_toPerm]
  rw [← w_swap μ i vu.1 vu.2]

/-- Key inequality of the forking lemma: running twice with a common prefix (below `i`)
succeeds at least as often as the square of one run. -/
lemma fork_key (hμ0 : ∀ c, 0 ≤ μ c) (hμ : ∑ c, μ c = 1) (i : Fin q) (f : (Fin q → H) → ℝ) :
    (∑ v, w μ v * f v) ^ 2 ≤ ∑ v, ∑ u, w μ v * w μ u * (f v * f (mix i v u)) := by
  have hw0 : ∀ v : Fin q → H, 0 ≤ w μ v := fun v => Finset.prod_nonneg fun j _ => hμ0 _
  have h1 := sum_w μ (q := q) hμ
  set g : (Fin q → H) → ℝ := fun v => ∑ u, w μ u * f (mix i v u)
  have hg : ∀ v u, g (mix i v u) = g v := fun v u => by simp [g]
  -- `Σ w f = Σ w g`
  have hp : ∑ v, w μ v * f v = ∑ v, w μ v * g v := by
    have := sum_swap μ i fun v _ => f v
    calc ∑ v, w μ v * f v = ∑ v, ∑ u, w μ v * w μ u * f v := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← Finset.sum_mul, ← Finset.mul_sum, h1, mul_one]
      _ = ∑ v, ∑ u, w μ v * w μ u * f (mix i v u) := this.symm
      _ = ∑ v, w μ v * g v := by
          refine Finset.sum_congr rfl fun v _ => ?_
          simp only [g, Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
  -- the double sum equals `Σ w g²`
  have hq : ∑ v, ∑ u, w μ v * w μ u * (f v * f (mix i v u)) = ∑ v, w μ v * g v ^ 2 := by
    have hfg : ∑ v, ∑ u, w μ v * w μ u * (f v * f (mix i v u)) = ∑ v, w μ v * (f v * g v) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [g, Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
    have := sum_swap μ i fun v _ => f v * g v
    simp only [hg] at this
    rw [hfg]
    calc ∑ v, w μ v * (f v * g v) = ∑ v, ∑ u, w μ v * w μ u * (f v * g v) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← Finset.sum_mul, ← Finset.mul_sum, h1, mul_one]
      _ = ∑ v, ∑ u, w μ v * w μ u * (f (mix i v u) * g v) := this.symm
      _ = ∑ v, w μ v * g v ^ 2 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          simp only [g, sq, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun u _ => by ring
  rw [hp, hq]
  -- Jensen: `(Σ w g)² ≤ Σ w g²` since `Σ w = 1`
  set m := ∑ v, w μ v * g v
  have h0 : 0 ≤ ∑ v, w μ v * (g v - m) ^ 2 :=
    Finset.sum_nonneg fun v _ => mul_nonneg (hw0 v) (sq_nonneg _)
  have hexp : ∑ v, w μ v * (g v - m) ^ 2 = ∑ v, w μ v * g v ^ 2 - m ^ 2 := by
    have : ∀ v, w μ v * (g v - m) ^ 2 = w μ v * g v ^ 2 - 2 * m * (w μ v * g v) + m ^ 2 * w μ v :=
      fun v => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1]
    ring
  linarith

/-- The collision term: a fresh `u` repeats the `i`-th coordinate with probability at most
`κ` when every `μ c ≤ κ`. -/
lemma collision_le [DecidableEq H] (hμ0 : ∀ c, 0 ≤ μ c) (hμ : ∑ c, μ c = 1) {κ : ℝ} (hκ : ∀ c, μ c ≤ κ)
    (i : Fin q) (f : (Fin q → H) → ℝ) (hf : ∀ v, 0 ≤ f v) :
    ∑ v, ∑ u, w μ v * w μ u * (f v * if v i = u i then 1 else 0) ≤ κ * ∑ v, w μ v * f v := by
  have hw0 : ∀ v : Fin q → H, 0 ≤ w μ v := fun v => Finset.prod_nonneg fun j _ => hμ0 _
  -- `Σ_u w u [u i = c] = μ c`
  have hmarg : ∀ c, ∑ u : Fin q → H, w μ u * (if c = u i then 1 else 0) = μ c := by
    intro c
    have : ∀ u : Fin q → H, w μ u * (if c = u i then 1 else 0) =
        ∏ j, (if j = i then μ (u j) * (if c = u j then 1 else 0) else μ (u j)) := by
      intro u
      unfold w
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      simp only [if_true]
      rw [Finset.prod_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)]
      ring
    simp only [this]
    rw [← Fintype.prod_sum (fun j c' => if j = i then μ c' * (if c = c' then 1 else 0) else μ c')]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hrest : ∀ j ∈ Finset.univ.erase i,
        (∑ c', if j = i then μ c' * (if c = c' then 1 else 0) else μ c') = 1 :=
      fun j hj => by simp [Finset.ne_of_mem_erase hj, hμ]
    rw [Finset.prod_congr rfl hrest]
    simp [mul_ite, Finset.sum_ite_eq]
  calc ∑ v, ∑ u, w μ v * w μ u * (f v * if v i = u i then 1 else 0)
      = ∑ v, w μ v * f v * μ (v i) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← hmarg (v i), Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by ring
    _ ≤ ∑ v, w μ v * f v * κ :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hκ _) (mul_nonneg (hw0 v) (hf v))
    _ = κ * ∑ v, w μ v * f v := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring

/-- The forking inequality for one fixed input: with `A` the probability that `J` returns an index
and `F` the probability that a rerun on a common prefix returns the same index `i` with a
different `i`-th coordinate, `A² / q - κ A ≤ F`. -/
lemma fork_omega [DecidableEq H] (hμ0 : ∀ c, 0 ≤ μ c) (hμ : ∑ c, μ c = 1) {κ : ℝ}
    (hκ : ∀ c, μ c ≤ κ) (J : (Fin q → H) → Option (Fin q)) :
    (∑ v, w μ v * (if (J v).isSome then 1 else 0)) ^ 2 / q -
        κ * ∑ v, w μ v * (if (J v).isSome then 1 else 0) ≤
      ∑ v, ∑ u, w μ v * w μ u *
        (match J v with
         | none => 0
         | some i => if J (mix i v u) = some i ∧ v i ≠ u i then 1 else 0) := by
  have hw0 : ∀ v : Fin q → H, 0 ≤ w μ v := fun v => Finset.prod_nonneg fun j _ => hμ0 _
  let fi : Fin q → (Fin q → H) → ℝ := fun i v => if J v = some i then 1 else 0
  let p : Fin q → ℝ := fun i => ∑ v, w μ v * fi i v
  have hA : ∑ v, w μ v * (if (J v).isSome then 1 else 0) = ∑ i, p i := by
    simp only [p]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    simp only [fi]
    rcases J v with _ | i0 <;> simp
  have hF : ∀ v u, (match J v with
         | none => (0 : ℝ)
         | some i => if J (mix i v u) = some i ∧ v i ≠ u i then 1 else 0) =
      ∑ i, (fi i v * fi i (mix i v u) - fi i v * fi i (mix i v u) * if v i = u i then 1 else 0) := by
    intro v u
    simp only [fi]
    rcases hJ : J v with _ | i0
    · simp
    · rw [Finset.sum_eq_single i0]
      · simp only [if_true]
        by_cases h1 : J (mix i0 v u) = some i0 <;> by_cases h2 : v i0 = u i0 <;> simp [h1, h2]
      · intro i _ hi; simp [Ne.symm hi]
      · simp
  have hsplit : ∑ v, ∑ u, w μ v * w μ u *
        (match J v with
         | none => 0
         | some i => if J (mix i v u) = some i ∧ v i ≠ u i then 1 else 0) =
      ∑ i, (∑ v, ∑ u, w μ v * w μ u * (fi i v * fi i (mix i v u)) -
        ∑ v, ∑ u, w μ v * w μ u * (fi i v * fi i (mix i v u) * if v i = u i then 1 else 0)) := by
    have e1 : ∀ i, (∑ v, ∑ u, w μ v * w μ u * (fi i v * fi i (mix i v u)) -
        ∑ v, ∑ u, w μ v * w μ u * (fi i v * fi i (mix i v u) * if v i = u i then 1 else 0)) =
        ∑ v, ∑ u, w μ v * w μ u * (fi i v * fi i (mix i v u) -
          fi i v * fi i (mix i v u) * if v i = u i then 1 else 0) := by
      intro i
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    simp only [e1, hF, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    conv_rhs => rw [Finset.sum_comm]
  have hterm : ∀ i, p i ^ 2 - κ * p i ≤
      ∑ v, ∑ u, w μ v * w μ u * (fi i v * fi i (mix i v u)) -
        ∑ v, ∑ u, w μ v * w μ u * (fi i v * fi i (mix i v u) * if v i = u i then 1 else 0) := by
    intro i
    have k1 := fork_key μ hμ0 hμ i (fi i)
    have k2 : ∑ v, ∑ u, w μ v * w μ u * (fi i v * fi i (mix i v u) * if v i = u i then 1 else 0) ≤
        κ * p i := by
      refine le_trans ?_ (collision_le μ hμ0 hμ hκ i (fi i) fun v => by simp only [fi]; split_ifs <;> norm_num)
      refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw0 v) (hw0 u))
      simp only [fi]; split_ifs <;> norm_num
    linarith
  rw [hsplit, hA]
  have hcs : (∑ i, p i) ^ 2 / q ≤ ∑ i, p i ^ 2 := by
    rcases Nat.eq_zero_or_pos q with hq | hq
    · subst hq; simp
    · rw [div_le_iff₀ (by exact_mod_cast hq)]
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := p)
      simpa [Finset.card_univ, Fintype.card_fin, mul_comm] using this
  calc (∑ i, p i) ^ 2 / q - κ * ∑ i, p i ≤ ∑ i, (p i ^ 2 - κ * p i) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; linarith
    _ ≤ _ := Finset.sum_le_sum fun i _ => hterm i

end Comb

/-! ## Lifting to distributions -/

lemma two_mul_le_sq_add_sq {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
  lift a to NNReal using ha
  lift b to NNReal using hb
  have : (2 * (a * b) : NNReal) ≤ a ^ 2 + b ^ 2 := by
    rw [← NNReal.coe_le_coe]; push_cast; nlinarith [sq_nonneg ((a : ℝ) - b)]
  exact_mod_cast this

/-- Jensen for `t ↦ t²` over a `PMF`, for `[0, 1]`-valued functions. -/
lemma sq_tsum_le {Ω : Type*} (ν : PMF Ω) (s : Ω → ℝ≥0∞) (hs : ∀ ω, s ω ≤ 1) :
    (∑' ω, ν ω * s ω) ^ 2 ≤ ∑' ω, ν ω * s ω ^ 2 := by
  have hsum : ∑' ω, ν ω = 1 := ν.tsum_coe
  have hfin : ∀ ω, s ω ≠ ⊤ := fun ω => ne_top_of_le_ne_top ENNReal.one_ne_top (hs ω)
  have hL : (∑' ω, ν ω * s ω) ^ 2 = ∑' ω, ∑' ω', ν ω * ν ω' * (s ω * s ω') := by
    rw [sq, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun ω => ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun ω' => by ring
  have hR1 : ∑' ω, ν ω * s ω ^ 2 = ∑' ω, ∑' ω', ν ω * ν ω' * s ω ^ 2 := by
    refine tsum_congr fun ω => ?_
    rw [show (fun ω' => ν ω * ν ω' * s ω ^ 2) = fun ω' => ν ω * s ω ^ 2 * ν ω' from
      funext fun ω' => by ring, ENNReal.tsum_mul_left, hsum, mul_one]
  have hR2 : ∑' ω, ν ω * s ω ^ 2 = ∑' ω, ∑' ω', ν ω * ν ω' * s ω' ^ 2 := by
    rw [hR1, ENNReal.tsum_comm]
    exact tsum_congr fun ω => tsum_congr fun ω' => by ring
  have h2 : (2 : ℝ≥0∞) * (∑' ω, ν ω * s ω) ^ 2 ≤ 2 * ∑' ω, ν ω * s ω ^ 2 := by
    calc (2 : ℝ≥0∞) * (∑' ω, ν ω * s ω) ^ 2
        = ∑' ω, ∑' ω', ν ω * ν ω' * (2 * (s ω * s ω')) := by
          rw [hL, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun ω => by
            rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun ω' => by ring
      _ ≤ ∑' ω, ∑' ω', ν ω * ν ω' * (s ω ^ 2 + s ω' ^ 2) :=
          ENNReal.tsum_le_tsum fun ω => ENNReal.tsum_le_tsum fun ω' =>
            by gcongr; exact two_mul_le_sq_add_sq (hfin ω) (hfin ω')
      _ = ∑' ω, ν ω * s ω ^ 2 + ∑' ω, ν ω * s ω ^ 2 := by
          nth_rewrite 2 [hR2]
          rw [hR1, ← ENNReal.tsum_add]
          exact tsum_congr fun ω => by rw [← ENNReal.tsum_add]; exact tsum_congr fun ω' => by ring
      _ = 2 * ∑' ω, ν ω * s ω ^ 2 := by rw [two_mul]
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h2


lemma iid_apply {α : Type*} (μ : PMF α) : ∀ (n : ℕ) (v : Fin n → α), iidPMF μ n v = ∏ j, μ (v j)
  | 0, v => by
    rw [iidPMF, PMF.pure_apply, if_pos (Subsingleton.elim _ _)]; simp
  | n + 1, v => by
    rw [iidPMF, PMF.bind_apply, tsum_eq_single (v 0)]
    · rw [PMF.bind_apply, tsum_eq_single (Fin.tail v)]
      · rw [PMF.pure_apply, if_pos (Fin.cons_self_tail v).symm, mul_one, iid_apply μ n,
          Fin.prod_univ_succ]
        rfl
      · intro w hw
        rw [PMF.pure_apply, if_neg, mul_zero]
        intro h; apply hw; rw [h, Fin.tail_cons]
    · intro a ha
      rw [PMF.bind_apply]
      refine mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun w => ?_)
      rw [PMF.pure_apply, if_neg, mul_zero]
      intro h; apply ha; rw [h, Fin.cons_zero]

lemma uniform_toReal_sum {H : Type*} [Fintype H] (C : Finset H) (hC : C.Nonempty) :
    ∑ c, (PMF.uniformOfFinset C hC c).toReal = 1 := by
  have h := (PMF.uniformOfFinset C hC).tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun c _ => PMF.apply_ne_top _ c), h, ENNReal.toReal_one]

lemma uniform_toReal_le {H : Type*} (C : Finset H) (hC : C.Nonempty) (c : H) :
    (PMF.uniformOfFinset C hC c).toReal ≤ 1 / C.card := by
  classical
  by_cases h : c ∈ C
  · rw [PMF.uniformOfFinset_apply_of_mem hC h, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      one_div]
  · rw [PMF.uniformOfFinset_apply_of_notMem hC h, ENNReal.toReal_zero]; positivity

lemma iid_toReal {H : Type*} (μ : PMF H) (n : ℕ) (v : Fin n → H) :
    (iidPMF μ n v).toReal = w (fun c => (μ c).toReal) v := by
  rw [iid_apply, ENNReal.toReal_prod]; rfl

/-- **General forking lemma** (Bellare–Neven 2006). -/
theorem general_forking {Ω H : Type*} [Fintype H] [DecidableEq H] (ν : PMF Ω) (C : Finset H)
    (hC : C.Nonempty) (q : ℕ) (J : Ω → (Fin q → H) → Option (Fin q)) :
    ((ν.bind fun ω => (iidPMF (PMF.uniformOfFinset C hC) q).map fun h => (J ω h).isSome)
        true).toReal *
      (((ν.bind fun ω => (iidPMF (PMF.uniformOfFinset C hC) q).map fun h => (J ω h).isSome)
        true).toReal / q - 1 / C.card) ≤
    ((ν.bind fun ω => (iidPMF (PMF.uniformOfFinset C hC) q).bind fun h =>
        (iidPMF (PMF.uniformOfFinset C hC) q).map fun h' =>
          match J ω h with
          | none => false
          | some i => decide (J ω (fun j => if j < i then h j else h' j) = some i ∧ h i ≠ h' i))
        true).toReal := by
  set μ := PMF.uniformOfFinset C hC
  set μr : H → ℝ := fun c => (μ c).toReal
  have hμ0 : ∀ c, 0 ≤ μr c := fun c => ENNReal.toReal_nonneg
  have hμ1 : ∑ c, μr c = 1 := uniform_toReal_sum C hC
  have hκ : ∀ c, μr c ≤ 1 / C.card := uniform_toReal_le C hC
  -- per-input acceptance and forking probabilities
  set a : Ω → ℝ≥0∞ := fun ω => ((iidPMF μ q).map fun h => (J ω h).isSome) true
  set f : Ω → ℝ≥0∞ := fun ω => ((iidPMF μ q).bind fun h => (iidPMF μ q).map fun h' =>
          match J ω h with
          | none => false
          | some i => decide (J ω (fun j => if j < i then h j else h' j) = some i ∧ h i ≠ h' i))
        true
  have ha1 : ∀ ω, a ω ≤ 1 := fun ω => PMF.coe_le_one _ _
  have hf1 : ∀ ω, f ω ≤ 1 := fun ω => PMF.coe_le_one _ _
  have haR : ∀ ω, (a ω).toReal = ∑ v, w μr v * (if (J ω v).isSome then 1 else 0) := by
    intro ω
    simp only [a, PMF.map_apply, tsum_fintype]
    rw [ENNReal.toReal_sum (fun v _ => by split_ifs <;> simp [PMF.apply_ne_top])]
    refine Finset.sum_congr rfl fun v _ => ?_
    rcases (J ω v).isSome with _ | _ <;> simp [iid_toReal, μr]
  have hfR : ∀ ω, (f ω).toReal = ∑ v, ∑ u, w μr v * w μr u *
      (match J ω v with
       | none => 0
       | some i => if J ω (mix i v u) = some i ∧ v i ≠ u i then 1 else 0) := by
    intro ω
    simp only [f, PMF.bind_apply, PMF.map_apply, tsum_fintype]
    rw [ENNReal.toReal_sum (fun v _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (ENNReal.sum_ne_top.2 fun u _ => by split_ifs <;> simp [PMF.apply_ne_top]))]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun u _ => by split_ifs <;> simp [PMF.apply_ne_top]),
      Finset.mul_sum, iid_toReal]
    refine Finset.sum_congr rfl fun u _ => ?_
    rcases hJ : J ω v with _ | i
    · simp
    · by_cases hc : J ω (fun j => if j < i then v j else u j) = some i ∧ v i ≠ u i
      · have hc' : J ω (mix i v u) = some i ∧ v i ≠ u i := hc
        simp only
        rw [if_pos (by simp [hc]), if_pos hc', iid_toReal]; ring
      · have hc' : ¬ (J ω (mix i v u) = some i ∧ v i ≠ u i) := hc
        simp only
        rw [if_neg (by simpa using hc), if_neg hc']; simp
  rcases Nat.eq_zero_or_pos q with hq | hq
  · -- no index can be returned
    subst hq
    have : ∀ ω, a ω = 0 := by
      intro ω
      simp only [a, PMF.map_apply]
      refine ENNReal.tsum_eq_zero.2 fun v => ?_
      rcases J ω v with _ | i
      · simp
      · exact i.elim0
    have h0 : (ν.bind fun ω => (iidPMF μ 0).map fun h => (J ω h).isSome) true = 0 := by
      rw [PMF.bind_apply]; simp [show ∀ ω, ((iidPMF μ 0).map fun h => (J ω h).isSome) true = 0
        from this]
    rw [h0]; simp
  -- per-input forking inequality, in `ℝ≥0∞`
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hκE : ((C.card : ℝ≥0∞)⁻¹).toReal = 1 / C.card := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  have hcard : (C.card : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by exact_mod_cast hC.card_pos.ne')
  have hloc : ∀ ω, a ω ^ 2 ≤ q * f ω + q * ((C.card : ℝ≥0∞)⁻¹ * a ω) := by
    intro ω
    have key := fork_omega μr hμ0 hμ1 hκ (J ω)
    rw [← haR, ← hfR] at key
    have ha : a ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (ha1 ω)
    have hf : f ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hf1 ω)
    have hrhs : q * f ω + q * ((C.card : ℝ≥0∞)⁻¹ * a ω) ≠ ⊤ := by
      refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top q) hf,
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top q) (ENNReal.mul_ne_top hcard ha)⟩
    rw [← ENNReal.toReal_le_toReal (ENNReal.pow_ne_top ha) hrhs, ENNReal.toReal_pow,
      ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top q) hf)
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top q) (ENNReal.mul_ne_top hcard ha)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, hκE]
    have h1 := mul_le_mul_of_nonneg_left key hqR.le
    have h2 : (q : ℝ) * ((a ω).toReal ^ 2 / q) = (a ω).toReal ^ 2 := by field_simp
    nlinarith [h1, h2]
  -- average over `ν`
  set A := (ν.bind fun ω => (iidPMF μ q).map fun h => (J ω h).isSome) true
  set F := (ν.bind fun ω => (iidPMF μ q).bind fun h =>
        (iidPMF μ q).map fun h' =>
          match J ω h with
          | none => false
          | some i => decide (J ω (fun j => if j < i then h j else h' j) = some i ∧ h i ≠ h' i))
        true
  have hA : A = ∑' ω, ν ω * a ω := PMF.bind_apply _ _ _
  have hF : F = ∑' ω, ν ω * f ω := PMF.bind_apply _ _ _
  have hglob : A ^ 2 ≤ q * F + q * ((C.card : ℝ≥0∞)⁻¹ * A) := by
    rw [hA, hF]
    calc (∑' ω, ν ω * a ω) ^ 2 ≤ ∑' ω, ν ω * a ω ^ 2 := sq_tsum_le ν a ha1
      _ ≤ ∑' ω, ν ω * (q * f ω + q * ((C.card : ℝ≥0∞)⁻¹ * a ω)) :=
          ENNReal.tsum_le_tsum fun ω => by gcongr; exact hloc ω
      _ = q * ∑' ω, ν ω * f ω + q * ((C.card : ℝ≥0∞)⁻¹ * ∑' ω, ν ω * a ω) := by
          rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
            ← ENNReal.tsum_add]
          exact tsum_congr fun ω => by ring
  have hA1 : A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
  have hF1 : F ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
  have hrhs : q * F + q * ((C.card : ℝ≥0∞)⁻¹ * A) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top q) hF1,
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top q) (ENNReal.mul_ne_top hcard hA1)⟩
  rw [← ENNReal.toReal_le_toReal (ENNReal.pow_ne_top hA1) hrhs, ENNReal.toReal_pow,
    ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top q) hF1)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top q) (ENNReal.mul_ne_top hcard hA1)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, hκE]
    at hglob
  have e : A.toReal * (A.toReal / q - 1 / C.card) = (A.toReal ^ 2 - q * (1 / C.card * A.toReal)) / q := by
    field_simp
  rw [e, div_le_iff₀ hqR]
  linarith

end CCFork


/-! Mission V proofs: Schnorr signatures in the ROM. -/

open scoped ENNReal
open CryptologyCity

namespace CCRom

variable {G : Type*} [Group G] {g : G} {p : ℕ}

lemma gpow_add [NeZero p] (hg : orderOf g = p) (a b : ZMod p) :
    g ^ (a + b).val = g ^ a.val * g ^ b.val := by
  rw [← pow_add, ZMod.val_add]
  conv_rhs => rw [← pow_mod_orderOf, hg]

lemma gpow_mul [NeZero p] (hg : orderOf g = p) (a b : ZMod p) :
    (g ^ a.val) ^ b.val = g ^ (a * b).val := by
  rw [← pow_mul, ZMod.val_mul]
  conv_lhs => rw [← pow_mod_orderOf, hg]

lemma gpow_zero : g ^ (0 : ZMod p).val = 1 := by simp

lemma gpow_injective [NeZero p] (hg : orderOf g = p) :
    Function.Injective fun z : ZMod p => g ^ z.val := by
  intro a b hab
  apply ZMod.val_injective
  refine pow_injOn_Iio_orderOf ?_ ?_ hab <;> simp [Set.mem_Iio, hg, ZMod.val_lt]

lemma exists_gpow [NeZero p] (hg : IsCyclicGroupOfOrder g p) (h : G) :
    ∃ w : ZMod p, h = g ^ w.val := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg.generates h)
  refine ⟨(k : ZMod p), ?_⟩
  rw [← zpow_natCast, ZMod.val_intCast, ← zpow_mod_orderOf, hg.orderOf_eq]

lemma map_uniform_of_bijective {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    {f : α → β} (hf : Function.Bijective f) :
    (PMF.uniformOfFintype α).map f = PMF.uniformOfFintype β := by
  classical
  let e := Equiv.ofBijective f hf
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · have hb : f (e.symm b) = b := e.apply_symm_apply b
    simp [PMF.uniformOfFintype_apply, Fintype.card_congr e, hb]
  · intro a ha
    have : b ≠ f a := fun h => ha (by rw [h]; exact (e.symm_apply_apply a).symm)
    simp [this]

lemma card_eq [Fintype G] (hg : IsCyclicGroupOfOrder g p) : Fintype.card G = p := by
  rw [← hg.orderOf_eq, orderOf_eq_card_of_forall_mem_zpowers hg.generates, Nat.card_eq_fintype_card]

lemma gpow_bijective [Fintype G] [NeZero p] (hg : IsCyclicGroupOfOrder g p) :
    Function.Bijective fun z : ZMod p => g ^ z.val := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨gpow_injective hg.orderOf_eq, by rw [ZMod.card, card_eq hg]⟩


lemma gpow_neg [NeZero p] (hg : orderOf g = p) (a : ZMod p) : g ^ (-a).val = (g ^ a.val)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← gpow_add hg, neg_add_cancel, ZMod.val_zero, pow_zero]


/-! ## Expectations -/

/-- `E μ F = Σ μ(a) F(a)`. -/
noncomputable def E {α : Type*} (μ : PMF α) (F : α → ℝ≥0∞) : ℝ≥0∞ := ∑' a, μ a * F a

lemma E_bind {α β : Type*} (μ : PMF α) (f : α → PMF β) (F : β → ℝ≥0∞) :
    E (μ.bind f) F = E μ fun a => E (f a) F := by
  unfold E
  simp only [PMF.bind_apply]
  calc ∑' b, (∑' a, μ a * f a b) * F b = ∑' b, ∑' a, μ a * (f a b * F b) := by
        refine tsum_congr fun b => ?_
        rw [← ENNReal.tsum_mul_right]
        exact tsum_congr fun a => by ring
    _ = ∑' a, ∑' b, μ a * (f a b * F b) := ENNReal.tsum_comm
    _ = ∑' a, μ a * ∑' b, f a b * F b := tsum_congr fun a => ENNReal.tsum_mul_left

lemma E_pure {α : Type*} (a : α) (F : α → ℝ≥0∞) : E (PMF.pure a) F = F a := by
  unfold E
  rw [tsum_eq_single a]
  · simp
  · intro b hb; simp [PMF.pure_apply, hb]

lemma E_map {α β : Type*} (μ : PMF α) (f : α → β) (F : β → ℝ≥0∞) :
    E (μ.map f) F = E μ (F ∘ f) := by
  rw [PMF.map, E_bind]; simp [E_pure, Function.comp_def]

lemma E_const {α : Type*} (μ : PMF α) (c : ℝ≥0∞) : E μ (fun _ => c) = c := by
  unfold E; rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]

lemma E_mono {α : Type*} (μ : PMF α) {F F' : α → ℝ≥0∞} (h : ∀ a, F a ≤ F' a) :
    E μ F ≤ E μ F' :=
  ENNReal.tsum_le_tsum fun a => by gcongr; exact h a

lemma E_le_one {α : Type*} (μ : PMF α) {F : α → ℝ≥0∞} (h : ∀ a, F a ≤ 1) : E μ F ≤ 1 :=
  (E_mono μ h).trans (E_const μ 1).le

lemma E_add {α : Type*} (μ : PMF α) (F F' : α → ℝ≥0∞) :
    E μ (fun a => F a + F' a) = E μ F + E μ F' := by
  unfold E; rw [← ENNReal.tsum_add]; exact tsum_congr fun a => by ring

lemma E_mul_left {α : Type*} (μ : PMF α) (c : ℝ≥0∞) (F : α → ℝ≥0∞) :
    E μ (fun a => c * F a) = c * E μ F := by
  unfold E; rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun a => by ring

lemma apply_eq_E {α β : Type*} (μ : PMF α) (f : α → PMF β) (b : β) :
    (μ.bind f) b = E μ fun a => f a b := PMF.bind_apply _ _ _

lemma E_comm {α β : Type*} (μ : PMF α) (μ' : PMF β) (F : α → β → ℝ≥0∞) :
    E μ (fun a => E μ' (F a)) = E μ' (fun b => E μ (fun a => F a b)) := by
  unfold E
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun b => tsum_congr fun a => by ring

lemma E_fintype {α : Type*} [Fintype α] (μ : PMF α) (F : α → ℝ≥0∞) :
    E μ F = ∑ a, μ a * F a := tsum_fintype _

lemma E_uniform_finset {α : Type*} (C : Finset α) (hC : C.Nonempty) (F : α → ℝ≥0∞) :
    E (PMF.uniformOfFinset C hC) F = ∑ a ∈ C, (C.card : ℝ≥0∞)⁻¹ * F a := by
  classical
  unfold E
  rw [tsum_eq_sum (s := C)]
  · exact Finset.sum_congr rfl fun a ha => by rw [PMF.uniformOfFinset_apply_of_mem hC ha]
  · intro a ha; rw [PMF.uniformOfFinset_apply_of_notMem hC ha, zero_mul]

/-- Translation invariance of the uniform law on `ℤ_p`. -/
lemma E_uniform_add [NeZero p] (c : ZMod p) (F : ZMod p → ℝ≥0∞) :
    E (PMF.uniformOfFintype (ZMod p)) (fun s => F (s + c)) = E (PMF.uniformOfFintype (ZMod p)) F := by
  have hb : Function.Bijective fun s : ZMod p => s + c := (Equiv.addRight c).bijective
  have := E_map (PMF.uniformOfFintype (ZMod p)) (fun s => s + c) F
  rw [map_uniform_of_bijective hb] at this
  rw [this]; rfl

/-! ## Lists of independent samples -/

/-- `n` independent samples of `μ`, as a list. -/
noncomputable def iidList {α : Type*} (μ : PMF α) : ℕ → PMF (List α)
  | 0 => PMF.pure []
  | n + 1 => μ.bind fun a => (iidList μ n).map fun l => a :: l

lemma E_iidList_succ {α : Type*} (μ : PMF α) (n : ℕ) (F : List α → ℝ≥0∞) :
    E (iidList μ (n + 1)) F = E μ fun a => E (iidList μ n) fun l => F (a :: l) := by
  rw [iidList, E_bind]; simp only [E_map, Function.comp_def]

lemma ofFn_iid {α : Type*} (μ : PMF α) : ∀ n, (iidPMF μ n).map List.ofFn = iidList μ n
  | 0 => by simp [iidPMF, iidList, PMF.pure_map]
  | n + 1 => by
    rw [iidPMF, iidList, PMF.map_bind]
    congr 1; funext a
    rw [PMF.map_bind, ← ofFn_iid μ n, PMF.map_comp]
    simp only [PMF.pure_map]
    rw [PMF.map]
    congr 1; funext v
    simp [List.ofFn_succ, Fin.cons_zero, Fin.tail_cons]

lemma map_true {α : Type*} (μ : PMF α) (f : α → Bool) :
    (μ.map f) true = E μ fun a => if f a = true then 1 else 0 := by
  rw [PMF.map, apply_eq_E]
  refine congrArg _ (funext fun a => ?_)
  rcases h : f a with _ | _ <;> simp [h]

lemma E_coin [NeZero p] (C : Finset (ZMod p)) (hC : C.Nonempty) (F : ZMod p × ZMod p → ℝ≥0∞) :
    E (schnorrSignCoin C hC) F =
      E (PMF.uniformOfFinset C hC) fun e => E (PMF.uniformOfFintype (ZMod p)) fun s => F (e, s) := by
  rw [schnorrSignCoin, E_bind]; simp only [E_map, Function.comp_def]

/-! ## Tables -/

section Tables

variable {G : Type*} {M : Type*} [DecidableEq G] [DecidableEq M]

/-- Forget the list indices of a simulated table. -/
def forget (T : SimTable G M p) : ROTable G M p := T.map fun ent => (ent.1, ent.2.1)

@[simp] lemma forget_cons (y : G × M) (v : ZMod p × Option ℕ) (T : SimTable G M p) :
    forget ((y, v) :: T) = (y, v.1) :: forget T := rfl

lemma lookup_cons {β : Type*} (y y' : G × M) (b : β) (T : List ((G × M) × β)) :
    ((y', b) :: T).lookup y = if y = y' then some b else T.lookup y := by
  by_cases h : y = y'
  · have : (y == y') = true := by simpa using h
    simp [List.lookup, this, h]
  · have : (y == y') = false := by simpa using h
    simp [List.lookup, this, h]

lemma lookup_forget (T : SimTable G M p) (y : G × M) :
    (forget T).lookup y = (T.lookup y).map Prod.fst := by
  induction T with
  | nil => rfl
  | cons ent T ih =>
    obtain ⟨y', v⟩ := ent
    rw [forget_cons, lookup_cons, lookup_cons]
    split_ifs <;> simp [ih]

/-- Every programmed point of the table was signed. -/
def InvQ (T : SimTable G M p) (Q : List M) : Prop :=
  ∀ y e, T.lookup y = some (e, none) → y.2 ∈ Q

end Tables

/-! ## Real game versus simulation -/

section Coupling

variable {G : Type*} [Group G] {M : Type*} [DecidableEq G] [DecidableEq M] {g : G} {p : ℕ}

/-- Probability that the real execution from table `T` and signed list `Q` produces a winning
forgery. -/
noncomputable def winR [NeZero p] (g : G) (C : Finset (ZMod p)) (hC : C.Nonempty) (x : ZMod p)
    (P : SigProg G M p) (T : ROTable G M p) (Q : List M) : ℝ≥0∞ :=
  E (P.runReal g p C hC x T Q) fun out =>
    ((roQuery C hC out.2.1 (out.1.2.1, out.1.1)).map fun eT =>
      schnorrAccepts g (g ^ x.val) out.1.2.1 eT.1 out.1.2.2 && !(out.2.2.contains out.1.1)) true

lemma winR_le_one [NeZero p] (C : Finset (ZMod p)) (hC : C.Nonempty) (x : ZMod p)
    (P : SigProg G M p) (T : ROTable G M p) (Q : List M) : winR g C hC x P T Q ≤ 1 :=
  E_le_one _ fun _ => PMF.coe_le_one _ _

/-- The simulated run's "good" event: `bad`, or a valid forgery whose challenge came from the
list. -/
def goodS (g X : G) (r : SimResult G M p) : ℝ≥0∞ :=
  if r.2.2.2 = true then 1 else
    if schnorrAccepts g X r.1.2.1 r.2.1.1 r.1.2.2 = true ∧ r.1.1 ∉ r.2.2.1 ∧ r.2.1.2.isSome = true
    then 1 else 0

lemma runSim_bad (X : G) (P : SigProg G M p) :
    ∀ T k σs hs Q, (P.runSim g X T k σs hs Q true).2.2.2 = true := by
  induction P with
  | done m R s =>
    intro T k σs hs Q
    simp only [SigProg.runSim]; split <;> rfl
  | hash R m c ih =>
    intro T k σs hs Q
    simp only [SigProg.runSim]; split
    · exact ih _ _ _ _ _ _
    · exact ih _ _ _ _ _ _
  | sign m c ih =>
    intro T k σs hs Q
    simp only [SigProg.runSim]; split
    · exact ih _ _ _ _ _ _
    · exact ih _ _ _ _ _ _

lemma roQuery_true_found [NeZero p] (C : Finset (ZMod p)) (hC : C.Nonempty) (T : ROTable G M p)
    (y : G × M) (e : ZMod p) (h : T.lookup y = some e) (F : ZMod p × ROTable G M p → ℝ≥0∞) :
    E (roQuery C hC T y) F = F (e, T) := by
  rw [roQuery, h]; exact E_pure _ _

lemma roQuery_true_fresh [NeZero p] (C : Finset (ZMod p)) (hC : C.Nonempty) (T : ROTable G M p)
    (y : G × M) (h : T.lookup y = none) (F : ZMod p × ROTable G M p → ℝ≥0∞) :
    E (roQuery C hC T y) F = E (PMF.uniformOfFinset C hC) fun e => F (e, (y, e) :: T) := by
  rw [roQuery, h]; exact E_map _ _ _

/-- **Signature simulation.** The real execution wins with probability at most the probability
that the simulation is good (valid list-answered forgery, or `bad`). -/
lemma coupling [NeZero p] (hg : orderOf g = p) (C : Finset (ZMod p)) (hC : C.Nonempty)
    (x : ZMod p) (P : SigProg G M p) :
    ∀ h s, P.Within h s → ∀ (T : SimTable G M p) k Q ns nh, s ≤ ns → h + 1 ≤ nh → InvQ T Q →
      winR g C hC x P (forget T) Q ≤
        E (iidList (schnorrSignCoin C hC) ns) fun σs =>
          E (iidList (PMF.uniformOfFinset C hC) nh) fun hs =>
            goodS g (g ^ x.val) (P.runSim g (g ^ x.val) T k σs hs Q false) := by
  induction P with
  | done m R s =>
    intro h sb _ T k Q ns nh _ hnh hinv
    obtain ⟨nh', rfl⟩ : ∃ nh', nh = nh' + 1 := ⟨nh - 1, by omega⟩
    simp only [winR, SigProg.runReal, E_pure]
    rw [map_true]
    rcases hL : T.lookup (R, m) with _ | ⟨e, J⟩
    · have hL' : (forget T).lookup (R, m) = none := by rw [lookup_forget, hL]; rfl
      rw [roQuery_true_fresh C hC _ _ hL']
      simp only [SigProg.runSim, hL]
      rw [E_const]
      rw [E_iidList_succ]
      refine E_mono _ fun e => ?_
      simp only [List.headD_cons]
      rw [E_const]
      simp only [goodS, Option.isSome_some, and_true, Bool.false_eq_true,
        if_false]
      by_cases h1 : schnorrAccepts g (g ^ x.val) R e s = true <;> by_cases h2 : m ∈ Q <;>
        simp [h1, h2, List.contains_iff_mem]
    · have hL' : (forget T).lookup (R, m) = some e := by rw [lookup_forget, hL]; rfl
      rw [roQuery_true_found C hC _ _ e hL']
      simp only [SigProg.runSim, hL]
      rw [E_const, E_const]
      simp only [goodS, Bool.false_eq_true, if_false]
      rcases J with _ | J
      · have hm : m ∈ Q := hinv (R, m) e hL
        simp [hm, List.contains_iff_mem]
      · by_cases h1 : schnorrAccepts g (g ^ x.val) R e s = true <;> by_cases h2 : m ∈ Q <;>
          simp [h1, h2, List.contains_iff_mem]
  | hash R m c ih =>
    intro h sb hW T k Q ns nh hns hnh hinv
    obtain ⟨hh, hW'⟩ := hW
    have hwin : winR g C hC x (.hash R m c) (forget T) Q =
        E (roQuery C hC (forget T) (R, m)) fun eT => winR g C hC x (c eT.1) eT.2 Q := by
      simp only [winR, SigProg.runReal, E_bind]
    rw [hwin]
    rcases hL : T.lookup (R, m) with _ | ⟨e, J⟩
    · have hL' : (forget T).lookup (R, m) = none := by rw [lookup_forget, hL]; rfl
      rw [roQuery_true_fresh C hC _ _ hL']
      obtain ⟨nh', rfl⟩ : ∃ nh', nh = nh' + 1 := ⟨nh - 1, by omega⟩
      simp only [SigProg.runSim, hL]
      simp only [E_iidList_succ, List.headD_cons, List.tail_cons]
      rw [E_comm]
      refine E_mono _ fun e => ?_
      have hinv' : InvQ (((R, m), e, some k) :: T) Q := by
        intro y e' hy
        rw [lookup_cons] at hy
        split_ifs at hy with hy'
        · simp at hy
        · exact hinv y e' hy
      have := ih e (h - 1) sb (hW' e) (((R, m), e, some k) :: T) (k + 1) Q ns nh' hns (by omega) hinv'
      simpa [forget_cons] using this
    · have hL' : (forget T).lookup (R, m) = some e := by rw [lookup_forget, hL]; rfl
      rw [roQuery_true_found C hC _ _ e hL']
      simp only [SigProg.runSim, hL]
      exact ih e (h - 1) sb (hW' e) T k Q ns nh hns (by omega) hinv
  | sign m c ih =>
    intro h sb hW T k Q ns nh hns hnh hinv
    obtain ⟨hs0, hW'⟩ := hW
    obtain ⟨ns', rfl⟩ : ∃ ns', ns = ns' + 1 := ⟨ns - 1, by omega⟩
    set X := g ^ x.val
    -- the bound inside the real execution
    set Φ : ZMod p → ZMod p → ℝ≥0∞ := fun r e =>
      if (T.lookup (g ^ r.val, m)).isSome then 1 else
        winR g C hC x (c (g ^ r.val, r + e * x)) (((g ^ r.val, m), e) :: forget T) (m :: Q)
    have hwin : winR g C hC x (.sign m c) (forget T) Q =
        E (PMF.uniformOfFintype (ZMod p)) fun r =>
          E (roQuery C hC (forget T) (g ^ r.val, m)) fun eT =>
            winR g C hC x (c (g ^ r.val, r + eT.1 * x)) eT.2 (m :: Q) := by
      simp only [winR, SigProg.runReal, E_bind]
    have hstep : ∀ r, (E (roQuery C hC (forget T) (g ^ r.val, m)) fun eT =>
          winR g C hC x (c (g ^ r.val, r + eT.1 * x)) eT.2 (m :: Q)) ≤
        E (PMF.uniformOfFinset C hC) fun e => Φ r e := by
      intro r
      rcases hL : T.lookup (g ^ r.val, m) with _ | ⟨e0, J⟩
      · have hL' : (forget T).lookup (g ^ r.val, m) = none := by rw [lookup_forget, hL]; rfl
        rw [roQuery_true_fresh C hC _ _ hL']
        simp [Φ, hL]
      · have hL' : (forget T).lookup (g ^ r.val, m) = some e0 := by rw [lookup_forget, hL]; rfl
        rw [roQuery_true_found C hC _ _ e0 hL']
        simp only [Φ, hL, Option.isSome_some, if_true, E_const]
        exact winR_le_one C hC x _ _ _
    rw [hwin]
    refine (E_mono _ hstep).trans ?_
    rw [E_comm]
    simp only [E_iidList_succ, List.headD_cons, List.tail_cons, E_coin]
    refine E_mono _ fun e => ?_
    -- reparametrize `r = s - e x`
    rw [← E_uniform_add (-(e * x)) (fun r => Φ r e)]
    refine E_mono _ fun s => ?_
    have hR : g ^ (s + -(e * x)).val = simCommit g X (e, s) := by
      simp only [simCommit, X]
      rw [gpow_add hg, gpow_neg hg, gpow_mul hg, mul_comm x e]
    have hz : s + -(e * x) + e * x = s := by ring
    simp only [Φ, hR, hz]
    rcases hL : T.lookup (simCommit g X (e, s), m) with _ | ⟨e0, J⟩
    · simp only [Option.isSome_none, Bool.false_eq_true, if_false]
      simp only [SigProg.runSim, List.headD_cons, List.tail_cons, hL]
      have hinv' : InvQ (((simCommit g X (e, s), m), e, none) :: T) (m :: Q) := by
        intro y e' hy
        rw [lookup_cons] at hy
        split_ifs at hy with hy'
        · rw [hy']; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hinv y e' hy)
      have := ih (simCommit g X (e, s), s) h (sb - 1) (hW' _) (((simCommit g X (e, s), m), e, none) :: T)
        k (m :: Q) ns' nh (by omega) hnh hinv'
      simpa [forget_cons] using this
    · simp only [Option.isSome_some, if_true]
      simp only [SigProg.runSim, List.headD_cons, List.tail_cons, hL]
      simp only [goodS, runSim_bad, if_true, E_const, le_refl]

end Coupling

/-! ## The bad event -/

section Bad

variable {G : Type*} [Group G] {M : Type*} [DecidableEq G] [DecidableEq M] {g : G} {p : ℕ}

lemma mem_keys_of_lookup {β : Type*} (T : List ((G × M) × β)) (y : G × M)
    (h : (T.lookup y).isSome = true) : y ∈ T.map Prod.fst := by
  induction T with
  | nil => simp [List.lookup] at h
  | cons ent T ih =>
    obtain ⟨y', b⟩ := ent
    rw [lookup_cons] at h
    split_ifs at h with hy
    · simp [hy]
    · exact List.mem_cons_of_mem _ (ih h)

lemma E_uniform_zmod [NeZero p] (F : ZMod p → ℝ≥0∞) :
    E (PMF.uniformOfFintype (ZMod p)) F = ∑ s, (p : ℝ≥0∞)⁻¹ * F s := by
  rw [E_fintype]; simp [PMF.uniformOfFintype_apply, ZMod.card]

/-- A uniformly random commitment `g^s c` hits the table with probability at most `|T| / p`. -/
lemma collide_le [NeZero p] (hg : orderOf g = p) (T : SimTable G M p) (m : M) (c : G) :
    (E (PMF.uniformOfFintype (ZMod p)) fun s =>
      if (T.lookup (g ^ s.val * c, m)).isSome then 1 else 0) ≤ T.length * (p : ℝ≥0∞)⁻¹ := by
  classical
  rw [E_uniform_zmod]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  gcongr
  set K := (T.map fun ent => ent.1.1).toFinset
  have hK : K.card ≤ T.length := (List.toFinset_card_le _).trans (by simp)
  have hinj : Set.InjOn (fun s : ZMod p => g ^ s.val * c)
      (Finset.univ.filter fun s : ZMod p => (T.lookup (g ^ s.val * c, m)).isSome = true) := by
    intro a _ b _ hab
    exact gpow_injective hg (mul_right_cancel hab)
  have hmaps : ∀ s ∈ Finset.univ.filter fun s : ZMod p => (T.lookup (g ^ s.val * c, m)).isSome = true,
      (fun s : ZMod p => g ^ s.val * c) s ∈ K := by
    intro s hs
    rw [Finset.mem_filter] at hs
    have := mem_keys_of_lookup T _ hs.2
    simp only [K, List.mem_toFinset, List.mem_map]
    obtain ⟨ent, hent, he⟩ := List.mem_map.1 this
    exact ⟨ent, hent, by rw [he]⟩
  exact_mod_cast (Finset.card_le_card_of_injOn _ hmaps hinj).trans hK

/-- Indicator of `bad`. -/
def badS (r : SimResult G M p) : ℝ≥0∞ := if r.2.2.2 = true then 1 else 0

/-- **The bad event.** With at most `qH` hash and `qS` signing queries, a programmed point
collides with the table with probability at most `qS (|T| + qH + qS) / p`. -/
lemma bad_bound [NeZero p] (hg : orderOf g = p) (C : Finset (ZMod p)) (hC : C.Nonempty) (X : G)
    (P : SigProg G M p) :
    ∀ h s, P.Within h s → ∀ (T : SimTable G M p) k Q ns hs, s ≤ ns →
      (E (iidList (schnorrSignCoin C hC) ns) fun σs => badS (P.runSim g X T k σs hs Q false)) ≤
        ((s * (T.length + h + s) : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ := by
  induction P with
  | done m R s =>
    intro h sb _ T k Q ns hs _
    simp only [SigProg.runSim]
    split <;> simp [badS, E_const]
  | hash R m c ih =>
    intro h sb hW T k Q ns hs hns
    obtain ⟨hh, hW'⟩ := hW
    simp only [SigProg.runSim]
    rcases hL : T.lookup (R, m) with _ | ⟨e, J⟩
    · simp only
      refine (ih _ (h - 1) sb (hW' _) _ (k + 1) Q ns hs.tail hns).trans ?_
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by simp)
      simp only [List.length_cons]; exact Nat.mul_le_mul_left _ (by omega)
    · simp only
      refine (ih _ (h - 1) sb (hW' _) T k Q ns hs hns).trans ?_
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by simp)
      exact Nat.mul_le_mul_left _ (by omega)
  | sign m c ih =>
    intro h sb hW T k Q ns hs hns
    obtain ⟨hs0, hW'⟩ := hW
    obtain ⟨ns', rfl⟩ : ∃ ns', ns = ns' + 1 := ⟨ns - 1, by omega⟩
    rw [E_iidList_succ, E_coin]
    simp only [SigProg.runSim, List.headD_cons, List.tail_cons]
    set B : ℝ≥0∞ := (((sb - 1) * (T.length + h + sb) : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹
    have hpt : ∀ e s', (E (iidList (schnorrSignCoin C hC) ns') fun σs => badS
        (match T.lookup (simCommit g X (e, s'), m) with
          | some _ => (c (simCommit g X (e, s'), s')).runSim g X T k σs hs (m :: Q) true
          | none => (c (simCommit g X (e, s'), s')).runSim g X
              (((simCommit g X (e, s'), m), e, none) :: T) k σs hs (m :: Q) false)) ≤
        (if (T.lookup (simCommit g X (e, s'), m)).isSome then 1 else 0) + B := by
      intro e s'
      rcases hL : T.lookup (simCommit g X (e, s'), m) with _ | v
      · simp only [Option.isSome_none, Bool.false_eq_true, if_false, zero_add]
        refine (ih _ h (sb - 1) (hW' _) _ k (m :: Q) ns' hs (by omega)).trans ?_
        simp only [B]
        refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_of_eq ?_)) (by simp)
        simp only [List.length_cons]; congr 1; omega
      · simp only [Option.isSome_some, if_true]
        simp only [badS, runSim_bad, if_true, E_const]
        exact le_self_add
    calc _ ≤ E (PMF.uniformOfFinset C hC) fun e => E (PMF.uniformOfFintype (ZMod p)) fun s' =>
          (if (T.lookup (simCommit g X (e, s'), m)).isSome then 1 else 0) + B :=
          E_mono _ fun e => E_mono _ fun s' => hpt e s'
      _ ≤ E (PMF.uniformOfFinset C hC) fun e => T.length * (p : ℝ≥0∞)⁻¹ + B := by
          refine E_mono _ fun e => ?_
          rw [E_add, E_const]
          have hc := collide_le hg T m (X ^ e.val)⁻¹
          simp only [simCommit]
          exact add_le_add_left hc B
      _ = T.length * (p : ℝ≥0∞)⁻¹ + B := E_const _ _
      _ ≤ _ := by
          simp only [B]
          rw [← add_mul]
          gcongr
          have : T.length + (sb - 1) * (T.length + h + sb) ≤ sb * (T.length + h + sb) := by
            rcases sb with _ | sb
            · omega
            · simp only [Nat.add_sub_cancel, Nat.succ_mul]; omega
          exact_mod_cast this

end Bad

end CCRom


open scoped ENNReal
open CryptologyCity

namespace CCRom

section Paths

variable {G : Type*} [Group G] {M : Type*} [DecidableEq G] [DecidableEq M] {g : G} {p : ℕ}

/-- All list indices recorded in the table are below `k`. -/
def IdxLt (T : SimTable G M p) (k : ℕ) : Prop :=
  ∀ y e j, T.lookup y = some (e, some j) → j < k

lemma idxLt_nil : IdxLt ([] : SimTable G M p) 0 := by
  intro y e j h; simp [List.lookup] at h

lemma IdxLt.fresh {T : SimTable G M p} {k : ℕ} (hT : IdxLt T k) (y : G × M) (a : ZMod p) :
    IdxLt ((y, a, some k) :: T) (k + 1) := by
  intro y' e j h
  rw [lookup_cons] at h
  split_ifs at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h; omega
  · exact (hT _ _ _ h).trans (Nat.lt_succ_self _)

lemma IdxLt.prog {T : SimTable G M p} {k : ℕ} (hT : IdxLt T k) (y : G × M) (a : ZMod p) :
    IdxLt ((y, a, none) :: T) k := by
  intro y' e j h
  rw [lookup_cons] at h
  split_ifs at h
  · simp at h
  · exact hT _ _ _ h

/-- A result index below the starting counter was already in the starting table. -/
lemma runSim_old (X : G) (P : SigProg G M p) :
    ∀ (T : SimTable G M p) k σs hs Q b j,
      (P.runSim g X T k σs hs Q b).2.1.2 = some j → j < k →
      T.lookup ((P.runSim g X T k σs hs Q b).1.2.1, (P.runSim g X T k σs hs Q b).1.1) =
        some ((P.runSim g X T k σs hs Q b).2.1.1, some j) := by
  induction P with
  | done m R s =>
    intro T k σs hs Q b j hj hjk
    simp only [SigProg.runSim] at hj ⊢
    split at hj
    · rename_i eJ hL
      try simp only [hL] at ⊢
      rw [← hj]
    · simp at hj; omega
  | hash R m c ih =>
    intro T k σs hs Q b j hj hjk
    simp only [SigProg.runSim] at hj ⊢
    split at hj
    · rename_i eJ hL
      try simp only [hL] at ⊢
      exact ih _ T k σs hs Q b j hj hjk
    · rename_i hL
      try simp only [hL] at ⊢
      have := ih _ _ (k + 1) σs hs.tail Q b j hj (by omega)
      rw [lookup_cons] at this
      split_ifs at this
      · simp only [Option.some.injEq, Prod.mk.injEq] at this
        obtain ⟨-, rfl⟩ := this; omega
      · exact this
  | sign m c ih =>
    intro T k σs hs Q b j hj hjk
    simp only [SigProg.runSim] at hj ⊢
    split at hj
    · rename_i v hL
      try simp only [hL] at ⊢
      exact ih _ T k σs.tail hs (m :: Q) true j hj hjk
    · rename_i hL
      try simp only [hL] at ⊢
      have := ih _ _ k σs.tail hs (m :: Q) b j hj hjk
      rw [lookup_cons] at this
      split_ifs at this
      · simp at this
      · exact this


lemma runSim_idx_le (X : G) (P : SigProg G M p) :
    ∀ h sb, P.Within h sb → ∀ (T : SimTable G M p) k σs hs Q b j, IdxLt T k →
      (P.runSim g X T k σs hs Q b).2.1.2 = some j → j ≤ k + h := by
  induction P with
  | done m R s =>
    intro h sb _ T k σs hs Q b j hT hj
    simp only [SigProg.runSim] at hj
    split at hj
    · rename_i eJ hL
      obtain ⟨e, J⟩ := eJ
      simp only at hj; subst hj
      exact (hT _ _ _ hL).le.trans (Nat.le_add_right _ _)
    · simp at hj; omega
  | hash R m c ih =>
    intro h sb hW T k σs hs Q b j hT hj
    obtain ⟨hh, hW'⟩ := hW
    simp only [SigProg.runSim] at hj
    split at hj
    · have := ih _ (h - 1) sb (hW' _) T k σs hs Q b j hT hj; omega
    · have := ih _ (h - 1) sb (hW' _) _ (k + 1) σs hs.tail Q b j (hT.fresh _ _) hj; omega
  | sign m c ih =>
    intro h sb hW T k σs hs Q b j hT hj
    obtain ⟨hs0, hW'⟩ := hW
    simp only [SigProg.runSim] at hj
    split at hj
    · exact ih _ h (sb - 1) (hW' _) T k σs.tail hs (m :: Q) true j hT hj
    · exact ih _ h (sb - 1) (hW' _) _ k σs.tail hs (m :: Q) b j (hT.prog _ _) hj

/-- Every list-answered entry carries the list answer at its index. -/
def AnsOK (T : SimTable G M p) (hs₀ : List (ZMod p)) : Prop :=
  ∀ y e j, T.lookup y = some (e, some j) → e = hs₀.getD j 0

omit [Group G] [DecidableEq G] [DecidableEq M] in
lemma headD_drop (l : List (ZMod p)) (k : ℕ) : (l.drop k).headD 0 = l.getD k 0 := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih => cases k <;> simp [ih]

lemma runSim_ans (X : G) (hs₀ : List (ZMod p)) (P : SigProg G M p) :
    ∀ (T : SimTable G M p) k σs Q b j, AnsOK T hs₀ →
      (P.runSim g X T k σs (hs₀.drop k) Q b).2.1.2 = some j →
      (P.runSim g X T k σs (hs₀.drop k) Q b).2.1.1 = hs₀.getD j 0 := by
  induction P with
  | done m R s =>
    intro T k σs Q b j hT hj
    simp only [SigProg.runSim] at hj ⊢
    split at hj
    · rename_i eJ hL
      try simp only [hL]
      obtain ⟨e, J⟩ := eJ
      simp only at hj ⊢; subst hj; exact hT _ _ _ hL
    · rename_i hL
      try simp only [hL]
      simp at hj; subst hj; simp [headD_drop]
  | hash R m c ih =>
    intro T k σs Q b j hT hj
    simp only [SigProg.runSim] at hj ⊢
    split at hj
    · rename_i eJ hL
      try simp only [hL]
      exact ih _ T k σs Q b j hT hj
    · rename_i hL
      try simp only [hL]
      rw [List.tail_drop] at hj ⊢
      refine ih _ _ (k + 1) σs Q b j ?_ hj
      intro y e j' h'
      rw [lookup_cons] at h'
      split_ifs at h'
      · simp only [Option.some.injEq, Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'; exact headD_drop _ _
      · exact hT _ _ _ h'
  | sign m c ih =>
    intro T k σs Q b j hT hj
    simp only [SigProg.runSim] at hj ⊢
    split at hj
    · rename_i v hL
      try simp only [hL]
      exact ih _ T k σs.tail (m :: Q) true j hT hj
    · rename_i hL
      try simp only [hL]
      refine ih _ _ k σs.tail (m :: Q) b j ?_ hj
      intro y e j' h'
      rw [lookup_cons] at h'
      split_ifs at h'
      · simp at h'
      · exact hT _ _ _ h'

lemma runSim_done_fst (X : G) (m : M) (R : G) (s : ZMod p) (T : SimTable G M p) k σs hs Q b :
    ((SigProg.done m R s).runSim g X T k σs hs Q b).1 = (m, R, s) := by
  simp only [SigProg.runSim]; split <;> rfl

lemma point_of_fresh {T : SimTable G M p} {k : ℕ} (hT : IdxLt T k) {y y' : G × M} {a e : ZMod p}
    (h : ((y', a, some k) :: T).lookup y = some (e, some k)) : y = y' := by
  by_contra hne
  rw [lookup_cons, if_neg hne] at h
  exact lt_irrefl _ (hT _ _ _ h)

/-- **Prefix lemma.** Two runs whose answer lists agree below `i` and which both return list
index `i` return the same point. -/
lemma runSim_prefix (X : G) (hs₀ hs₁ : List (ZMod p)) (i : ℕ)
    (hagree : ∀ j < i, hs₀.getD j 0 = hs₁.getD j 0) (P : SigProg G M p) :
    ∀ (T : SimTable G M p) k σs Q b, k ≤ i → IdxLt T k →
      (P.runSim g X T k σs (hs₀.drop k) Q b).2.1.2 = some i →
      (P.runSim g X T k σs (hs₁.drop k) Q b).2.1.2 = some i →
      ((P.runSim g X T k σs (hs₀.drop k) Q b).1.2.1,
          (P.runSim g X T k σs (hs₀.drop k) Q b).1.1) =
        ((P.runSim g X T k σs (hs₁.drop k) Q b).1.2.1,
          (P.runSim g X T k σs (hs₁.drop k) Q b).1.1) := by
  induction P with
  | done m R s =>
    intro T k σs Q b _ _ _ _
    simp only [runSim_done_fst]
  | hash R m c ih =>
    intro T k σs Q b hki hT h0 h1
    simp only [SigProg.runSim] at h0 h1 ⊢
    rcases hL : T.lookup (R, m) with _ | ⟨e, J⟩
    · try simp only [hL] at h0 h1 ⊢
      simp only [List.tail_drop] at h0 h1 ⊢
      rcases Nat.lt_or_ge k i with hlt | hge
      · have ha : (hs₀.drop k).headD 0 = (hs₁.drop k).headD 0 := by
          rw [headD_drop, headD_drop, hagree k hlt]
        rw [ha] at h0 ⊢
        exact ih _ _ (k + 1) σs Q b hlt (hT.fresh _ _) h0 h1
      · obtain rfl : k = i := le_antisymm hki hge
        have e0 := runSim_old X (c _) _ (k + 1) σs _ Q b k h0 (Nat.lt_succ_self k)
        have e1 := runSim_old X (c _) _ (k + 1) σs _ Q b k h1 (Nat.lt_succ_self k)
        rw [point_of_fresh hT e0, point_of_fresh hT e1]
    · try simp only [hL] at h0 h1 ⊢
      exact ih _ T k σs Q b hki hT h0 h1
  | sign m c ih =>
    intro T k σs Q b hki hT h0 h1
    simp only [SigProg.runSim] at h0 h1 ⊢
    rcases hL : T.lookup (simCommit g X (σs.headD (0, 0)), m) with _ | v
    · try simp only [hL] at h0 h1 ⊢
      exact ih _ _ k σs.tail (m :: Q) b hki (hT.prog _ _) h0 h1
    · try simp only [hL] at h0 h1 ⊢
      exact ih _ T k σs.tail (m :: Q) true hki hT h0 h1

end Paths

end CCRom


open scoped ENNReal
open CryptologyCity

namespace CCRom

section Final

variable {G : Type*} [Group G] {M : Type*} [DecidableEq G] [DecidableEq M] {g : G} {p : ℕ}

lemma E_mono_supp {α : Type*} (μ : PMF α) {F F' : α → ℝ≥0∞}
    (h : ∀ a ∈ μ.support, F a ≤ F' a) : E μ F ≤ E μ F' := by
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ μ.support
  · gcongr; exact h a ha
  · rw [(PMF.apply_eq_zero_iff μ a).2 ha]; simp

lemma E_iid_ofFn {α : Type*} (μ : PMF α) (n : ℕ) (F : List α → ℝ≥0∞) :
    E (iidPMF μ n) (fun v => F (List.ofFn v)) = E (iidList μ n) F := by
  rw [← ofFn_iid, E_map]; rfl

omit [Group G] [DecidableEq G] [DecidableEq M] in
lemma getD_ofFn {n : ℕ} (f : Fin n → ZMod p) (i : Fin n) : (List.ofFn f).getD i.val 0 = f i := by
  simp [List.getD_eq_getElem?_getD]

lemma special_soundness [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p)
    (h a : G) (e z e' z' : ZMod p) (h₁ : schnorrAccepts g h a e z = true)
    (h₂ : schnorrAccepts g h a e' z' = true) (hne : e ≠ e') :
    h = g ^ ((z - z') * (e - e')⁻¹).val := by
  obtain ⟨w, rfl⟩ := exists_gpow hg h
  obtain ⟨v, rfl⟩ := exists_gpow hg a
  simp only [schnorrAccepts, decide_eq_true_eq, gpow_mul hg.orderOf_eq,
    ← gpow_add hg.orderOf_eq] at h₁ h₂
  have e₁ := gpow_injective hg.orderOf_eq h₁
  have e₂ := gpow_injective hg.orderOf_eq h₂
  have hd : e - e' ≠ 0 := sub_ne_zero.2 hne
  have hd' : (e - e') * (e - e')⁻¹ = 1 := mul_inv_cancel₀ hd
  suffices hw : (z - z') * (e - e')⁻¹ = w by rw [hw]
  linear_combination (e - e')⁻¹ * (e₁ - e₂) + w * hd'

lemma simForge_spec {X : G} {P : SigProg G M p} {σs : List (ZMod p × ZMod p)}
    {hs : List (ZMod p)} {J : ℕ} {y : G × M} {e s : ZMod p}
    (h : schnorrSimForge g X P σs hs = some (J, y, e, s)) :
    (P.runSim g X [] 0 σs hs [] false).2.1 = (e, some J) ∧
      y = ((P.runSim g X [] 0 σs hs [] false).1.2.1, (P.runSim g X [] 0 σs hs [] false).1.1) ∧
      schnorrAccepts g X y.1 e s = true := by
  unfold schnorrSimForge at h
  generalize P.runSim g X [] 0 σs hs [] false = r at h ⊢
  obtain ⟨⟨m, R, s'⟩, ⟨e', _ | J'⟩, Q, _ | _⟩ := r
  · simp at h
  · simp at h
  · simp only at h
    split_ifs at h with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, hc.1⟩
  · simp at h

/-- The forking index of a simulated run, as an element of `Fin (qH + 1)`. -/
def forkIdx (g X : G) (qH qS : ℕ) (ω : SigProg G M p × (Fin qS → ZMod p × ZMod p))
    (h : Fin (qH + 1) → ZMod p) : Option (Fin (qH + 1)) :=
  match schnorrSimForge g X ω.1 (List.ofFn ω.2) (List.ofFn h) with
  | some (j, _) => if hj : j < qH + 1 then some ⟨j, hj⟩ else none
  | none => none

lemma forkIdx_some {X : G} {qH qS : ℕ} {ω : SigProg G M p × (Fin qS → ZMod p × ZMod p)}
    {h : Fin (qH + 1) → ZMod p} {i : Fin (qH + 1)} (hi : forkIdx g X qH qS ω h = some i) :
    ∃ y e s, schnorrSimForge g X ω.1 (List.ofFn ω.2) (List.ofFn h) = some (i.val, y, e, s) := by
  unfold forkIdx at hi
  split at hi
  · rename_i j rest hf
    split_ifs at hi with hj
    simp only [Option.some.injEq] at hi
    subst hi
    obtain ⟨y, e, s⟩ := rest
    exact ⟨y, e, s, hf⟩
  · simp at hi

/-- **Extraction.** On the forking event the two forgeries share the point and the index, carry
the challenges `h i ≠ h' i`, and give the discrete logarithm. -/
lemma fork_extract [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) (x : ZMod p) (qH qS : ℕ)
    (P : SigProg G M p) (σ : Fin qS → ZMod p × ZMod p) (h h' : Fin (qH + 1) → ZMod p)
    (i : Fin (qH + 1))
    (h1 : forkIdx g (g ^ x.val) qH qS (P, σ) h = some i)
    (h2 : forkIdx g (g ^ x.val) qH qS (P, σ) (fun j => if j < i then h j else h' j) = some i)
    (hne : h i ≠ h' i) :
    ∃ y e s, schnorrSimForge g (g ^ x.val) P (List.ofFn σ) (List.ofFn h) = some (i.val, y, e, s) ∧
      ∃ e' s', schnorrSimForge g (g ^ x.val) P (List.ofFn σ)
          (List.ofFn fun j => if j < i then h j else h' j) = some (i.val, y, e', s') ∧
        e ≠ e' ∧ (s - s') * (e - e')⁻¹ = x := by
  obtain ⟨y, e, s, hf1⟩ := forkIdx_some h1
  obtain ⟨y', e', s', hf2⟩ := forkIdx_some h2
  simp only at hf1 hf2
  obtain ⟨r1, y1, a1⟩ := simForge_spec hf1
  obtain ⟨r2, y2, a2⟩ := simForge_spec hf2
  set hs₀ := List.ofFn h
  set hs₁ := List.ofFn fun j => if j < i then h j else h' j
  have hagree : ∀ j < i.val, hs₀.getD j 0 = hs₁.getD j 0 := by
    intro j hj
    have hj' : j < qH + 1 := hj.trans i.isLt
    have := getD_ofFn h ⟨j, hj'⟩
    have h' := getD_ofFn (fun j => if j < i then h j else h' j) ⟨j, hj'⟩
    simp only at this h'
    rw [this, h', if_pos (show (⟨j, hj'⟩ : Fin (qH + 1)) < i from hj)]
  have i1 := congrArg Prod.snd r1
  have i2 := congrArg Prod.snd r2
  have hpt := runSim_prefix (g := g) (g ^ x.val) hs₀ hs₁ i.val hagree P [] 0 (List.ofFn σ) [] false
    (Nat.zero_le _) idxLt_nil i1 i2
  have hyy : y' = y := by rw [y1, y2]; exact hpt.symm
  have hok : AnsOK ([] : SimTable G M p) hs₀ := by intro y e j h; simp [List.lookup] at h
  have hok' : AnsOK ([] : SimTable G M p) hs₁ := by intro y e j h; simp [List.lookup] at h
  have e1 := runSim_ans (g := g) (g ^ x.val) hs₀ P [] 0 (List.ofFn σ) [] false i.val hok i1
  have e2 := runSim_ans (g := g) (g ^ x.val) hs₁ P [] 0 (List.ofFn σ) [] false i.val hok' i2
  have ee1 : e = h i := by
    have := congrArg Prod.fst r1; simp only at this
    rw [← this]; exact e1.trans (getD_ofFn h i)
  have ee2 : e' = h' i := by
    have := congrArg Prod.fst r2; simp only at this
    rw [← this]
    refine e2.trans ((getD_ofFn _ i).trans ?_)
    simp
  have hne' : e ≠ e' := by rw [ee1, ee2]; exact hne
  refine ⟨y, e, s, hf1, e', s', hyy ▸ hf2, hne', ?_⟩
  rw [hyy] at a2
  exact (gpow_injective hg.orderOf_eq
    (special_soundness hg (g ^ x.val) y.1 e s e' s' a1 a2 hne')).symm

/-- **Forking step.** For each secret key, the reduction succeeds at least as often as the
forking event of `CCFork.general_forking` for the index `forkIdx`. -/
lemma fork_ge [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) (C : Finset (ZMod p))
    (hC : C.Nonempty) (qH qS : ℕ) (A : SchnorrForger G M p) (x : ZMod p) :
    (((A (g ^ x.val)).bind fun P => (iidPMF (schnorrSignCoin C hC) qS).map fun σ => (P, σ)).bind
        fun ω => (iidPMF (PMF.uniformOfFinset C hC) (qH + 1)).bind fun h =>
          (iidPMF (PMF.uniformOfFinset C hC) (qH + 1)).map fun h' =>
            match forkIdx g (g ^ x.val) qH qS ω h with
            | none => false
            | some i => decide (forkIdx g (g ^ x.val) qH qS ω
                (fun j => if j < i then h j else h' j) = some i ∧ h i ≠ h' i)) true ≤
      ((schnorrFork g p C hC qH qS A (g ^ x.val)).bind fun x' => PMF.pure (decide (x' = x)))
        true := by
  rw [apply_eq_E, apply_eq_E, E_bind, schnorrFork, E_bind]
  refine E_mono _ fun P => ?_
  rw [E_map, E_bind]
  refine E_mono _ fun σ => ?_
  simp only [Function.comp_def]
  rw [apply_eq_E, E_bind]
  refine E_mono _ fun h => ?_
  rw [map_true]
  rcases hf : schnorrSimForge g (g ^ x.val) P (List.ofFn σ) (List.ofFn h) with _ | ⟨J, y, e, s⟩
  · have hk : forkIdx g (g ^ x.val) qH qS (P, σ) h = none := by
      unfold forkIdx; simp only [hf]
    simp only [hk]
    simp [E_const]
  · simp only
    rw [E_map]
    refine E_mono _ fun h' => ?_
    simp only [Function.comp_def]
    split_ifs with hev
    · rcases hk : forkIdx g (g ^ x.val) qH qS (P, σ) h with _ | i
      · rw [hk] at hev; simp at hev
      · rw [hk] at hev
        simp only [decide_eq_true_eq] at hev
        obtain ⟨y0, e0, s0, hf1, e', s', hf2, hne, hx⟩ :=
          fork_extract hg x qH qS P σ h h' i hk hev.1 hev.2
        rw [hf] at hf1
        simp only [Option.some.injEq, Prod.mk.injEq] at hf1
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hf1
        have hmix : (List.ofFn fun i' : Fin (qH + 1) => if i'.val < i.val then h i' else h' i') =
            List.ofFn fun j => if j < i then h j else h' j := rfl
        simp only [hmix, hf2]
        simp [hne, hx]
    · simp

lemma goodS_le (X : G) (P : SigProg G M p) (σs : List (ZMod p × ZMod p)) (hs : List (ZMod p)) :
    goodS g X (P.runSim g X [] 0 σs hs [] false) ≤
      badS (P.runSim g X [] 0 σs hs [] false) +
        (if (schnorrSimForge g X P σs hs).isSome then 1 else 0) := by
  unfold schnorrSimForge
  generalize P.runSim g X [] 0 σs hs [] false = r
  obtain ⟨⟨m, R, s⟩, ⟨e, _ | J⟩, Q, _ | _⟩ := r <;> simp only [goodS, badS] <;> split_ifs <;>
    simp_all

lemma forkIdx_isSome {X : G} {qH qS : ℕ} {P : SigProg G M p} (hW : P.Within qH qS)
    (σ : Fin qS → ZMod p × ZMod p) (h : Fin (qH + 1) → ZMod p) :
    (forkIdx g X qH qS (P, σ) h).isSome =
      (schnorrSimForge g X P (List.ofFn σ) (List.ofFn h)).isSome := by
  unfold forkIdx
  rcases hf : schnorrSimForge g X P (List.ofFn σ) (List.ofFn h) with _ | ⟨j, y, e, s⟩
  · rfl
  · have hj : j < qH + 1 := by
      obtain ⟨r1, -, -⟩ := simForge_spec hf
      have := runSim_idx_le (g := g) X P qH qS hW [] 0 (List.ofFn σ) (List.ofFn h) [] false j
        idxLt_nil (congrArg Prod.snd r1)
      omega
    simp [hj]

lemma accP_eq [NeZero p] (C : Finset (ZMod p)) (hC : C.Nonempty) {X : G} {qH qS : ℕ}
    {P : SigProg G M p} (hW : P.Within qH qS) :
    E ((iidPMF (schnorrSignCoin C hC) qS).map fun σ => (P, σ)) (fun ω =>
        ((iidPMF (PMF.uniformOfFinset C hC) (qH + 1)).map fun h =>
          (forkIdx g X qH qS ω h).isSome) true) =
      E (iidList (schnorrSignCoin C hC) qS) fun σs =>
        E (iidList (PMF.uniformOfFinset C hC) (qH + 1)) fun hs =>
          if (schnorrSimForge g X P σs hs).isSome then 1 else 0 := by
  rw [E_map]
  simp only [Function.comp_def, map_true, forkIdx_isSome hW]
  simp only [← E_iid_ofFn]

/-- **Accepting runs.** The forger's advantage is at most the probability that the simulated run
returns a list-indexed valid forgery, plus the probability `qS (qH + qS) / p` of `bad`. -/
lemma eps_le [NeZero p] (hg : orderOf g = p) (C : Finset (ZMod p)) (hC : C.Nonempty)
    (qH qS : ℕ) (A : SchnorrForger G M p) (hA : ∀ X, ∀ P ∈ (A X).support, P.Within qH qS) :
    schnorrEUFAdv g p C hC A ≤
      E (PMF.uniformOfFintype (ZMod p)) (fun x =>
        (((A (g ^ x.val)).bind fun P => (iidPMF (schnorrSignCoin C hC) qS).map fun σ => (P, σ)).bind
          fun ω => (iidPMF (PMF.uniformOfFinset C hC) (qH + 1)).map fun h =>
            (forkIdx g (g ^ x.val) qH qS ω h).isSome) true) +
      ((qS * (qH + qS) : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ := by
  rw [schnorrEUFAdv, schnorrEUFGame, apply_eq_E]
  rw [← E_const (PMF.uniformOfFintype (ZMod p)) (((qS * (qH + qS) : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹),
    ← E_add]
  refine E_mono _ fun x => ?_
  rw [apply_eq_E, apply_eq_E, E_bind]
  rw [← E_const (A (g ^ x.val)) (((qS * (qH + qS) : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹), ← E_add]
  refine E_mono_supp _ fun P hP => ?_
  have hW := hA _ P hP
  rw [accP_eq C hC hW]
  change winR g C hC x P (forget ([] : SimTable G M p)) [] ≤ _
  refine (coupling hg C hC x P qH qS hW [] 0 [] qS (qH + 1) le_rfl le_rfl
    (by intro y e h; simp [List.lookup] at h)).trans ?_
  refine (E_mono _ fun σs => E_mono _ fun hs => goodS_le _ P σs hs).trans ?_
  simp only [E_add]
  rw [add_comm]
  gcongr
  rw [E_comm]
  refine (E_mono _ fun hs => bad_bound hg C hC (g ^ x.val) P qH qS hW [] 0 [] qS hs le_rfl).trans ?_
  simp [E_const]

lemma real_bound {ι : Type*} [Fintype ι] (N : ℝ) (hN : (Fintype.card ι : ℝ) = N) (hN0 : 0 < N)
    (a f : ι → ℝ) (q c : ℝ) (hq : 0 < q) (hc : 0 < c)
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) (hf : ∀ i, a i * (a i / q - 1 / c) ≤ f i)
    (B : ℝ) (hB0 : 0 ≤ B) (hB : B ≤ ∑ i, N⁻¹ * a i) :
    B ^ 2 / q - 1 / c ≤ ∑ i, N⁻¹ * f i := by
  set S1 := ∑ i, a i with hS1def
  set S2 := ∑ i, a i ^ 2 with hS2def
  have hCS : S1 ^ 2 ≤ N * S2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := a)
    simpa [hN] using this
  have hS1 : S1 ≤ N := by
    calc S1 ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ => ha1 i
      _ = N := by simp [hN]
  have e1 : ∑ i, N⁻¹ * a i = N⁻¹ * S1 := by rw [Finset.mul_sum]
  have e2 : ∑ i, N⁻¹ * (a i * (a i / q - 1 / c)) ≤ ∑ i, N⁻¹ * f i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (inv_nonneg.2 hN0.le)
  have e3 : ∑ i, N⁻¹ * (a i * (a i / q - 1 / c)) = N⁻¹ * S2 / q - N⁻¹ * S1 / c := by
    rw [hS1def, hS2def, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1] at hB
  have hB2 : B ^ 2 ≤ N⁻¹ * S2 := by
    have h1 : B ^ 2 ≤ (N⁻¹ * S1) ^ 2 := pow_le_pow_left₀ hB0 hB 2
    have h2 : (N⁻¹ * S1) ^ 2 ≤ N⁻¹ * S2 := by
      rw [mul_pow]
      calc N⁻¹ ^ 2 * S1 ^ 2 ≤ N⁻¹ ^ 2 * (N * S2) :=
            mul_le_mul_of_nonneg_left hCS (by positivity)
        _ = N⁻¹ * S2 := by field_simp
    linarith
  have hA1 : N⁻¹ * S1 / c ≤ 1 / c := by
    gcongr
    calc N⁻¹ * S1 ≤ N⁻¹ * N := mul_le_mul_of_nonneg_left hS1 (inv_nonneg.2 hN0.le)
      _ = 1 := inv_mul_cancel₀ hN0.ne'
  have : B ^ 2 / q ≤ N⁻¹ * S2 / q := by gcongr
  linarith

/-- **Schnorr signatures are EUF-CMA secure in the ROM under DLOG.** For every forger making at
most `qH` hash and `qS` signing queries (on every branch), the forking reduction satisfies
`((ε - qS (qH + qS) / p)⁺)² / (qH + 1) - 1 / |C| ≤ Adv_dl`. -/
theorem schnorr_rom_security [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) (C : Finset (ZMod p))
    (hC : C.Nonempty) (qH qS : ℕ) (A : SchnorrForger G M p)
    (hA : ∀ X, ∀ P ∈ (A X).support, P.Within qH qS) :
    ((schnorrEUFAdv g p C hC A - (qS * (qH + qS) : ℝ≥0∞) / p).toReal) ^ 2 / (qH + 1) -
        1 / C.card ≤
      (dlogAdv g p (schnorrFork g p C hC qH qS A)).toReal := by
  let ν : ZMod p → PMF (SigProg G M p × (Fin qS → ZMod p × ZMod p)) := fun x =>
    (A (g ^ x.val)).bind fun P => (iidPMF (schnorrSignCoin C hC) qS).map fun σ => (P, σ)
  let acc : ZMod p → ℝ≥0∞ := fun x =>
    ((ν x).bind fun ω => (iidPMF (PMF.uniformOfFinset C hC) (qH + 1)).map fun h =>
      (forkIdx g (g ^ x.val) qH qS ω h).isSome) true
  let frk : ZMod p → ℝ≥0∞ := fun x =>
    ((ν x).bind fun ω => (iidPMF (PMF.uniformOfFinset C hC) (qH + 1)).bind fun h =>
      (iidPMF (PMF.uniformOfFinset C hC) (qH + 1)).map fun h' =>
        match forkIdx g (g ^ x.val) qH qS ω h with
        | none => false
        | some i => decide (forkIdx g (g ^ x.val) qH qS ω
            (fun j => if j < i then h j else h' j) = some i ∧ h i ≠ h' i)) true
  let game : ZMod p → ℝ≥0∞ := fun x =>
    ((schnorrFork g p C hC qH qS A (g ^ x.val)).bind fun x' => PMF.pure (decide (x' = x))) true
  have hGF : ∀ x, (acc x).toReal * ((acc x).toReal / ((qH + 1 : ℕ) : ℝ) - 1 / C.card) ≤
      (frk x).toReal := by
    intro x
    have := CCFork.general_forking (ν x) C hC (qH + 1) (forkIdx g (g ^ x.val) qH qS)
    convert this using 6
    rename_i ω
    funext h; congr 1; funext h'
    cases forkIdx g (g ^ x.val) qH qS ω h <;> rfl
  have hFk : ∀ x, frk x ≤ game x := fun x => fork_ge hg C hC qH qS A x
  have hdl : dlogAdv g p (schnorrFork g p C hC qH qS A) =
      E (PMF.uniformOfFintype (ZMod p)) game := by
    rw [dlogAdv, dlogGame, apply_eq_E]
  have heps := eps_le hg.orderOf_eq C hC qH qS A hA
  have hδ : (qS * (qH + qS) : ℝ≥0∞) / p = ((qS * (qH + qS) : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ := by
    push_cast; rw [div_eq_mul_inv]
  rw [hδ]
  have hacc1 : ∀ x, acc x ≤ 1 := fun x => PMF.coe_le_one _ _
  have hfrk1 : ∀ x, frk x ≤ 1 := fun x => PMF.coe_le_one _ _
  have hpinv : (p : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp [NeZero.ne p]
  have hsum : ∀ F : ZMod p → ℝ≥0∞, (∀ x, F x ≤ 1) →
      (E (PMF.uniformOfFintype (ZMod p)) F).toReal = ∑ x, (p : ℝ)⁻¹ * (F x).toReal := by
    intro F hF
    rw [E_uniform_zmod, ENNReal.toReal_sum]
    · simp [ENNReal.toReal_mul, ENNReal.toReal_inv]
    · intro x _
      exact ENNReal.mul_ne_top hpinv (ne_top_of_le_ne_top ENNReal.one_ne_top (hF x))
  have hdl' : (E (PMF.uniformOfFintype (ZMod p)) frk).toReal ≤
      (dlogAdv g p (schnorrFork g p C hC qH qS A)).toReal := by
    rw [hdl]
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
      (E_le_one _ fun x => PMF.coe_le_one _ _)) (E_mono _ hFk)
  have hB : (schnorrEUFAdv g p C hC A - ((qS * (qH + qS) : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹).toReal ≤
      (E (PMF.uniformOfFintype (ZMod p)) acc).toReal :=
    ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (E_le_one _ hacc1))
      (tsub_le_iff_right.2 heps)
  rw [hsum acc hacc1] at hB
  rw [hsum frk hfrk1] at hdl'
  have hc : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
  have hmain := real_bound (ι := ZMod p) (p : ℝ) (by simp [ZMod.card]) (by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p))
    (fun x => (acc x).toReal) (fun x => (frk x).toReal) ((qH : ℝ) + 1) (C.card) (by positivity) hc
    (fun x => ENNReal.toReal_nonneg)
    (fun x => ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hacc1 x))
    (fun x => by have := hGF x; push_cast at this; exact this) _ ENNReal.toReal_nonneg hB
  exact hmain.trans hdl'

/-- **Signature simulation.** The forger's advantage is at most the probability that the
simulated run (simulated signatures, programmed and list-answered oracle) returns a valid
list-indexed forgery, plus `qS (qH + qS) / p`. -/
theorem schnorr_sim_bound [NeZero p] (hg : orderOf g = p) (C : Finset (ZMod p))
    (hC : C.Nonempty) (qH qS : ℕ) (A : SchnorrForger G M p)
    (hA : ∀ X, ∀ P ∈ (A X).support, P.Within qH qS) :
    schnorrEUFAdv g p C hC A ≤
      ((PMF.uniformOfFintype (ZMod p)).bind fun x => (A (g ^ x.val)).bind fun P =>
        (iidPMF (schnorrSignCoin C hC) qS).bind fun σ =>
          (iidPMF (PMF.uniformOfFinset C hC) (qH + 1)).map fun h =>
            (schnorrSimForge g (g ^ x.val) P (List.ofFn σ) (List.ofFn h)).isSome) true +
        (qS * (qH + qS) : ℝ≥0∞) / p := by
  have hδ : (qS * (qH + qS) : ℝ≥0∞) / p = ((qS * (qH + qS) : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ := by
    push_cast; rw [div_eq_mul_inv]
  rw [hδ]
  refine (eps_le hg C hC qH qS A hA).trans ?_
  gcongr
  rw [apply_eq_E]
  refine E_mono _ fun x => ?_
  rw [apply_eq_E, apply_eq_E, E_bind]
  refine E_mono_supp _ fun P hP => le_of_eq ?_
  rw [E_map, apply_eq_E]
  simp only [Function.comp_def, forkIdx_isSome (hA _ P hP)]

/-- **Extraction from a fork.** If the simulated run on answers `h` returns a valid forgery with
list index `J`, and the rerun on answers that agree with `h` below `J` and with `h'` from `J`
on returns one with the same index, and `h J ≠ h' J`, then both forgeries are on the same point,
their challenges differ, and `(s - s')(e - e')⁻¹` is the secret key. -/
theorem schnorr_fork_extract [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) (x : ZMod p)
    (qH : ℕ) (P : SigProg G M p) (σs : List (ZMod p × ZMod p)) (h h' : Fin (qH + 1) → ZMod p)
    (J : ℕ) (hJ : J < qH + 1) (y y' : G × M) (e s e' s' : ZMod p)
    (h1 : schnorrSimForge g (g ^ x.val) P σs (List.ofFn h) = some (J, y, e, s))
    (h2 : schnorrSimForge g (g ^ x.val) P σs
      (List.ofFn fun i => if i.val < J then h i else h' i) = some (J, y', e', s'))
    (hne : h ⟨J, hJ⟩ ≠ h' ⟨J, hJ⟩) :
    y' = y ∧ e ≠ e' ∧ (s - s') * (e - e')⁻¹ = x := by
  obtain ⟨r1, y1, a1⟩ := simForge_spec h1
  obtain ⟨r2, y2, a2⟩ := simForge_spec h2
  set hs₀ := List.ofFn h
  set hs₁ := List.ofFn fun i : Fin (qH + 1) => if i.val < J then h i else h' i
  have hagree : ∀ j < J, hs₀.getD j 0 = hs₁.getD j 0 := by
    intro j hj
    have hj' : j < qH + 1 := hj.trans hJ
    have := getD_ofFn h ⟨j, hj'⟩
    have h'' := getD_ofFn (fun i : Fin (qH + 1) => if i.val < J then h i else h' i) ⟨j, hj'⟩
    simp only at this h''
    rw [this, h'', if_pos hj]
  have i1 := congrArg Prod.snd r1
  have i2 := congrArg Prod.snd r2
  have hpt := runSim_prefix (g := g) (g ^ x.val) hs₀ hs₁ J hagree P [] 0 σs [] false
    (Nat.zero_le _) idxLt_nil i1 i2
  have hyy : y' = y := by rw [y1, y2]; exact hpt.symm
  have hok : AnsOK ([] : SimTable G M p) hs₀ := by intro y e j h; simp [List.lookup] at h
  have hok' : AnsOK ([] : SimTable G M p) hs₁ := by intro y e j h; simp [List.lookup] at h
  have e1 := runSim_ans (g := g) (g ^ x.val) hs₀ P [] 0 σs [] false J hok i1
  have e2 := runSim_ans (g := g) (g ^ x.val) hs₁ P [] 0 σs [] false J hok' i2
  have ee1 : e = h ⟨J, hJ⟩ := by
    have := congrArg Prod.fst r1; simp only at this
    rw [← this]; exact e1.trans (getD_ofFn h ⟨J, hJ⟩)
  have ee2 : e' = h' ⟨J, hJ⟩ := by
    have := congrArg Prod.fst r2; simp only at this
    rw [← this]
    refine e2.trans ((getD_ofFn _ ⟨J, hJ⟩).trans ?_)
    simp
  have hne' : e ≠ e' := by rw [ee1, ee2]; exact hne
  refine ⟨hyy, hne', ?_⟩
  rw [hyy] at a2
  exact (gpow_injective hg.orderOf_eq
    (special_soundness hg (g ^ x.val) y.1 e s e' s' a1 a2 hne')).symm

end Final

end CCRom



open CryptologyCity

namespace JwsEddsaRom

private lemma aux_accepts_eq {A : Type} [AddCommGroup A] [DecidableEq A] (B : A) {L : ℕ}
    [NeZero L] (h R : Multiplicative A) (e s : ZMod L) :
    accepts B h R e s = schnorrAccepts (Multiplicative.ofAdd B) h R e s := by
  unfold accepts schnorrAccepts
  rw [decide_eq_decide]
  simp only [JwsEddsa.verifyCofactorless, codec, Option.some.injEq, exists_and_left,
    exists_eq_left', exists_eq_left, ZMod.val_lt, true_and]
  constructor
  · intro hEq
    apply Multiplicative.toAdd.injective
    simpa only [toAdd_pow, toAdd_mul, ofAdd_nsmul, toAdd_ofAdd] using hEq
  · intro hEq
    have hAdd := congrArg Multiplicative.toAdd hEq
    simpa only [toAdd_pow, toAdd_mul, ofAdd_nsmul, toAdd_ofAdd] using hAdd

private lemma aux_adv_eq {A : Type} [AddCommGroup A] [DecidableEq A] {M : Type*}
    [DecidableEq M] (B : A) (L : ℕ) [NeZero L] (C : Finset (ZMod L)) (hC : C.Nonempty)
    (F : SchnorrForger (Multiplicative A) M L) :
    eddsaEUFAdv B L C hC F = schnorrEUFAdv (Multiplicative.ofAdd B) L C hC F := by
  unfold eddsaEUFAdv eddsaEUFGame schnorrEUFAdv schnorrEUFGame
  simp only [aux_accepts_eq]

end JwsEddsaRom

theorem solution {A : Type} [AddCommGroup A] [DecidableEq A] {M : Type*} [DecidableEq M]
    (B : A) (L : ℕ) [Fact L.Prime] (hg : IsCyclicGroupOfOrder (Multiplicative.ofAdd B) L)
    (C : Finset (ZMod L)) (hC : C.Nonempty) (qH qS : ℕ)
    (F : SchnorrForger (Multiplicative A) M L)
    (hF : ∀ X, ∀ P ∈ (F X).support, P.Within qH qS) :
    ((JwsEddsaRom.eddsaEUFAdv B L C hC F - (qS * (qH + qS) : ℝ≥0∞) / L).toReal) ^ 2 /
        (qH + 1) - 1 / C.card ≤
      (dlogAdv (Multiplicative.ofAdd B) L
        (schnorrFork (Multiplicative.ofAdd B) L C hC qH qS F)).toReal := by
  rw [JwsEddsaRom.aux_adv_eq]
  exact CCRom.schnorr_rom_security hg C hC qH qS F hF
