-- Prove2me | solution 1 for OfflinePolicyLearning.Regret.uniform_pair_tail_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T21:02:54.211167+00:00
-- url     : https://prove2.me/submissions/90496946-bc09-4be7-9421-7e95cde10633

import Mathlib
import Definitions.hex_86.hex_a1.Def_OfflinePolicyLearning_Regret_Hamming


-- ===== from Chain.lean =====
section
open Finset Real

namespace OPLChain

/-- The sign `±1` attached to a Boolean. -/
noncomputable def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> simp [sgn]

lemma abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

/-- Uniform average over all sign vectors `σ : ι → Bool`. -/
noncomputable def ravg {ι : Type*} [Fintype ι] [DecidableEq ι] (F : (ι → Bool) → ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ Fintype.card ι) * ∑ σ : ι → Bool, F σ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma ravg_mono {F G : (ι → Bool) → ℝ} (h : ∀ σ, F σ ≤ G σ) : ravg F ≤ ravg G := by
  unfold ravg
  gcongr with σ
  exact h σ

lemma ravg_add (F G : (ι → Bool) → ℝ) : ravg (fun σ => F σ + G σ) = ravg F + ravg G := by
  unfold ravg; rw [Finset.sum_add_distrib]; ring

lemma ravg_const (c : ℝ) : ravg (fun _ : ι → Bool => c) = c := by
  unfold ravg
  simp [Fintype.card_fun, Fintype.card_bool]

lemma ravg_sum {κ : Type*} (s : Finset κ) (F : κ → (ι → Bool) → ℝ) :
    ravg (fun σ => ∑ k ∈ s, F k σ) = ∑ k ∈ s, ravg (F k) := by
  unfold ravg
  rw [Finset.sum_comm, Finset.mul_sum]

lemma ravg_exp (v : ι → ℝ) (t : ℝ) :
    ravg (fun σ => Real.exp (t * ∑ i, sgn (σ i) * v i)) = ∏ i, Real.cosh (t * v i) := by
  classical
  unfold ravg
  have h1 : ∀ σ : ι → Bool, Real.exp (t * ∑ i, sgn (σ i) * v i) =
      ∏ i, Real.exp (t * (sgn (σ i) * v i)) := by
    intro σ
    rw [Finset.mul_sum, Real.exp_sum]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i (b : Bool) => Real.exp (t * (sgn b * v i)))]
  have h2 : ∀ i, ∑ b : Bool, Real.exp (t * (sgn b * v i)) = 2 * Real.cosh (t * v i) := by
    intro i
    rw [Real.cosh_eq]
    simp [sgn]
    ring_nf
  simp_rw [h2]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  field_simp

lemma ravg_exp_le (v : ι → ℝ) (t r : ℝ) (hv : ∑ i, v i ^ 2 ≤ r ^ 2) :
    ravg (fun σ => Real.exp (t * ∑ i, sgn (σ i) * v i)) ≤ Real.exp (t ^ 2 * r ^ 2 / 2) := by
  rw [ravg_exp]
  calc ∏ i, Real.cosh (t * v i) ≤ ∏ i, Real.exp ((t * v i) ^ 2 / 2) := by
        apply Finset.prod_le_prod
        · intro i _; exact (Real.cosh_pos _).le
        · intro i _; exact Real.cosh_le_exp_half_sq _
    _ = Real.exp (t ^ 2 * (∑ i, v i ^ 2) / 2) := by
        rw [← Real.exp_sum]; congr 1
        rw [Finset.mul_sum, Finset.sum_div]
        congr 1; ext i; ring
    _ ≤ Real.exp (t ^ 2 * r ^ 2 / 2) := by
        apply Real.exp_le_exp.mpr
        have : 0 ≤ t ^ 2 := sq_nonneg t
        nlinarith

/-- Jensen for the uniform average: `exp (ravg F) ≤ ravg (exp ∘ F)`. -/
lemma exp_ravg_le (F : (ι → Bool) → ℝ) :
    Real.exp (ravg F) ≤ ravg (fun σ => Real.exp (F σ)) := by
  unfold ravg
  have hc : (Fintype.card (ι → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card ι := by
    simp [Fintype.card_fun, Fintype.card_bool]
  have hw : ∑ _σ : ι → Bool, (1 / (2 : ℝ) ^ Fintype.card ι) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
    field_simp
  have := (convexOn_exp).map_sum_le (t := (Finset.univ : Finset (ι → Bool)))
    (w := fun _ => 1 / (2 : ℝ) ^ Fintype.card ι) (p := F) (fun _ _ => by positivity) hw
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at this
  rw [Finset.mul_sum, Finset.mul_sum]
  exact this

/-- Massart's finite-class lemma, absolute-value form, for uniform random signs. -/
theorem massart_abs {κ : Type*} (T : Finset κ) (hT : T.Nonempty) (v : κ → ι → ℝ) (r : ℝ)
    (hr : 0 ≤ r) (hv : ∀ t ∈ T, ∑ i, v t i ^ 2 ≤ r ^ 2) :
    ravg (fun σ => T.sup' hT (fun t => |∑ i, sgn (σ i) * v t i|)) ≤
      r * Real.sqrt (2 * Real.log (2 * T.card)) := by
  set L := Real.log (2 * T.card) with hL
  have hcard : (1 : ℝ) ≤ T.card := by exact_mod_cast hT.card_pos
  have hLpos : 0 < L := Real.log_pos (by linarith)
  rcases hr.eq_or_lt with hr0 | hrpos
  · -- r = 0: everything vanishes
    subst hr0
    have hz : ∀ t ∈ T, ∀ i, v t i = 0 := by
      intro t ht i
      have h := hv t ht
      have hle : v t i ^ 2 ≤ ∑ j, v t j ^ 2 :=
        Finset.single_le_sum (f := fun j => v t j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have : v t i ^ 2 ≤ 0 := by simpa using hle.trans h
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg _))
    have : ∀ σ : ι → Bool, T.sup' hT (fun t => |∑ i, sgn (σ i) * v t i|) ≤ 0 := by
      intro σ
      apply Finset.sup'_le
      intro t ht
      simp [hz t ht]
    calc _ ≤ ravg (fun _ : ι → Bool => (0 : ℝ)) := ravg_mono this
      _ = 0 := ravg_const 0
      _ ≤ _ := by simp
  · -- r > 0
    set F := fun σ : ι → Bool => T.sup' hT (fun t => |∑ i, sgn (σ i) * v t i|) with hF
    have key : ∀ t : ℝ, 0 < t → t * ravg F ≤ L + t ^ 2 * r ^ 2 / 2 := by
      intro t ht
      have h1 : Real.exp (ravg (fun σ => t * F σ)) ≤ ravg (fun σ => Real.exp (t * F σ)) :=
        exp_ravg_le _
      have h2 : ∀ σ, Real.exp (t * F σ) ≤ ∑ s ∈ T,
          (Real.exp (t * ∑ i, sgn (σ i) * v s i) + Real.exp ((-t) * ∑ i, sgn (σ i) * v s i)) := by
        intro σ
        obtain ⟨s, hs, hsF⟩ := Finset.exists_mem_eq_sup' hT (fun t => |∑ i, sgn (σ i) * v t i|)
        have : Real.exp (t * F σ) ≤
            Real.exp (t * ∑ i, sgn (σ i) * v s i) + Real.exp ((-t) * ∑ i, sgn (σ i) * v s i) := by
          simp only [hF, hsF]
          rcases abs_cases (∑ i, sgn (σ i) * v s i) with ⟨h, _⟩ | ⟨h, _⟩
          · rw [h]; linarith [Real.exp_pos ((-t) * ∑ i, sgn (σ i) * v s i)]
          · rw [h]; have := Real.exp_pos (t * ∑ i, sgn (σ i) * v s i)
            rw [show t * -∑ i, sgn (σ i) * v s i = (-t) * ∑ i, sgn (σ i) * v s i by ring]
            linarith
        refine this.trans ?_
        exact Finset.single_le_sum (f := fun s => Real.exp (t * ∑ i, sgn (σ i) * v s i) +
          Real.exp ((-t) * ∑ i, sgn (σ i) * v s i))
          (fun s _ => by positivity) hs
      have h3 : ravg (fun σ => Real.exp (t * F σ)) ≤ 2 * T.card * Real.exp (t ^ 2 * r ^ 2 / 2) := by
        calc ravg (fun σ => Real.exp (t * F σ))
            ≤ ravg (fun σ => ∑ s ∈ T,
              (Real.exp (t * ∑ i, sgn (σ i) * v s i) + Real.exp ((-t) * ∑ i, sgn (σ i) * v s i))) :=
              ravg_mono h2
          _ = ∑ s ∈ T, (ravg (fun σ => Real.exp (t * ∑ i, sgn (σ i) * v s i)) +
                ravg (fun σ => Real.exp ((-t) * ∑ i, sgn (σ i) * v s i))) := by
              rw [ravg_sum]; congr 1; ext s; rw [ravg_add]
          _ ≤ ∑ s ∈ T, (Real.exp (t ^ 2 * r ^ 2 / 2) + Real.exp (t ^ 2 * r ^ 2 / 2)) := by
              apply Finset.sum_le_sum
              intro s hs
              have a1 := ravg_exp_le (v s) t r (hv s hs)
              have a2 := ravg_exp_le (v s) (-t) r (hv s hs)
              rw [neg_sq] at a2
              linarith
          _ = 2 * T.card * Real.exp (t ^ 2 * r ^ 2 / 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
      have h4 : ravg (fun σ => t * F σ) = t * ravg F := by
        unfold ravg; rw [← Finset.mul_sum]; ring
      rw [h4] at h1
      have h5 := h1.trans h3
      have h6 : t * ravg F ≤ Real.log (2 * T.card * Real.exp (t ^ 2 * r ^ 2 / 2)) := by
        rw [← Real.exp_le_exp, Real.exp_log (by positivity)]
        exact h5
      rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at h6
      exact h6
    set t := Real.sqrt (2 * L) / r with ht
    have hsq : 0 < Real.sqrt (2 * L) := Real.sqrt_pos.mpr (by linarith)
    have htpos : 0 < t := div_pos hsq hrpos
    have hk := key t htpos
    have hs2 : Real.sqrt (2 * L) ^ 2 = 2 * L := Real.sq_sqrt (by linarith)
    -- t * ravg F ≤ L + t^2 r^2/2 = L + L = 2L ; so ravg F ≤ 2L / t = r * sqrt(2L)
    have ht2 : t ^ 2 * r ^ 2 / 2 = L := by
      rw [ht, div_pow, hs2]; field_simp
    rw [ht2] at hk
    have : ravg F ≤ 2 * L / t := by
      rw [le_div_iff₀ htpos]; linarith
    calc ravg F ≤ 2 * L / t := this
      _ = r * Real.sqrt (2 * L) := by
        rw [ht]
        field_simp
        rw [hs2]

omit [DecidableEq ι] in
lemma abs_sum_sgn_le (σ : ι → Bool) (u : ι → ℝ) :
    |∑ i, sgn (σ i) * u i| ≤ Real.sqrt (Fintype.card ι) * Real.sqrt (∑ i, u i ^ 2) := by
  calc |∑ i, sgn (σ i) * u i| ≤ ∑ i, |sgn (σ i) * u i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, 1 * |u i| := by simp [abs_mul, abs_sgn]
    _ ≤ Real.sqrt (∑ i : ι, (1:ℝ) ^ 2) * Real.sqrt (∑ i, |u i| ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = Real.sqrt (Fintype.card ι) * Real.sqrt (∑ i, u i ^ 2) := by simp

/-- Dudley-type chaining for the Rademacher process over a finite set of vectors. -/
theorem chaining {κ : Type*} [DecidableEq κ] (T : Finset κ) (s0 : κ) (hs0 : s0 ∈ T)
    (a : κ → ι → ℝ) (R : ℝ) (hR : 0 ≤ R) (N : ℕ → ℕ) (hN0 : 1 ≤ N 0)
    (h0 : ∀ s ∈ T, ∑ i, (a s i - a s0 i) ^ 2 ≤ R ^ 2)
    (hcov : ∀ k : ℕ, ∃ C ⊆ T, C.card ≤ N (k + 1) ∧
      ∀ s ∈ T, ∃ c ∈ C, ∑ i, (a s i - a c i) ^ 2 ≤ (R * (1 / 2) ^ (k + 1)) ^ 2)
    (hsum : Summable fun k : ℕ =>
      (1 / 2 : ℝ) ^ (k + 1) * Real.sqrt (2 * Real.log (2 * ((N (k + 1) : ℝ) * N k)))) :
    ravg (fun σ => T.sup' ⟨s0, hs0⟩ (fun s => |∑ i, sgn (σ i) * (a s i - a s0 i)|)) ≤
      4 * R * ∑' k : ℕ,
        (1 / 2 : ℝ) ^ (k + 1) * Real.sqrt (2 * Real.log (2 * ((N (k + 1) : ℝ) * N k))) := by
  classical
  have hT : T.Nonempty := ⟨s0, hs0⟩
  choose C hCT hCcard hC using hcov
  -- projection maps
  let p : ℕ → κ → κ := fun k s => if h : s ∈ T then Classical.choose (hC k s h) else s0
  have hp : ∀ k, ∀ s ∈ T, p k s ∈ C k ∧
      ∑ i, (a s i - a (p k s) i) ^ 2 ≤ (R * (1 / 2) ^ (k + 1)) ^ 2 := by
    intro k s hs
    simp only [p, dif_pos hs]
    exact Classical.choose_spec (hC k s hs)
  let q : ℕ → κ → κ := fun k s => Nat.casesOn k s0 (fun k' => p k' s)
  have hq0 : ∀ s, q 0 s = s0 := fun s => rfl
  have hqs : ∀ k s, q (k + 1) s = p k s := fun k s => rfl
  have hqT : ∀ k, ∀ s ∈ T, q k s ∈ T := by
    intro k s hs
    cases k with
    | zero => exact hs0
    | succ k => exact hCT k (hp k s hs).1
  have hqd : ∀ k, ∀ s ∈ T, ∑ i, (a s i - a (q k s) i) ^ 2 ≤ (R * (1 / 2) ^ k) ^ 2 := by
    intro k s hs
    cases k with
    | zero => simpa [hq0] using h0 s hs
    | succ k => rw [hqs]; exact (hp k s hs).2
  -- the links
  let Lk : ℕ → Finset (κ × κ) := fun k => T.image (fun s => (q (k + 1) s, q k s))
  have hLne : ∀ k, (Lk k).Nonempty := fun k => hT.image _
  have hLcard : ∀ k, ((Lk k).card : ℝ) ≤ (N (k + 1) : ℝ) * N k := by
    intro k
    have hsub : Lk k ⊆ (T.image (q (k + 1))) ×ˢ (T.image (q k)) := by
      intro x hx
      simp only [Lk, Finset.mem_image] at hx
      obtain ⟨s, hs, rfl⟩ := hx
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hs, Finset.mem_image_of_mem _ hs⟩
    have h1 : (T.image (q (k + 1))).card ≤ N (k + 1) := by
      refine (Finset.card_le_card ?_).trans (hCcard k)
      intro x hx
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
      rw [hqs]; exact (hp k s hs).1
    have h2 : (T.image (q k)).card ≤ N k := by
      cases k with
      | zero =>
        have : T.image (q 0) ⊆ {s0} := by
          intro x hx
          obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
          simp [hq0]
        exact (Finset.card_le_card this).trans (by simpa using hN0)
      | succ k =>
        refine (Finset.card_le_card ?_).trans (hCcard k)
        intro x hx
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
        rw [hqs]; exact (hp k s hs).1
    have := Finset.card_le_card hsub
    rw [Finset.card_product] at this
    calc ((Lk k).card : ℝ) ≤ ((T.image (q (k + 1))).card * (T.image (q k)).card : ℕ) := by
          exact_mod_cast this
      _ ≤ (N (k + 1) : ℝ) * N k := by
          push_cast
          exact mul_le_mul (by exact_mod_cast h1) (by exact_mod_cast h2) (by positivity)
            (by positivity)
  have hLdist : ∀ k, ∀ pr ∈ Lk k, ∑ i, (a pr.1 i - a pr.2 i) ^ 2 ≤ (4 * R * (1 / 2) ^ (k + 1)) ^ 2 := by
    intro k pr hpr
    simp only [Lk, Finset.mem_image] at hpr
    obtain ⟨s, hs, rfl⟩ := hpr
    have e1 := hqd (k + 1) s hs
    have e2 := hqd k s hs
    have : ∀ i, (a (q (k + 1) s) i - a (q k s) i) ^ 2 ≤
        2 * (a s i - a (q (k + 1) s) i) ^ 2 + 2 * (a s i - a (q k s) i) ^ 2 := by
      intro i; nlinarith [sq_nonneg (a s i - a (q (k + 1) s) i + (a s i - a (q k s) i))]
    calc ∑ i, (a (q (k + 1) s) i - a (q k s) i) ^ 2
        ≤ ∑ i, (2 * (a s i - a (q (k + 1) s) i) ^ 2 + 2 * (a s i - a (q k s) i) ^ 2) :=
          Finset.sum_le_sum fun i _ => this i
      _ = 2 * ∑ i, (a s i - a (q (k + 1) s) i) ^ 2 + 2 * ∑ i, (a s i - a (q k s) i) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ 2 * (R * (1 / 2) ^ (k + 1)) ^ 2 + 2 * (R * (1 / 2) ^ k) ^ 2 := by linarith
      _ ≤ (4 * R * (1 / 2) ^ (k + 1)) ^ 2 := by
          have hX : 0 ≤ (R * (1 / 2) ^ k) ^ 2 := sq_nonneg _
          have e3 : (R * (1 / 2) ^ (k + 1)) ^ 2 = (R * (1 / 2) ^ k) ^ 2 / 4 := by ring
          have e4 : (4 * R * (1 / 2) ^ (k + 1)) ^ 2 = 4 * (R * (1 / 2) ^ k) ^ 2 := by ring
          rw [e3, e4]; linarith
  -- the link maxima
  let LinkMax : ℕ → (ι → Bool) → ℝ := fun k σ =>
    (Lk k).sup' (hLne k) (fun pr => |∑ i, sgn (σ i) * (a pr.1 i - a pr.2 i)|)
  have hLinkAvg : ∀ k, ravg (LinkMax k) ≤
      4 * R * ((1 / 2) ^ (k + 1) * Real.sqrt (2 * Real.log (2 * ((N (k + 1) : ℝ) * N k)))) := by
    intro k
    have hm := massart_abs (Lk k) (hLne k) (fun pr i => a pr.1 i - a pr.2 i)
      (4 * R * (1 / 2) ^ (k + 1)) (by positivity) (hLdist k)
    refine hm.trans ?_
    have hc1 : (1 : ℝ) ≤ (Lk k).card := by exact_mod_cast (hLne k).card_pos
    have : Real.sqrt (2 * Real.log (2 * ((Lk k).card : ℝ))) ≤
        Real.sqrt (2 * Real.log (2 * ((N (k + 1) : ℝ) * N k))) := by
      apply Real.sqrt_le_sqrt
      have := Real.log_le_log (by positivity : (0:ℝ) < 2 * (Lk k).card)
        (by linarith [hLcard k] : 2 * ((Lk k).card : ℝ) ≤ 2 * ((N (k + 1) : ℝ) * N k))
      linarith
    calc 4 * R * (1 / 2) ^ (k + 1) * Real.sqrt (2 * Real.log (2 * ((Lk k).card : ℝ)))
        ≤ 4 * R * (1 / 2) ^ (k + 1) * Real.sqrt (2 * Real.log (2 * ((N (k + 1) : ℝ) * N k))) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  -- bound for each K
  set J := ∑' k : ℕ,
    (1 / 2 : ℝ) ^ (k + 1) * Real.sqrt (2 * Real.log (2 * ((N (k + 1) : ℝ) * N k))) with hJ
  have hnn : ∀ k : ℕ, 0 ≤ (1 / 2 : ℝ) ^ (k + 1) *
      Real.sqrt (2 * Real.log (2 * ((N (k + 1) : ℝ) * N k))) := fun k => by positivity
  have hK : ∀ K : ℕ, ravg (fun σ => T.sup' hT (fun s => |∑ i, sgn (σ i) * (a s i - a s0 i)|)) ≤
      4 * R * J + Real.sqrt (Fintype.card ι) * (R * (1 / 2) ^ K) := by
    intro K
    have hpt : ∀ σ : ι → Bool, T.sup' hT (fun s => |∑ i, sgn (σ i) * (a s i - a s0 i)|) ≤
        ∑ k ∈ Finset.range K, LinkMax k σ + Real.sqrt (Fintype.card ι) * (R * (1 / 2) ^ K) := by
      intro σ
      apply Finset.sup'_le
      intro s hs
      set Y : κ → ℝ := fun t => ∑ i, sgn (σ i) * a t i with hY
      have hdiff : ∀ t t', ∑ i, sgn (σ i) * (a t i - a t' i) = Y t - Y t' := by
        intro t t'; simp only [hY, ← Finset.sum_sub_distrib]; congr 1; ext i; ring
      have htel : Y s - Y s0 = ∑ k ∈ Finset.range K, (Y (q (k + 1) s) - Y (q k s)) +
          (Y s - Y (q K s)) := by
        rw [Finset.sum_range_sub (fun k => Y (q k s)), hq0]; ring
      rw [hdiff, htel]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [← hdiff]
        exact Finset.le_sup' (fun pr : κ × κ => |∑ i, sgn (σ i) * (a pr.1 i - a pr.2 i)|)
          (Finset.mem_image_of_mem (fun s => (q (k + 1) s, q k s)) hs)
      · rw [← hdiff]
        refine (abs_sum_sgn_le σ _).trans ?_
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        rw [← Real.sqrt_sq (by positivity : 0 ≤ R * (1 / 2) ^ K)]
        exact Real.sqrt_le_sqrt (hqd K s hs)
    calc _ ≤ ravg (fun σ => ∑ k ∈ Finset.range K, LinkMax k σ +
            Real.sqrt (Fintype.card ι) * (R * (1 / 2) ^ K)) := ravg_mono hpt
      _ = ∑ k ∈ Finset.range K, ravg (LinkMax k) +
            Real.sqrt (Fintype.card ι) * (R * (1 / 2) ^ K) := by
          rw [ravg_add, ravg_sum, ravg_const]
      _ ≤ ∑ k ∈ Finset.range K, 4 * R * ((1 / 2) ^ (k + 1) *
            Real.sqrt (2 * Real.log (2 * ((N (k + 1) : ℝ) * N k)))) +
            Real.sqrt (Fintype.card ι) * (R * (1 / 2) ^ K) := by
          gcongr with k hk; exact hLinkAvg k
      _ ≤ 4 * R * J + Real.sqrt (Fintype.card ι) * (R * (1 / 2) ^ K) := by
          rw [← Finset.mul_sum]
          gcongr
          exact hsum.sum_le_tsum _ (fun k _ => hnn k)
  have hlim : Filter.Tendsto (fun K : ℕ => 4 * R * J + Real.sqrt (Fintype.card ι) * (R * (1 / 2) ^ K))
      Filter.atTop (nhds (4 * R * J + Real.sqrt (Fintype.card ι) * (R * 0))) := by
    apply Filter.Tendsto.const_add
    apply Filter.Tendsto.const_mul
    apply Filter.Tendsto.const_mul
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simp only [mul_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim hK

end OPLChain
end


-- ===== from Cover.lean =====
section
open Finset
open OfflinePolicyLearning.Regret

namespace OPLChain

variable {X : Type*} {d : ℕ}

lemma hammingCoverNumOn_mono {m : ℕ} {δ δ' : ℝ} (h : δ ≤ δ') (Pol : Set (X → Fin d))
    (x : Fin m → X) (hne : ∃ K, ∃ c : Fin K → (X → Fin d), (∀ i, c i ∈ Pol) ∧
      ∀ π ∈ Pol, ∃ i, hammingDist x π (c i) ≤ δ) :
    hammingCoverNumOn δ' Pol x ≤ hammingCoverNumOn δ Pol x := by
  unfold hammingCoverNumOn
  apply Nat.sInf_le
  have := Nat.sInf_mem hne
  obtain ⟨c, hc, hcov⟩ := this
  exact ⟨c, hc, fun π hπ => by obtain ⟨i, hi⟩ := hcov π hπ; exact ⟨i, hi.trans h⟩⟩

/-- On finitely many points a finite exact cover always exists. -/
lemma exists_cover (m : ℕ) (Pol : Set (X → Fin d)) (x : Fin m → X) (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ K, ∃ c : Fin K → (X → Fin d), (∀ i, c i ∈ Pol) ∧
      ∀ π ∈ Pol, ∃ i, hammingDist x π (c i) ≤ δ := by
  classical
  let P : Finset (Fin m → Fin d) :=
    Finset.univ.filter (fun s => ∃ π ∈ Pol, ∀ i, π (x i) = s i)
  have hP : ∀ s : P, ∃ π ∈ Pol, ∀ i, π (x i) = s.1 i := fun s => (Finset.mem_filter.mp s.2).2
  let pol : P → (X → Fin d) := fun s => Classical.choose (hP s)
  have hpol : ∀ s, pol s ∈ Pol ∧ ∀ i, pol s (x i) = s.1 i := fun s => Classical.choose_spec (hP s)
  let e := (Fintype.equivFin P)
  refine ⟨Fintype.card P, fun j => pol (e.symm j), fun j => (hpol _).1, ?_⟩
  intro π hπ
  let s : P := ⟨fun i => π (x i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, π, hπ, fun _ => rfl⟩⟩
  refine ⟨e s, ?_⟩
  simp only [Equiv.symm_apply_apply]
  unfold OfflinePolicyLearning.Regret.hammingDist
  have : (Finset.univ.filter fun j => π (x j) ≠ pol s (x j)) = ∅ := by
    apply Finset.filter_false_of_mem
    intro j _
    rw [(hpol s).2 j]
    simp [s]
  rw [this]; simpa using hδ

lemma hammingCoverNum_anti {δ δ' : ℝ} (hδ : 0 ≤ δ) (h : δ ≤ δ') (Pol : Set (X → Fin d)) :
    hammingCoverNum δ' Pol ≤ hammingCoverNum δ Pol := by
  unfold hammingCoverNum
  apply iSup₂_le
  intro m hm
  apply iSup_le
  intro x
  refine le_trans ?_ (le_iSup₂_of_le m hm (le_iSup_of_le x le_rfl))
  exact_mod_cast hammingCoverNumOn_mono h Pol x (exists_cover m Pol x δ hδ)

/-- A cover of size at most `N_H(δ)` on any given finite point sequence. -/
lemma exists_cover_finset (m : ℕ) (hm : 1 ≤ m) (Pol : Set (X → Fin d)) (x : Fin m → X) (δ : ℝ)
    (hδ : 0 ≤ δ) (hN : hammingCoverNum δ Pol ≠ ⊤) :
    ∃ C : Finset (X → Fin d), (∀ c ∈ C, c ∈ Pol) ∧ C.card ≤ (hammingCoverNum δ Pol).toNat ∧
      ∀ π ∈ Pol, ∃ c ∈ C, hammingDist x π c ≤ δ := by
  classical
  obtain ⟨c, hc, hcov⟩ := Nat.sInf_mem (exists_cover m Pol x δ hδ)
  refine ⟨Finset.univ.image c, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact hc i
  · refine (Finset.card_image_le).trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
    have h1 : (hammingCoverNumOn δ Pol x : ℕ∞) ≤ hammingCoverNum δ Pol := by
      unfold hammingCoverNum
      exact le_iSup₂_of_le m hm (le_iSup_of_le x le_rfl)
    have h2 := ENat.toNat_le_toNat h1 hN
    simp only [ENat.toNat_natCast] at h2
    exact h2
  · intro π hπ
    obtain ⟨i, hi⟩ := hcov π hπ
    exact ⟨c i, Finset.mem_image_of_mem _ (Finset.mem_univ _), hi⟩

/-- Indicator of disagreement. -/
noncomputable def dis {Y : Type*} (u v : Y) : ℝ := by
  classical exact if u = v then 0 else 1

lemma dis_nonneg {Y : Type*} (u v : Y) : 0 ≤ dis u v := by
  unfold dis; split_ifs <;> norm_num

lemma dis_le_one {Y : Type*} (u v : Y) : dis u v ≤ 1 := by
  unfold dis; split_ifs <;> norm_num

lemma dis_self {Y : Type*} (u : Y) : dis u u = 0 := by
  simp [dis]

/-- Counting the disagreements on a sequence with repetitions. -/
lemma card_filter_repeat {n : ℕ} (r : Fin n → ℕ) (P : Fin n → Prop) [DecidablePred P] :
    ((Finset.univ.filter fun j : Fin (∑ a, r a) => P (finSigmaFinEquiv.symm j).1).card : ℝ) =
      ∑ a, (r a : ℝ) * (if P a then 1 else 0) := by
  classical
  rw [Finset.card_filter]
  push_cast
  rw [← Fintype.sum_equiv finSigmaFinEquiv (fun q : (Σ a : Fin n, Fin (r a)) =>
      (if P q.1 then (1:ℝ) else 0)) (fun j => if P (finSigmaFinEquiv.symm j).1 then (1:ℝ) else 0)
      (fun q => by simp)]
  rw [Fintype.sum_sigma]
  congr 1; ext a
  split_ifs <;> simp

/-- Weighted Hamming covers from uniform Hamming covers, by repeating points. -/
theorem exists_weighted_cover {ι : Type*} [Fintype ι] (Pol : Set (X → Fin d)) (x : ι → X)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (δ : ℝ) (hδ : 0 < δ) (hN : hammingCoverNum δ Pol ≠ ⊤) :
    ∃ C : Finset (X → Fin d), (∀ c ∈ C, c ∈ Pol) ∧ C.card ≤ max 1 (hammingCoverNum δ Pol).toNat ∧
      ∀ π ∈ Pol, ∃ c ∈ C, ∑ i, w i * dis (π (x i)) (c (x i)) ≤ 2 * δ * ∑ i, w i := by
  classical
  rcases Set.eq_empty_or_nonempty Pol with hP | ⟨π0, hπ0⟩
  · exact ⟨∅, by simp, by simp, by simp [hP]⟩
  set W := ∑ i, w i with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ => hw i
  rcases hW0.eq_or_lt with hWz | hWpos
  · refine ⟨{π0}, by simpa using hπ0, by simp, fun π _ => ⟨π0, by simp, ?_⟩⟩
    rw [← hWz]
    have : ∑ i, w i * dis (π (x i)) (π0 (x i)) ≤ ∑ i, w i :=
      Finset.sum_le_sum fun i _ => by
        have := dis_le_one (π (x i)) (π0 (x i)); nlinarith [hw i, dis_nonneg (π (x i)) (π0 (x i))]
    linarith
  -- W > 0
  set n := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  set L : ℝ := n / W + 1 with hL
  have hLpos : 0 < L := by positivity
  let r : Fin n → ℕ := fun a => ⌈L * w (e.symm a)⌉₊
  set M := ∑ a, r a with hM
  -- some weight is positive
  obtain ⟨i0, hi0⟩ : ∃ i, 0 < w i := by
    by_contra hcon
    push Not at hcon
    have : W ≤ 0 := Finset.sum_nonpos fun i _ => hcon i
    linarith
  have hM1 : 1 ≤ M := by
    have : 1 ≤ r (e i0) := by
      simp only [r, Equiv.symm_apply_apply]
      exact Nat.one_le_iff_ne_zero.mpr (by
        rw [Ne, Nat.ceil_eq_zero, not_le]; positivity)
    exact this.trans (Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  let y : Fin M → X := fun j => x (e.symm (finSigmaFinEquiv.symm j).1)
  obtain ⟨C, hCP, hCcard, hCcov⟩ := exists_cover_finset M hM1 Pol y δ hδ.le hN
  refine ⟨C, hCP, hCcard.trans (le_max_right _ _), ?_⟩
  intro π hπ
  obtain ⟨c, hc, hdist⟩ := hCcov π hπ
  refine ⟨c, hc, ?_⟩
  -- count
  have hcount := card_filter_repeat r (fun a => π (x (e.symm a)) ≠ c (x (e.symm a)))
  unfold OfflinePolicyLearning.Regret.hammingDist at hdist
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  rw [div_le_iff₀ hMpos] at hdist
  have hcount' : ∑ a, (r a : ℝ) * dis (π (x (e.symm a))) (c (x (e.symm a))) ≤ δ * M := by
    have : ∑ a, (r a : ℝ) * dis (π (x (e.symm a))) (c (x (e.symm a))) =
        ((Finset.univ.filter fun j : Fin M => π (y j) ≠ c (y j)).card : ℝ) := by
      rw [show (Finset.univ.filter fun j : Fin M => π (y j) ≠ c (y j)) =
        (Finset.univ.filter fun j : Fin (∑ a, r a) =>
          (fun a => π (x (e.symm a)) ≠ c (x (e.symm a))) (finSigmaFinEquiv.symm j).1) from rfl]
      rw [hcount]
      congr 1; ext a; unfold dis; split_ifs <;> simp_all
    rw [this]; linarith
  -- weights vs multiplicities
  have hwr : ∀ a, L * w (e.symm a) ≤ r a := fun a => Nat.le_ceil _
  have hrw : ∀ a, (r a : ℝ) ≤ L * w (e.symm a) + 1 := fun a =>
    (Nat.ceil_lt_add_one (by have := hw (e.symm a); positivity)).le
  have hMle : (M : ℝ) ≤ L * W + n := by
    have : (M : ℝ) = ∑ a, (r a : ℝ) := by simp [hM]
    rw [this]
    calc ∑ a, (r a : ℝ) ≤ ∑ a, (L * w (e.symm a) + 1) := Finset.sum_le_sum fun a _ => hrw a
      _ = L * W + n := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hW]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        congr 2
        exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  have hsum_e : ∑ i, w i * dis (π (x i)) (c (x i)) =
      ∑ a, w (e.symm a) * dis (π (x (e.symm a))) (c (x (e.symm a))) :=
    (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).symm
  rw [hsum_e]
  have h1 : L * ∑ a, w (e.symm a) * dis (π (x (e.symm a))) (c (x (e.symm a))) ≤ δ * M := by
    refine le_trans ?_ hcount'
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    have := dis_nonneg (π (x (e.symm a))) (c (x (e.symm a)))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hwr a) this
  have h2 : δ * M ≤ δ * (L * W + n) := mul_le_mul_of_nonneg_left hMle hδ.le
  have h3 : (n : ℝ) ≤ L * W := by
    rw [hL, add_mul, div_mul_cancel₀ _ hWpos.ne']; linarith
  have h4 : δ * (L * W + n) ≤ L * (2 * δ * W) := by nlinarith
  have := h1.trans (h2.trans h4)
  exact le_of_mul_le_mul_left this hLpos

end OPLChain
end


-- ===== from PairChain.lean =====
section
open Finset MeasureTheory
open OfflinePolicyLearning.Regret

namespace OPLChain

variable {X : Type*} {d : ℕ}

/-- `max 1 N_H((1/4)^(k+1), Π)` as a natural number. -/
noncomputable def Nh (Pol : Set (X → Fin d)) (k : ℕ) : ℕ :=
  max 1 (hammingCoverNum ((1 / 4 : ℝ) ^ (k + 1)) Pol).toNat

/-- The terms of the chaining series of the class. -/
noncomputable def Jterm (Pol : Set (X → Fin d)) (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (k + 1) * Real.sqrt (2 * Real.log (2 * (((Nh Pol (k + 1) ^ 2 : ℕ) : ℝ) *
    ((Nh Pol k ^ 2 : ℕ) : ℝ))))

lemma Jterm_nonneg (Pol : Set (X → Fin d)) (k : ℕ) : 0 ≤ Jterm Pol k := by
  unfold Jterm; positivity

/-- The pair patterns realized by `Π × Π` on the points `χ (z i)`. -/
noncomputable def realized {W ι : Type*} [Fintype ι] [DecidableEq ι] (Pol : Set (X → Fin d))
    (χ : W → X) (z : ι → W) : Finset (ι → Fin d × Fin d) := by
  classical
  exact Finset.univ.filter
    (fun s => ∃ πa ∈ Pol, ∃ πb ∈ Pol, ∀ i, s i = (πa (χ (z i)), πb (χ (z i))))

lemma mem_realized {W ι : Type*} [Fintype ι] [DecidableEq ι] (Pol : Set (X → Fin d))
    (χ : W → X) (z : ι → W) (s : ι → Fin d × Fin d) :
    s ∈ realized Pol χ z ↔ ∃ πa ∈ Pol, ∃ πb ∈ Pol, ∀ i, s i = (πa (χ (z i)), πb (χ (z i))) := by
  classical
  unfold realized
  simp

lemma realized_nonempty {W ι : Type*} [Fintype ι] [DecidableEq ι] (Pol : Set (X → Fin d))
    (hPol : Pol.Nonempty) (χ : W → X) (z : ι → W) : (realized Pol χ z).Nonempty := by
  obtain ⟨π0, h0⟩ := hPol
  exact ⟨fun i => (π0 (χ (z i)), π0 (χ (z i))), (mem_realized _ _ _ _).mpr ⟨π0, h0, π0, h0,
    fun _ => rfl⟩⟩

/-- Chaining for the Rademacher process indexed by pairs of policies, with weights. -/
theorem pair_chaining {W ι : Type*} [Fintype ι] [DecidableEq ι] (Pol : Set (X → Fin d))
    (hPol : Pol.Nonempty) (χ : W → X) (z : ι → W) (φ : W → Fin d × Fin d → ℝ)
    (hφ0 : ∀ w l, φ w (l, l) = 0) (β : W → ℝ) (hβ : ∀ w l, |φ w l| ≤ β w)
    (hfin : ∀ k : ℕ, hammingCoverNum ((1 / 4 : ℝ) ^ (k + 1)) Pol ≠ ⊤)
    (hsum : Summable (Jterm Pol)) :
    ravg (fun σ => (realized Pol χ z).sup' (realized_nonempty Pol hPol χ z)
        (fun s => |∑ i, sgn (σ i) * φ (z i) (s i)|)) ≤
      8 * Real.sqrt (∑ i, β (z i) ^ 2) * ∑' k, Jterm Pol k := by
  classical
  obtain ⟨π0, hπ0⟩ := hPol
  set T := realized Pol χ z with hT
  set W := ∑ i, β (z i) ^ 2 with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ => sq_nonneg _
  set s0 : ι → Fin d × Fin d := fun i => (π0 (χ (z i)), π0 (χ (z i))) with hs0
  have hs0T : s0 ∈ T := (mem_realized _ _ _ _).mpr ⟨π0, hπ0, π0, hπ0, fun _ => rfl⟩
  set a : (ι → Fin d × Fin d) → ι → ℝ := fun s i => φ (z i) (s i) with ha
  have has0 : ∀ i, a s0 i = 0 := fun i => hφ0 _ _
  have hsq : ∀ s i, a s i ^ 2 ≤ β (z i) ^ 2 := by
    intro s i
    have h := hβ (z i) (s i)
    have : |a s i| ^ 2 ≤ β (z i) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    simpa [sq_abs] using this
  have hβnn : ∀ (s : ι → Fin d × Fin d) (i : ι), 0 ≤ β (z i) := fun s i =>
    (abs_nonneg _).trans (hβ (z i) (s i))
  set R := 2 * Real.sqrt W with hR
  have hRnn : 0 ≤ R := by positivity
  have hR2 : R ^ 2 = 4 * W := by rw [hR, mul_pow, Real.sq_sqrt hW0]; norm_num
  have h0 : ∀ s ∈ T, ∑ i, (a s i - a s0 i) ^ 2 ≤ R ^ 2 := by
    intro s _
    simp only [has0, sub_zero]
    rw [hR2]
    calc ∑ i, a s i ^ 2 ≤ W := Finset.sum_le_sum fun i _ => hsq s i
      _ ≤ 4 * W := by linarith
  have hcov : ∀ k : ℕ, ∃ C ⊆ T, C.card ≤ (fun k => Nh Pol k ^ 2) (k + 1) ∧
      ∀ s ∈ T, ∃ c ∈ C, ∑ i, (a s i - a c i) ^ 2 ≤ (R * (1 / 2) ^ (k + 1)) ^ 2 := by
    intro k
    set δ : ℝ := (1 / 4) ^ (k + 2) with hδ
    have hδpos : 0 < δ := by positivity
    obtain ⟨Ca, hCaP, hCacard, hCacov⟩ := exists_weighted_cover Pol (fun i => χ (z i))
      (fun i => β (z i) ^ 2) (fun i => sq_nonneg _) δ hδpos (by
        have := hfin (k + 1); rwa [show k + 1 + 1 = k + 2 by ring] at this)
    let pat : (X → Fin d) × (X → Fin d) → (ι → Fin d × Fin d) :=
      fun cc i => (cc.1 (χ (z i)), cc.2 (χ (z i)))
    refine ⟨(Ca ×ˢ Ca).image pat, ?_, ?_, ?_⟩
    · intro s hs
      obtain ⟨cc, hcc, rfl⟩ := Finset.mem_image.mp hs
      rw [Finset.mem_product] at hcc
      exact (mem_realized _ _ _ _).mpr ⟨cc.1, hCaP _ hcc.1, cc.2, hCaP _ hcc.2, fun _ => rfl⟩
    · refine Finset.card_image_le.trans ?_
      rw [Finset.card_product]
      have : Ca.card ≤ Nh Pol (k + 1) := by
        refine hCacard.trans (le_of_eq ?_)
        unfold Nh; congr 3
      simp only
      rw [sq]
      exact Nat.mul_le_mul this this
    · intro s hs
      obtain ⟨πa, hπa, πb, hπb, hsab⟩ := (mem_realized _ _ _ _).mp hs
      obtain ⟨ca, hca, hda⟩ := hCacov πa hπa
      obtain ⟨cb, hcb, hdb⟩ := hCacov πb hπb
      refine ⟨pat (ca, cb), Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hca, hcb⟩), ?_⟩
      have hpt : ∀ i, (a s i - a (pat (ca, cb)) i) ^ 2 ≤
          4 * (β (z i) ^ 2 * dis (πa (χ (z i))) (ca (χ (z i))) +
            β (z i) ^ 2 * dis (πb (χ (z i))) (cb (χ (z i)))) := by
        intro i
        have hd1 := dis_nonneg (πa (χ (z i))) (ca (χ (z i)))
        have hd2 := dis_nonneg (πb (χ (z i))) (cb (χ (z i)))
        by_cases heq : s i = pat (ca, cb) i
        · have hz : a s i - a (pat (ca, cb)) i = 0 := by simp only [ha]; rw [heq]; ring
          rw [hz]
          have := sq_nonneg (β (z i))
          have : 0 ≤ 4 * (β (z i) ^ 2 * dis (πa (χ (z i))) (ca (χ (z i))) +
            β (z i) ^ 2 * dis (πb (χ (z i))) (cb (χ (z i)))) := by positivity
          simpa using this
        · have hdis : 1 ≤ dis (πa (χ (z i))) (ca (χ (z i))) +
              dis (πb (χ (z i))) (cb (χ (z i))) := by
            by_contra hcon
            have e1 : πa (χ (z i)) = ca (χ (z i)) := by
              by_contra hne
              have : dis (πa (χ (z i))) (ca (χ (z i))) = 1 := by simp [dis, hne]
              linarith
            have e2 : πb (χ (z i)) = cb (χ (z i)) := by
              by_contra hne
              have : dis (πb (χ (z i))) (cb (χ (z i))) = 1 := by simp [dis, hne]
              linarith
            exact heq (by rw [hsab i]; simp [pat, e1, e2])
          have hb1 := hβ (z i) (s i)
          have hb2 := hβ (z i) (pat (ca, cb) i)
          have hdiff : (a s i - a (pat (ca, cb)) i) ^ 2 ≤ 4 * β (z i) ^ 2 := by
            have : |a s i - a (pat (ca, cb)) i| ≤ 2 * β (z i) := by
              calc _ ≤ |a s i| + |a (pat (ca, cb)) i| := abs_sub _ _
                _ ≤ 2 * β (z i) := by simp only [ha]; linarith
            have h2 := pow_le_pow_left₀ (abs_nonneg _) this 2
            rw [sq_abs] at h2; nlinarith
          have hsqnn := sq_nonneg (β (z i))
          nlinarith
      calc ∑ i, (a s i - a (pat (ca, cb)) i) ^ 2
          ≤ ∑ i, 4 * (β (z i) ^ 2 * dis (πa (χ (z i))) (ca (χ (z i))) +
            β (z i) ^ 2 * dis (πb (χ (z i))) (cb (χ (z i)))) := Finset.sum_le_sum fun i _ => hpt i
        _ = 4 * (∑ i, β (z i) ^ 2 * dis (πa (χ (z i))) (ca (χ (z i))) +
            ∑ i, β (z i) ^ 2 * dis (πb (χ (z i))) (cb (χ (z i)))) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ 4 * (2 * δ * W + 2 * δ * W) := by gcongr
        _ = (R * (1 / 2) ^ (k + 1)) ^ 2 := by
          have h4 : ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 = (1 / 4) ^ (k + 1) := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [mul_pow, hR2, hδ, hW, h4]; ring
  have hN0 : 1 ≤ (fun k => Nh Pol k ^ 2) 0 := by
    simp only; unfold Nh; exact Nat.one_le_pow _ _ (by omega)
  have hmain := chaining T s0 hs0T a R hRnn (fun k => Nh Pol k ^ 2) hN0 h0 hcov
    hsum
  have hrw : ∀ σ : ι → Bool, (fun s => |∑ i, sgn (σ i) * (a s i - a s0 i)|) =
      (fun s => |∑ i, sgn (σ i) * φ (z i) (s i)|) := by
    intro σ; ext s; simp only [has0, sub_zero]; rfl
  simp_rw [hrw] at hmain
  calc _ ≤ _ := hmain
    _ = 8 * Real.sqrt W * ∑' k, Jterm Pol k := by
      rw [hR]; unfold Jterm; push_cast; ring

end OPLChain
end


-- ===== from Entropy.lean =====
section
open Finset MeasureTheory
open OfflinePolicyLearning.Regret

namespace OPLChain

variable {X : Type*} {d : ℕ}

/-- The integrand of the entropy integral. -/
noncomputable def entF (Pol : Set (X → Fin d)) (ε : ℝ) : ENNReal :=
  if hammingCoverNum (ε ^ 2) Pol = ⊤ then ⊤
  else ENNReal.ofReal (Real.sqrt (Real.log ((hammingCoverNum (ε ^ 2) Pol).toNat : ℝ)))

lemma entropyIntegral_eq (Pol : Set (X → Fin d)) :
    entropyIntegral Pol = ∫⁻ ε in Set.Ioc (0 : ℝ) 1, entF Pol ε := rfl

lemma coverNum_ne_top_of_entropy (Pol : Set (X → Fin d)) (hκ : entropyIntegral Pol ≠ ⊤)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) : hammingCoverNum δ Pol ≠ ⊤ := by
  intro htop
  apply hκ
  set a := Real.sqrt δ with ha
  have hapos : 0 < a := Real.sqrt_pos.mpr hδ
  have ha1 : a ≤ 1 := Real.sqrt_le_one.mpr hδ1
  have hf : ∀ ε ∈ Set.Ioc (0 : ℝ) a, entF Pol ε = ⊤ := by
    rintro ε ⟨hε0, hεa⟩
    unfold entF
    have hle : ε ^ 2 ≤ δ := by
      have : ε ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hε0.le hεa 2
      rwa [ha, Real.sq_sqrt hδ.le] at this
    have := hammingCoverNum_anti (by positivity) hle Pol
    rw [htop, top_le_iff] at this
    simp [this]
  rw [entropyIntegral_eq, eq_top_iff]
  calc (⊤ : ENNReal) = ∫⁻ ε in Set.Ioc (0 : ℝ) a, ⊤ := by
        rw [setLIntegral_const, Real.volume_Ioc, ENNReal.top_mul]
        simp [hapos]
    _ = ∫⁻ ε in Set.Ioc (0 : ℝ) a, entF Pol ε := by
        apply setLIntegral_congr_fun measurableSet_Ioc
        intro ε hε; rw [hf ε hε]
    _ ≤ ∫⁻ ε in Set.Ioc (0 : ℝ) 1, entF Pol ε :=
        lintegral_mono_set (Set.Ioc_subset_Ioc le_rfl ha1)

lemma hfin_of_entropy (Pol : Set (X → Fin d)) (hκ : entropyIntegral Pol ≠ ⊤) (k : ℕ) :
    hammingCoverNum ((1 / 4 : ℝ) ^ (k + 1)) Pol ≠ ⊤ :=
  coverNum_ne_top_of_entropy Pol hκ _ (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num))

/-- `√(log Nh k)`. -/
noncomputable def gN (Pol : Set (X → Fin d)) (k : ℕ) : ℝ := Real.sqrt (Real.log (Nh Pol k))

lemma gN_nonneg (Pol : Set (X → Fin d)) (k : ℕ) : 0 ≤ gN Pol k := Real.sqrt_nonneg _

lemma Nh_pos (Pol : Set (X → Fin d)) (k : ℕ) : (1 : ℝ) ≤ Nh Pol k := by
  unfold Nh; exact_mod_cast le_max_left _ _

lemma gN_le_entF (Pol : Set (X → Fin d)) (k : ℕ) (ε : ℝ) (hε0 : 0 < ε)
    (hε : ε ≤ (1 / 2) ^ (k + 1)) : ENNReal.ofReal (gN Pol k) ≤ entF Pol ε := by
  unfold entF
  split_ifs with htop
  · exact le_top
  · apply ENNReal.ofReal_le_ofReal
    unfold gN Nh
    have hle : ε ^ 2 ≤ (1 / 4 : ℝ) ^ (k + 1) := by
      have : ε ^ 2 ≤ ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 := pow_le_pow_left₀ hε0.le hε 2
      rwa [← pow_mul, mul_comm, pow_mul, show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num] at this
    have hanti := hammingCoverNum_anti (by positivity) hle Pol
    have hnat := ENat.toNat_le_toNat hanti htop
    apply Real.sqrt_le_sqrt
    rcases Nat.eq_zero_or_pos (hammingCoverNum ((1 / 4 : ℝ) ^ (k + 1)) Pol).toNat with h0 | hpos
    · rw [h0]; simp only [zero_le, max_eq_left, Nat.cast_one, Real.log_one]
      exact Real.log_natCast_nonneg _
    · rw [max_eq_right hpos]
      exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hnat)

lemma summable_gN (Pol : Set (X → Fin d)) (hκ : entropyIntegral Pol ≠ ⊤) :
    Summable fun k : ℕ => (1 / 2 : ℝ) ^ k * gN Pol k := by
  -- partial sums of (1/2)^(k+2) gN k are bounded by κ
  let I : ℕ → Set ℝ := fun k => Set.Ioc ((1 / 2 : ℝ) ^ (k + 2)) ((1 / 2) ^ (k + 1))
  have hI : ∀ k, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2) * gN Pol k) ≤
      ∫⁻ ε in I k, entF Pol ε := by
    intro k
    have hvol : volume (I k) = ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2)) := by
      simp only [I, Real.volume_Ioc]; congr 1; ring
    calc ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2) * gN Pol k)
        = ENNReal.ofReal (gN Pol k) * volume (I k) := by
          rw [hvol, ← ENNReal.ofReal_mul (gN_nonneg _ _), mul_comm]
      _ = ∫⁻ ε in I k, ENNReal.ofReal (gN Pol k) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ ε in I k, entF Pol ε := by
          apply lintegral_mono_ae
          rw [ae_restrict_iff' measurableSet_Ioc]
          refine Filter.Eventually.of_forall fun ε hε => ?_
          exact gN_le_entF Pol k ε (lt_of_le_of_lt (by positivity) hε.1) hε.2
  have hdisj : Pairwise (Function.onFun Disjoint I) := by
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · -- k > j: I k lies below I j
      refine Set.disjoint_left.mpr fun ε hεj hεk => ?_
      have : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2) ^ (j + 2) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith [hεj.1, hεk.2]
    · refine Set.disjoint_left.mpr fun ε hεj hεk => ?_
      have : (1 / 2 : ℝ) ^ (j + 1) ≤ (1 / 2) ^ (k + 2) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith [hεj.2, hεk.1]
  have hsub : ∀ k, I k ⊆ Set.Ioc 0 1 := by
    intro k ε hε
    refine ⟨lt_of_le_of_lt (by positivity) hε.1, hε.2.trans ?_⟩
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hpart : ∀ K : ℕ, ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 2) * gN Pol k ≤
      (entropyIntegral Pol).toReal := by
    intro K
    have hsum : ENNReal.ofReal (∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 2) * gN Pol k) ≤
        entropyIntegral Pol := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by have := gN_nonneg Pol k; positivity)]
      calc ∑ k ∈ Finset.range K, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2) * gN Pol k)
          ≤ ∑ k ∈ Finset.range K, ∫⁻ ε in I k, entF Pol ε := Finset.sum_le_sum fun k _ => hI k
        _ = ∫⁻ ε in ⋃ k ∈ Finset.range K, I k, entF Pol ε := by
            rw [lintegral_biUnion_finset (fun j _ k _ hjk => hdisj hjk)
              (fun k _ => measurableSet_Ioc)]
        _ ≤ ∫⁻ ε in Set.Ioc (0 : ℝ) 1, entF Pol ε :=
            lintegral_mono_set (Set.iUnion₂_subset fun k _ => hsub k)
        _ = entropyIntegral Pol := rfl
    have := (ENNReal.ofReal_le_iff_le_toReal hκ).mp hsum
    exact this
  have hs : Summable fun k : ℕ => (1 / 2 : ℝ) ^ (k + 2) * gN Pol k :=
    summable_of_sum_range_le (fun k => by have := gN_nonneg Pol k; positivity) hpart
  have := hs.mul_left 4
  refine this.congr fun k => ?_
  rw [pow_add]; ring

lemma sqrt_add3_le (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.sqrt (a + b + c) ≤ Real.sqrt a + Real.sqrt b + Real.sqrt c := by
  rw [Real.sqrt_le_left (by positivity)]
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  have h3 := Real.sq_sqrt hc
  have := Real.sqrt_nonneg a
  have := Real.sqrt_nonneg b
  have := Real.sqrt_nonneg c
  nlinarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b),
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg c),
    mul_nonneg (Real.sqrt_nonneg b) (Real.sqrt_nonneg c)]

lemma Jterm_le (Pol : Set (X → Fin d)) (k : ℕ) :
    Jterm Pol k ≤ Real.sqrt (2 * Real.log 2) * (1 / 2 : ℝ) ^ (k + 1) +
      (1 / 2 : ℝ) ^ (k + 1) * gN Pol (k + 1) * 2 + (1 / 2 : ℝ) ^ k * gN Pol k := by
  unfold Jterm
  have h1 := Nh_pos Pol (k + 1)
  have h0 := Nh_pos Pol k
  have hlog : 2 * Real.log (2 * (((Nh Pol (k + 1) ^ 2 : ℕ) : ℝ) * ((Nh Pol k ^ 2 : ℕ) : ℝ))) =
      2 * Real.log 2 + 4 * Real.log (Nh Pol (k + 1)) + 4 * Real.log (Nh Pol k) := by
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [hlog]
  have l1 : 0 ≤ Real.log (Nh Pol (k + 1)) := Real.log_nonneg h1
  have l0 : 0 ≤ Real.log (Nh Pol k) := Real.log_nonneg h0
  have l2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hs := sqrt_add3_le (2 * Real.log 2) (4 * Real.log (Nh Pol (k + 1)))
    (4 * Real.log (Nh Pol k)) (by positivity) (by positivity) (by positivity)
  have e1 : Real.sqrt (4 * Real.log (Nh Pol (k + 1))) = 2 * gN Pol (k + 1) := by
    unfold gN; rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have e0 : Real.sqrt (4 * Real.log (Nh Pol k)) = 2 * gN Pol k := by
    unfold gN; rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [e1, e0] at hs
  have hp : (0 : ℝ) ≤ (1 / 2) ^ (k + 1) := by positivity
  calc (1 / 2 : ℝ) ^ (k + 1) * Real.sqrt (2 * Real.log 2 + 4 * Real.log (Nh Pol (k + 1)) +
        4 * Real.log (Nh Pol k))
      ≤ (1 / 2 : ℝ) ^ (k + 1) * (Real.sqrt (2 * Real.log 2) + 2 * gN Pol (k + 1) +
        2 * gN Pol k) := mul_le_mul_of_nonneg_left hs hp
    _ = _ := by rw [pow_succ]; ring

theorem summable_Jterm (Pol : Set (X → Fin d)) (hκ : entropyIntegral Pol ≠ ⊤) :
    Summable (Jterm Pol) := by
  have hg := summable_gN Pol hκ
  have hgeo : Summable fun k : ℕ => Real.sqrt (2 * Real.log 2) * (1 / 2 : ℝ) ^ (k + 1) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (add_left_injective 1) |>.mul_left _
  have hg1 : Summable fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * gN Pol (k + 1) * 2 :=
    ((summable_nat_add_iff 1).mpr hg).mul_right 2
  refine Summable.of_nonneg_of_le (fun k => Jterm_nonneg Pol k) (Jterm_le Pol) ?_
  exact (hgeo.add hg1).add hg

end OPLChain
end


-- ===== from Symm.lean =====
section
open MeasureTheory

namespace OPLChain

variable {W : Type*} [MeasurableSpace W] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The symmetrized two-sample supremum `sup_t |Σ_i σ_i (f_t(Z_i) − f_t(Z'_i))|`. -/
noncomputable def Hs {I : Type*} (f : I → W → ℝ) (σ : ι → Bool) (p : (ι → W) × (ι → W)) :
    ENNReal :=
  ⨆ t, ENNReal.ofReal |∑ i, sgn (σ i) * (f t (p.1 i) - f t (p.2 i))|

/-- The Rademacher supremum `sup_t |Σ_i σ_i f_t(Z_i)|`. -/
noncomputable def As {I : Type*} (f : I → W → ℝ) (σ : ι → Bool) (Z : ι → W) : ENNReal :=
  ⨆ t, ENNReal.ofReal |∑ i, sgn (σ i) * f t (Z i)|

/-- The coordinate swap determined by `σ`. -/
def swapE (σ : ι → Bool) : (ι → W × W) ≃ᵐ (ι → W × W) :=
  MeasurableEquiv.piCongrRight (fun i => if σ i then MeasurableEquiv.refl (W × W)
    else MeasurableEquiv.prodComm)

lemma swapE_apply (σ : ι → Bool) (p : ι → W × W) (i : ι) :
    swapE σ p i = if σ i then p i else (p i).swap := by
  show (if σ i then MeasurableEquiv.refl (W × W) else MeasurableEquiv.prodComm) (p i) = _
  by_cases h : σ i = true
  · simp [h]
  · simp [h]; rfl

lemma swapE_mp (ν : Measure W) [IsProbabilityMeasure ν] (σ : ι → Bool) :
    MeasurePreserving (swapE σ) (Measure.pi fun _ : ι => ν.prod ν)
      (Measure.pi fun _ : ι => ν.prod ν) := by
  have : ⇑(swapE (W := W) σ) = fun p i => (if σ i then MeasurableEquiv.refl (W × W)
      else MeasurableEquiv.prodComm) (p i) := rfl
  rw [this]
  apply measurePreserving_pi
  intro i
  cases σ i
  · exact Measure.measurePreserving_swap
  · exact MeasurePreserving.id _

lemma Hs_swap {I : Type*} (f : I → W → ℝ) (σ : ι → Bool) (p : ι → W × W) :
    Hs f (fun _ => true) (MeasurableEquiv.arrowProdEquivProdArrow W W ι (swapE σ p)) =
      Hs f σ (MeasurableEquiv.arrowProdEquivProdArrow W W ι p) := by
  unfold Hs
  congr 1; ext t; congr 2
  apply Finset.sum_congr rfl
  intro i _
  change sgn true * (f t (swapE σ p i).1 - f t (swapE σ p i).2) =
    sgn (σ i) * (f t (p i).1 - f t (p i).2)
  rw [swapE_apply]
  cases σ i <;> simp [sgn]

lemma lintegral_Hs_eq (ν : Measure W) [IsProbabilityMeasure ν] {I : Type*} (f : I → W → ℝ)
    (σ : ι → Bool) :
    ∫⁻ p, Hs f (fun _ => true) p ∂((Measure.pi fun _ : ι => ν).prod (Measure.pi fun _ : ι => ν)) =
      ∫⁻ p, Hs f σ p ∂((Measure.pi fun _ : ι => ν).prod (Measure.pi fun _ : ι => ν)) := by
  set E := MeasurableEquiv.arrowProdEquivProdArrow W W ι
  have hE := measurePreserving_arrowProdEquivProdArrow W W ι (fun _ => ν) (fun _ => ν)
  rw [← hE.lintegral_comp_emb E.measurableEmbedding, ← hE.lintegral_comp_emb E.measurableEmbedding]
  rw [← (swapE_mp ν σ).lintegral_comp_emb (swapE σ).measurableEmbedding]
  congr 1; ext p
  exact Hs_swap f σ p

lemma integral_coord {ν : Measure W} [IsProbabilityMeasure ν] (g : W → ℝ)
    (hg : Integrable g ν) (i : ι) :
    ∫ Z, g (Z i) ∂(Measure.pi fun _ : ι => ν) = ∫ w, g w ∂ν := by
  have hmp := measurePreserving_eval (fun _ : ι => ν) i
  have hg' : Integrable g (Measure.map (Function.eval i) (Measure.pi fun _ : ι => ν)) := by
    rw [hmp.map_eq]; exact hg
  conv_rhs => rw [← hmp.map_eq]
  rw [integral_map (measurable_pi_apply i).aemeasurable hg'.aestronglyMeasurable]

lemma integrable_coord {ν : Measure W} [IsProbabilityMeasure ν] (g : W → ℝ)
    (hg : Integrable g ν) (i : ι) :
    Integrable (fun Z : ι → W => g (Z i)) (Measure.pi fun _ : ι => ν) := by
  have hmp := measurePreserving_eval (fun _ : ι => ν) i
  exact (hmp.integrable_comp hg.aestronglyMeasurable).mpr hg

/-- Pointwise Jensen step of symmetrization. -/
lemma sym_step1 (ν : Measure W) [IsProbabilityMeasure ν] {I : Type*} (f : I → W → ℝ)
    (hf : ∀ t, Integrable (f t) ν) (Z : ι → W) :
    (⨆ t, ENNReal.ofReal |∑ i, (f t (Z i) - ∫ w, f t w ∂ν)|) ≤
      ∫⁻ Z', Hs f (fun _ => true) (Z, Z') ∂(Measure.pi fun _ : ι => ν) := by
  set μ := Measure.pi fun _ : ι => ν with hμ
  apply iSup_le
  intro t
  have hint : ∀ i, Integrable (fun Z' : ι → W => f t (Z i) - f t (Z' i)) μ :=
    fun i => (integrable_const _).sub (integrable_coord (f t) (hf t) i)
  have heq : ∑ i, (f t (Z i) - ∫ w, f t w ∂ν) =
      ∫ Z', ∑ i, (f t (Z i) - f t (Z' i)) ∂μ := by
    rw [integral_finsetSum _ (fun i _ => hint i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_sub (integrable_const _) (integrable_coord (f t) (hf t) i), integral_const,
      integral_coord (f t) (hf t) i]
    simp
  rw [heq]
  have hintS : Integrable (fun Z' : ι → W => ∑ i, (f t (Z i) - f t (Z' i))) μ :=
    integrable_finsetSum _ (fun i _ => hint i)
  calc ENNReal.ofReal |∫ Z', ∑ i, (f t (Z i) - f t (Z' i)) ∂μ|
      ≤ ENNReal.ofReal (∫ Z', |∑ i, (f t (Z i) - f t (Z' i))| ∂μ) :=
        ENNReal.ofReal_le_ofReal (abs_integral_le_integral_abs)
    _ = ∫⁻ Z', ENNReal.ofReal |∑ i, (f t (Z i) - f t (Z' i))| ∂μ :=
        ofReal_integral_eq_lintegral_ofReal hintS.abs
          (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    _ ≤ ∫⁻ Z', Hs f (fun _ => true) (Z, Z') ∂μ := by
        apply lintegral_mono
        intro Z'
        unfold Hs
        refine le_trans (le_of_eq ?_) (le_iSup _ t)
        simp [sgn]

/-- Core of symmetrization: the two-sample supremum is controlled by Rademacher averages. -/
theorem sym_core (ν : Measure W) [IsProbabilityMeasure ν] {I : Type*} (f : I → W → ℝ)
    (hH : ∀ σ : ι → Bool, Measurable (Hs f σ))
    (hA : ∀ σ : ι → Bool, Measurable (As f σ)) :
    ∫⁻ p, Hs f (fun _ => true) p ∂((Measure.pi fun _ : ι => ν).prod (Measure.pi fun _ : ι => ν))
      ≤ 2 * ∫⁻ Z, ((2 : ENNReal) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool, As f σ Z
          ∂(Measure.pi fun _ : ι => ν) := by
  classical
  set μ := Measure.pi fun _ : ι => ν with hμ
  -- Step 3/4: average over σ
  have hcard : (Finset.univ : Finset (ι → Bool)).card = 2 ^ Fintype.card ι := by
    simp [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
  have h2ne : ((2 : ENNReal) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2top : ((2 : ENNReal) ^ Fintype.card ι) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have step3 : ∫⁻ p, Hs f (fun _ => true) p ∂(μ.prod μ) =
      ∫⁻ p, ((2 : ENNReal) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool, Hs f σ p ∂(μ.prod μ) := by
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun σ _ => hH σ),
      lintegral_finsetSum _ (fun σ _ => hH σ)]
    have hσ : ∀ σ : ι → Bool, ∫⁻ p, Hs f σ p ∂(μ.prod μ) =
        ∫⁻ p, Hs f (fun _ => true) p ∂(μ.prod μ) := fun σ => (lintegral_Hs_eq ν f σ).symm
    rw [Finset.sum_congr rfl (fun σ _ => hσ σ)]
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    push_cast
    rw [← mul_assoc, ENNReal.inv_mul_cancel h2ne h2top, one_mul]
  have hbound : ∀ (σ : ι → Bool) (p : (ι → W) × (ι → W)), Hs f σ p ≤ As f σ p.1 + As f σ p.2 := by
    intro σ p
    unfold Hs As
    apply iSup_le
    intro t
    calc ENNReal.ofReal |∑ i, sgn (σ i) * (f t (p.1 i) - f t (p.2 i))|
        ≤ ENNReal.ofReal (|∑ i, sgn (σ i) * f t (p.1 i)| + |∑ i, sgn (σ i) * f t (p.2 i)|) := by
          apply ENNReal.ofReal_le_ofReal
          have : ∑ i, sgn (σ i) * (f t (p.1 i) - f t (p.2 i)) =
              ∑ i, sgn (σ i) * f t (p.1 i) - ∑ i, sgn (σ i) * f t (p.2 i) := by
            rw [← Finset.sum_sub_distrib]; congr 1; ext i; ring
          rw [this]; exact abs_sub _ _
      _ ≤ ENNReal.ofReal |∑ i, sgn (σ i) * f t (p.1 i)| +
            ENNReal.ofReal |∑ i, sgn (σ i) * f t (p.2 i)| := ENNReal.ofReal_add_le
      _ ≤ _ := add_le_add (le_iSup (fun t => ENNReal.ofReal |∑ i, sgn (σ i) * f t (p.1 i)|) t)
            (le_iSup (fun t => ENNReal.ofReal |∑ i, sgn (σ i) * f t (p.2 i)|) t)
  have hfst : ∀ g : (ι → W) → ENNReal, Measurable g →
      ∫⁻ p, g p.1 ∂(μ.prod μ) = ∫⁻ Z, g Z ∂μ := by
    intro g hg
    rw [lintegral_prod (fun p : (ι → W) × (ι → W) => g p.1) (hg.comp measurable_fst).aemeasurable]
    simp
  have hsnd : ∀ g : (ι → W) → ENNReal, Measurable g →
      ∫⁻ p, g p.2 ∂(μ.prod μ) = ∫⁻ Z, g Z ∂μ := by
    intro g hg
    rw [lintegral_prod (fun p : (ι → W) × (ι → W) => g p.2) (hg.comp measurable_snd).aemeasurable]
    simp [lintegral_const]
  have hAvg : Measurable fun Z => ((2 : ENNReal) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool, As f σ Z :=
    (Finset.measurable_sum _ fun σ _ => hA σ).const_mul _
  calc _ = _ := step3
    _ ≤ ∫⁻ p, (((2 : ENNReal) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool, As f σ p.1 +
          ((2 : ENNReal) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool, As f σ p.2) ∂(μ.prod μ) := by
        apply lintegral_mono
        intro p
        simp only []
        rw [← mul_add, ← Finset.sum_add_distrib]
        gcongr with σ
        exact hbound σ p
    _ = 2 * ∫⁻ Z, ((2 : ENNReal) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool, As f σ Z ∂μ := by
        rw [lintegral_add_left (f := fun p : (ι → W) × (ι → W) =>
          ((2 : ENNReal) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool, As f σ p.1) (hAvg.comp measurable_fst),
          hfst _ hAvg, hsnd _ hAvg, two_mul]


/-- Symmetrization: the expected supremum of a centred empirical sum is at most twice the
expected Rademacher supremum. -/
theorem symmetrization (ν : Measure W) [IsProbabilityMeasure ν] {I : Type*} (f : I → W → ℝ)
    (hf : ∀ t, Integrable (f t) ν)
    (hH : ∀ σ : ι → Bool, Measurable (Hs f σ))
    (hA : ∀ σ : ι → Bool, Measurable (As f σ)) :
    ∫⁻ Z, (⨆ t, ENNReal.ofReal |∑ i, (f t (Z i) - ∫ w, f t w ∂ν)|) ∂(Measure.pi fun _ : ι => ν)
      ≤ 2 * ∫⁻ Z, ((2 : ENNReal) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool, As f σ Z
          ∂(Measure.pi fun _ : ι => ν) := by
  refine le_trans ?_ (sym_core ν f hH hA)
  rw [lintegral_prod _ (hH _).aemeasurable]
  exact lintegral_mono (sym_step1 ν f hf)

/-- Symmetrization, tail form (no measurability of the centred supremum is needed). -/
theorem symmetrization_tail (ν : Measure W) [IsProbabilityMeasure ν] {I : Type*}
    (f : I → W → ℝ) (hf : ∀ t, Integrable (f t) ν)
    (hH : ∀ σ : ι → Bool, Measurable (Hs f σ))
    (hA : ∀ σ : ι → Bool, Measurable (As f σ)) (c : ENNReal) (hc0 : c ≠ 0) (hct : c ≠ ⊤) :
    (Measure.pi fun _ : ι => ν)
        {Z | c ≤ ⨆ t, ENNReal.ofReal |∑ i, (f t (Z i) - ∫ w, f t w ∂ν)|}
      ≤ (2 * ∫⁻ Z, ((2 : ENNReal) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool, As f σ Z
          ∂(Measure.pi fun _ : ι => ν)) / c := by
  set μ := Measure.pi fun _ : ι => ν with hμ
  have hS'm : Measurable fun Z => ∫⁻ Z', Hs f (fun _ => true) (Z, Z') ∂μ :=
    (hH _).lintegral_prod_right'
  calc μ {Z | c ≤ ⨆ t, ENNReal.ofReal |∑ i, (f t (Z i) - ∫ w, f t w ∂ν)|}
      ≤ μ {Z | c ≤ ∫⁻ Z', Hs f (fun _ => true) (Z, Z') ∂μ} :=
        measure_mono fun Z hZ => le_trans hZ (sym_step1 ν f hf Z)
    _ ≤ (∫⁻ Z, ∫⁻ Z', Hs f (fun _ => true) (Z, Z') ∂μ ∂μ) / c :=
        meas_ge_le_lintegral_div hS'm.aemeasurable hc0 hct
    _ ≤ _ := by
        gcongr
        rw [← lintegral_prod _ (hH _).aemeasurable]
        exact sym_core ν f hH hA

end OPLChain
end


-- ===== from Uniform.lean =====
section
open Finset MeasureTheory
open OfflinePolicyLearning.Regret

namespace OPLChain

variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W] {d : ℕ}

/-- Pairs of policies of the class. -/
def PairIdx (Pol : Set (X → Fin d)) := {t : (X → Fin d) × (X → Fin d) // t.1 ∈ Pol ∧ t.2 ∈ Pol}

/-- The function indexed by a pair of policies. -/
def pf (φ : W → Fin d × Fin d → ℝ) (χ : W → X) {Pol : Set (X → Fin d)} (t : PairIdx Pol)
    (w : W) : ℝ :=
  φ w (t.1.1 (χ w), t.1.2 (χ w))

lemma iSup_pairs_eq (Pol : Set (X → Fin d)) (χ : W → X) {ι' : Type*} [Fintype ι']
    [DecidableEq ι'] (z : ι' → W) (G : (ι' → Fin d × Fin d) → ENNReal) :
    ⨆ t : PairIdx Pol, G (fun i => (t.1.1 (χ (z i)), t.1.2 (χ (z i)))) =
      ⨆ s ∈ realized Pol χ z, G s := by
  apply le_antisymm
  · apply iSup_le
    intro t
    exact le_iSup₂_of_le (fun i => (t.1.1 (χ (z i)), t.1.2 (χ (z i))))
      ((mem_realized _ _ _ _).mpr ⟨t.1.1, t.2.1, t.1.2, t.2.2, fun _ => rfl⟩) le_rfl
  · apply iSup₂_le
    intro s hs
    obtain ⟨πa, ha, πb, hb, hsab⟩ := (mem_realized _ _ _ _).mp hs
    refine le_iSup_of_le (⟨(πa, πb), ha, hb⟩ : PairIdx Pol) (le_of_eq ?_)
    congr 1; ext i <;> simp [hsab i]

lemma measurableSet_pattern (Pol : Set (X → Fin d))
    (hperm : ∀ (m : ℕ) (s : Fin m → Fin d),
      MeasurableSet {x : Fin m → X | ∃ π ∈ Pol, ∀ i, π (x i) = s i})
    (χ : W → X) (hχ : Measurable χ) {ι' : Type*} [Fintype ι'] {Ω : Type*} [MeasurableSpace Ω]
    (z : Ω → ι' → W) (hz : Measurable z) (a : ι' → Fin d) :
    MeasurableSet {ω | ∃ π ∈ Pol, ∀ i, π (χ (z ω i)) = a i} := by
  let e := Fintype.equivFin ι'
  have hS := hperm (Fintype.card ι') (fun j => a (e.symm j))
  have hmap : Measurable fun ω => fun j : Fin (Fintype.card ι') => χ (z ω (e.symm j)) :=
    measurable_pi_lambda _ fun j => hχ.comp ((measurable_pi_apply _).comp hz)
  have : {ω | ∃ π ∈ Pol, ∀ i, π (χ (z ω i)) = a i} =
      (fun ω => fun j : Fin (Fintype.card ι') => χ (z ω (e.symm j))) ⁻¹'
        {x : Fin (Fintype.card ι') → X | ∃ π ∈ Pol, ∀ j, π (x j) = a (e.symm j)} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_preimage]
    constructor
    · rintro ⟨π, hπ, h⟩; exact ⟨π, hπ, fun j => h _⟩
    · rintro ⟨π, hπ, h⟩
      refine ⟨π, hπ, fun i => ?_⟩
      have := h (e i)
      simpa using this
  rw [this]
  exact hmap hS

lemma measurable_sup_realized (Pol : Set (X → Fin d))
    (hperm : ∀ (m : ℕ) (s : Fin m → Fin d),
      MeasurableSet {x : Fin m → X | ∃ π ∈ Pol, ∀ i, π (x i) = s i})
    (χ : W → X) (hχ : Measurable χ) {ι' : Type*} [Fintype ι'] [DecidableEq ι'] {Ω : Type*}
    [MeasurableSpace Ω] (z : Ω → ι' → W) (hz : Measurable z)
    (F : (ι' → Fin d × Fin d) → Ω → ENNReal) (hF : ∀ s, Measurable (F s)) :
    Measurable fun ω => ⨆ s ∈ realized Pol χ (z ω), F s ω := by
  classical
  have hset : ∀ s : ι' → Fin d × Fin d, MeasurableSet {ω | s ∈ realized Pol χ (z ω)} := by
    intro s
    have : {ω | s ∈ realized Pol χ (z ω)} =
        {ω | ∃ π ∈ Pol, ∀ i, π (χ (z ω i)) = (s i).1} ∩
          {ω | ∃ π ∈ Pol, ∀ i, π (χ (z ω i)) = (s i).2} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, mem_realized]
      constructor
      · rintro ⟨πa, ha, πb, hb, h⟩
        exact ⟨⟨πa, ha, fun i => by rw [h i]⟩, ⟨πb, hb, fun i => by rw [h i]⟩⟩
      · rintro ⟨⟨πa, ha, h1⟩, ⟨πb, hb, h2⟩⟩
        exact ⟨πa, ha, πb, hb, fun i => Prod.ext (h1 i).symm (h2 i).symm⟩
    rw [this]
    exact (measurableSet_pattern Pol hperm χ hχ z hz _).inter
      (measurableSet_pattern Pol hperm χ hχ z hz _)
  have : (fun ω => ⨆ s ∈ realized Pol χ (z ω), F s ω) =
      fun ω => ⨆ s, if s ∈ realized Pol χ (z ω) then F s ω else 0 := by
    ext ω
    congr 1; ext s
    rw [iSup_eq_if]; rfl
  rw [this]
  exact Measurable.iSup fun s => Measurable.ite (hset s) (hF s) measurable_const

lemma iSup_ofReal_eq_sup' {κ : Type*} (T : Finset κ) (hT : T.Nonempty) (g : κ → ℝ) :
    ⨆ s ∈ T, ENNReal.ofReal (g s) = ENNReal.ofReal (T.sup' hT g) := by
  apply le_antisymm
  · exact iSup₂_le fun s hs => ENNReal.ofReal_le_ofReal (Finset.le_sup' g hs)
  · obtain ⟨s, hs, heq⟩ := Finset.exists_mem_eq_sup' hT g
    rw [heq]
    exact le_iSup₂_of_le s hs le_rfl

lemma pf_measurable (φ : W → Fin d × Fin d → ℝ) (hφm : ∀ l, Measurable fun w => φ w l)
    (χ : W → X) (hχ : Measurable χ) (Pol : Set (X → Fin d)) (hPmeas : ∀ π ∈ Pol, Measurable π)
    (t : PairIdx Pol) : Measurable (pf φ χ t) := by
  have h1 : Measurable fun p : W × (Fin d × Fin d) => φ p.1 p.2 :=
    measurable_from_prod_countable_left fun l => hφm l
  have h2 : Measurable fun w : W => (w, (t.1.1 (χ w), t.1.2 (χ w))) :=
    measurable_id.prodMk (((hPmeas _ t.2.1).comp hχ).prodMk ((hPmeas _ t.2.2).comp hχ))
  exact h1.comp h2

lemma ofReal_ravg {ι : Type*} [Fintype ι] [DecidableEq ι] (a : (ι → Bool) → ℝ)
    (ha : ∀ σ, 0 ≤ a σ) :
    ((2 : ENNReal) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool, ENNReal.ofReal (a σ) =
      ENNReal.ofReal (ravg a) := by
  unfold ravg
  rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_sum_of_nonneg (fun σ _ => ha σ)]
  congr 1
  rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
  simp

lemma avg_sup_le (Pol : Set (X → Fin d)) (hPol : Pol.Nonempty) (χ : W → X) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (Z : ι → W) (φ : W → Fin d × Fin d → ℝ)
    (hφ0 : ∀ w l, φ w (l, l) = 0) (β : W → ℝ) (hβ : ∀ w l, |φ w l| ≤ β w)
    (hfin : ∀ k : ℕ, hammingCoverNum ((1 / 4 : ℝ) ^ (k + 1)) Pol ≠ ⊤)
    (hsum : Summable (Jterm Pol)) :
    ((2 : ENNReal) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool,
        (⨆ s ∈ realized Pol χ Z, ENNReal.ofReal |∑ i, sgn (σ i) * φ (Z i) (s i)|) ≤
      ENNReal.ofReal (8 * ∑' k, Jterm Pol k) * ENNReal.ofReal (Real.sqrt (∑ i, β (Z i) ^ 2)) := by
  have hne := realized_nonempty Pol hPol χ Z
  set T := realized Pol χ Z with hT
  have h1 : ∀ σ : ι → Bool, (⨆ s ∈ T, ENNReal.ofReal |∑ i, sgn (σ i) * φ (Z i) (s i)|) =
      ENNReal.ofReal (T.sup' hne (fun s => |∑ i, sgn (σ i) * φ (Z i) (s i)|)) :=
    fun σ => iSup_ofReal_eq_sup' T hne _
  rw [Finset.sum_congr rfl (fun σ _ => h1 σ)]
  obtain ⟨s1, hs1⟩ := id hne
  have ha : ∀ σ : ι → Bool, 0 ≤ T.sup' hne (fun s => |∑ i, sgn (σ i) * φ (Z i) (s i)|) :=
    fun σ => Finset.le_sup'_of_le _ hs1 (abs_nonneg _)
  rw [ofReal_ravg _ ha]
  have hJ : 0 ≤ ∑' k, Jterm Pol k := tsum_nonneg (Jterm_nonneg Pol)
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have := pair_chaining Pol hPol χ Z φ hφ0 β hβ hfin hsum
  calc _ ≤ _ := this
    _ = _ := by ring

/-- Uniform expectation bound for an iid sample, indexed by pairs of policies. -/
theorem uniform_bound (ν : Measure W) [IsProbabilityMeasure ν] (χ : W → X) (hχ : Measurable χ)
    (Pol : Set (X → Fin d)) (hPol : Pol.Nonempty) (hPmeas : ∀ π ∈ Pol, Measurable π)
    (hperm : ∀ (m : ℕ) (s : Fin m → Fin d),
      MeasurableSet {x : Fin m → X | ∃ π ∈ Pol, ∀ i, π (x i) = s i})
    (hκ : entropyIntegral Pol ≠ ⊤)
    (φ : W → Fin d × Fin d → ℝ) (hφm : ∀ l, Measurable fun w => φ w l)
    (hφ0 : ∀ w l, φ w (l, l) = 0) (β : W → ℝ) (hβ : ∀ w l, |φ w l| ≤ β w)
    (hβint : Integrable β ν) {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∫⁻ Z, (⨆ t : PairIdx Pol, ENNReal.ofReal |∑ i, (pf φ χ t (Z i) - ∫ w, pf φ χ t w ∂ν)|)
        ∂(Measure.pi fun _ : ι => ν)
      ≤ ENNReal.ofReal (16 * ∑' k, Jterm Pol k) *
          ∫⁻ Z, ENNReal.ofReal (Real.sqrt (∑ i, β (Z i) ^ 2)) ∂(Measure.pi fun _ : ι => ν) := by
  set f := fun t : PairIdx Pol => pf φ χ t with hfdef
  have hfm : ∀ t, Measurable (f t) := fun t => pf_measurable φ hφm χ hχ Pol hPmeas t
  have hfint : ∀ t, Integrable (f t) ν := by
    intro t
    refine hβint.mono' (hfm t).aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs]; exact hβ w _
  -- measurability of the symmetrized suprema
  have hH : ∀ σ : ι → Bool, Measurable (Hs f σ) := by
    intro σ
    let z : (ι → W) × (ι → W) → ι ⊕ ι → W := fun p => Sum.elim p.1 p.2
    have hz : Measurable z := by
      apply measurable_pi_lambda
      intro i
      cases i with
      | inl i => exact (measurable_pi_apply i).comp measurable_fst
      | inr i => exact (measurable_pi_apply i).comp measurable_snd
    let F : (ι ⊕ ι → Fin d × Fin d) → (ι → W) × (ι → W) → ENNReal := fun s p =>
      ENNReal.ofReal |∑ i, sgn (σ i) * (φ (p.1 i) (s (Sum.inl i)) - φ (p.2 i) (s (Sum.inr i)))|
    have hF : ∀ s, Measurable (F s) := by
      intro s
      apply ENNReal.measurable_ofReal.comp
      apply Measurable.abs
      apply Finset.measurable_sum
      intro i _
      exact measurable_const.mul (((hφm _).comp ((measurable_pi_apply i).comp measurable_fst)).sub
        ((hφm _).comp ((measurable_pi_apply i).comp measurable_snd)))
    have heq : Hs f σ = fun p => ⨆ s ∈ realized Pol χ (z p), F s p := by
      ext p
      rw [← iSup_pairs_eq Pol χ (z p) (fun s => F s p)]
      rfl
    rw [heq]
    exact measurable_sup_realized Pol hperm χ hχ z hz F hF
  have hAeq : ∀ (σ : ι → Bool) (Z : ι → W), As f σ Z =
      ⨆ s ∈ realized Pol χ Z, ENNReal.ofReal |∑ i, sgn (σ i) * φ (Z i) (s i)| := by
    intro σ Z
    rw [← iSup_pairs_eq Pol χ Z (fun s => ENNReal.ofReal |∑ i, sgn (σ i) * φ (Z i) (s i)|)]
    rfl
  have hA : ∀ σ : ι → Bool, Measurable (As f σ) := by
    intro σ
    have : As f σ = fun Z => ⨆ s ∈ realized Pol χ (id Z),
        (fun s Z => ENNReal.ofReal |∑ i, sgn (σ i) * φ (Z i) (s i)|) s Z := by
      ext Z; exact hAeq σ Z
    rw [this]
    apply measurable_sup_realized Pol hperm χ hχ id measurable_id
    intro s
    apply ENNReal.measurable_ofReal.comp
    apply Measurable.abs
    apply Finset.measurable_sum
    intro i _
    exact measurable_const.mul ((hφm _).comp (measurable_pi_apply i))
  have hsym := symmetrization ν f hfint hH hA
  -- pointwise chaining bound
  have hfin := hfin_of_entropy Pol hκ
  have hsum := summable_Jterm Pol hκ
  have hpt : ∀ Z : ι → W, ((2 : ENNReal) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool, As f σ Z ≤
      ENNReal.ofReal (8 * ∑' k, Jterm Pol k) * ENNReal.ofReal (Real.sqrt (∑ i, β (Z i) ^ 2)) := by
    intro Z
    rw [Finset.sum_congr rfl (fun σ _ => hAeq σ Z)]
    exact avg_sup_le Pol hPol χ Z φ hφ0 β hβ hfin hsum
  calc _ ≤ _ := hsym
    _ ≤ 2 * ∫⁻ Z, ENNReal.ofReal (8 * ∑' k, Jterm Pol k) *
          ENNReal.ofReal (Real.sqrt (∑ i, β (Z i) ^ 2)) ∂(Measure.pi fun _ : ι => ν) := by
        gcongr 2 * ?_
        exact lintegral_mono fun Z => hpt Z
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc]
        congr 1
        rw [show (2 : ENNReal) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        ring_nf

/-- Uniform tail bound for an iid sample, indexed by pairs of policies. -/
theorem uniform_tail (ν : Measure W) [IsProbabilityMeasure ν] (χ : W → X) (hχ : Measurable χ)
    (Pol : Set (X → Fin d)) (hPol : Pol.Nonempty) (hPmeas : ∀ π ∈ Pol, Measurable π)
    (hperm : ∀ (m : ℕ) (s : Fin m → Fin d),
      MeasurableSet {x : Fin m → X | ∃ π ∈ Pol, ∀ i, π (x i) = s i})
    (hκ : entropyIntegral Pol ≠ ⊤)
    (φ : W → Fin d × Fin d → ℝ) (hφm : ∀ l, Measurable fun w => φ w l)
    (hφ0 : ∀ w l, φ w (l, l) = 0) (β : W → ℝ) (hβ : ∀ w l, |φ w l| ≤ β w)
    (hβint : Integrable β ν) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ENNReal) (hc0 : c ≠ 0) (hct : c ≠ ⊤) :
    (Measure.pi fun _ : ι => ν)
        {Z | c ≤ ⨆ t : PairIdx Pol, ENNReal.ofReal |∑ i, (pf φ χ t (Z i) - ∫ w, pf φ χ t w ∂ν)|}
      ≤ ENNReal.ofReal (16 * ∑' k, Jterm Pol k) *
          (∫⁻ Z, ENNReal.ofReal (Real.sqrt (∑ i, β (Z i) ^ 2)) ∂(Measure.pi fun _ : ι => ν)) / c := by
  set f := fun t : PairIdx Pol => pf φ χ t with hfdef
  have hfm : ∀ t, Measurable (f t) := fun t => pf_measurable φ hφm χ hχ Pol hPmeas t
  have hfint : ∀ t, Integrable (f t) ν := by
    intro t
    refine hβint.mono' (hfm t).aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs]; exact hβ w _
  -- measurability of the symmetrized suprema
  have hH : ∀ σ : ι → Bool, Measurable (Hs f σ) := by
    intro σ
    let z : (ι → W) × (ι → W) → ι ⊕ ι → W := fun p => Sum.elim p.1 p.2
    have hz : Measurable z := by
      apply measurable_pi_lambda
      intro i
      cases i with
      | inl i => exact (measurable_pi_apply i).comp measurable_fst
      | inr i => exact (measurable_pi_apply i).comp measurable_snd
    let F : (ι ⊕ ι → Fin d × Fin d) → (ι → W) × (ι → W) → ENNReal := fun s p =>
      ENNReal.ofReal |∑ i, sgn (σ i) * (φ (p.1 i) (s (Sum.inl i)) - φ (p.2 i) (s (Sum.inr i)))|
    have hF : ∀ s, Measurable (F s) := by
      intro s
      apply ENNReal.measurable_ofReal.comp
      apply Measurable.abs
      apply Finset.measurable_sum
      intro i _
      exact measurable_const.mul (((hφm _).comp ((measurable_pi_apply i).comp measurable_fst)).sub
        ((hφm _).comp ((measurable_pi_apply i).comp measurable_snd)))
    have heq : Hs f σ = fun p => ⨆ s ∈ realized Pol χ (z p), F s p := by
      ext p
      rw [← iSup_pairs_eq Pol χ (z p) (fun s => F s p)]
      rfl
    rw [heq]
    exact measurable_sup_realized Pol hperm χ hχ z hz F hF
  have hAeq : ∀ (σ : ι → Bool) (Z : ι → W), As f σ Z =
      ⨆ s ∈ realized Pol χ Z, ENNReal.ofReal |∑ i, sgn (σ i) * φ (Z i) (s i)| := by
    intro σ Z
    rw [← iSup_pairs_eq Pol χ Z (fun s => ENNReal.ofReal |∑ i, sgn (σ i) * φ (Z i) (s i)|)]
    rfl
  have hA : ∀ σ : ι → Bool, Measurable (As f σ) := by
    intro σ
    have : As f σ = fun Z => ⨆ s ∈ realized Pol χ (id Z),
        (fun s Z => ENNReal.ofReal |∑ i, sgn (σ i) * φ (Z i) (s i)|) s Z := by
      ext Z; exact hAeq σ Z
    rw [this]
    apply measurable_sup_realized Pol hperm χ hχ id measurable_id
    intro s
    apply ENNReal.measurable_ofReal.comp
    apply Measurable.abs
    apply Finset.measurable_sum
    intro i _
    exact measurable_const.mul ((hφm _).comp (measurable_pi_apply i))
  have hsym := symmetrization_tail ν f hfint hH hA c hc0 hct
  -- pointwise chaining bound
  have hfin := hfin_of_entropy Pol hκ
  have hsum := summable_Jterm Pol hκ
  have hpt : ∀ Z : ι → W, ((2 : ENNReal) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool, As f σ Z ≤
      ENNReal.ofReal (8 * ∑' k, Jterm Pol k) * ENNReal.ofReal (Real.sqrt (∑ i, β (Z i) ^ 2)) := by
    intro Z
    rw [Finset.sum_congr rfl (fun σ _ => hAeq σ Z)]
    exact avg_sup_le Pol hPol χ Z φ hφ0 β hβ hfin hsum
  refine hsym.trans ?_
  gcongr ?_ / c
  calc _ ≤ 2 * ∫⁻ Z, ENNReal.ofReal (8 * ∑' k, Jterm Pol k) *
          ENNReal.ofReal (Real.sqrt (∑ i, β (Z i) ^ 2)) ∂(Measure.pi fun _ : ι => ν) := by
        gcongr 2 * ?_
        exact lintegral_mono fun Z => hpt Z
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc]
        congr 1
        rw [show (2 : ENNReal) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        ring_nf

/-- Jensen for the square root. -/
theorem lintegral_sqrt_sum_le (ν : Measure W) [IsProbabilityMeasure ν] (β : W → ℝ)
    (hβm : Measurable β) {ι : Type*} [Fintype ι] :
    ∫⁻ Z, ENNReal.ofReal (Real.sqrt (∑ i, β (Z i) ^ 2)) ∂(Measure.pi fun _ : ι => ν) ≤
      ((Fintype.card ι : ENNReal) * ∫⁻ w, ENNReal.ofReal (β w ^ 2) ∂ν) ^ (1 / 2 : ℝ) := by
  set μ := Measure.pi fun _ : ι => ν
  set G : (ι → W) → ENNReal := fun Z => ENNReal.ofReal (∑ i, β (Z i) ^ 2) with hG
  have hGm : Measurable G := ENNReal.measurable_ofReal.comp
    (Finset.measurable_sum _ fun i _ => ((hβm.comp (measurable_pi_apply i)).pow_const 2))
  have hrw : ∀ Z, ENNReal.ofReal (Real.sqrt (∑ i, β (Z i) ^ 2)) = G Z ^ (1 / 2 : ℝ) := by
    intro Z
    rw [hG, ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)
      (by norm_num), Real.sqrt_eq_rpow]
  simp_rw [hrw]
  have hHol := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun Z => G Z ^ (1 / 2 : ℝ)) (g := fun _ => 1)
    (hGm.pow_const _).aemeasurable aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at hHol
  have hsq : ∀ Z, (G Z ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = G Z := by
    intro Z; rw [← ENNReal.rpow_mul]; norm_num
  simp_rw [hsq] at hHol
  refine hHol.trans (le_of_eq ?_)
  congr 1
  rw [hG]
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg (β _))]
  rw [lintegral_finsetSum Finset.univ (f := fun i (Z : ι → W) => ENNReal.ofReal (β (Z i) ^ 2))
    (fun i _ => ENNReal.measurable_ofReal.comp ((hβm.comp (measurable_pi_apply i)).pow_const 2))]
  have : ∀ i, ∫⁻ Z, ENNReal.ofReal (β (Z i) ^ 2) ∂μ = ∫⁻ w, ENNReal.ofReal (β w ^ 2) ∂ν := by
    intro i
    exact (measurePreserving_eval (fun _ : ι => ν) i).lintegral_comp
      (f := fun w => ENNReal.ofReal (β w ^ 2)) (ENNReal.measurable_ofReal.comp (hβm.pow_const 2))
  simp_rw [this]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end OPLChain
end


-- ===== from Tail.lean =====
section
open MeasureTheory
open OfflinePolicyLearning.Regret

namespace OPLChain

theorem uniform_pair_tail_bound {X W : Type*} [MeasurableSpace X] [MeasurableSpace W] {d : ℕ}
    (Pol : Set (X → Fin d)) (hPol : Pol.Nonempty) (hPmeas : ∀ π ∈ Pol, Measurable π)
    (hperm : ∀ (m : ℕ) (s : Fin m → Fin d),
      MeasurableSet {x : Fin m → X | ∃ π ∈ Pol, ∀ i, π (x i) = s i})
    (hκ : entropyIntegral Pol ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ν : Measure W) [IsProbabilityMeasure ν] (χ : W → X), Measurable χ →
      ∀ (φ : W → Fin d × Fin d → ℝ), (∀ l, Measurable fun w => φ w l) →
      (∀ w l, φ w (l, l) = 0) →
      ∀ (β : W → ℝ), Measurable β → Integrable β ν → (∀ w l, |φ w l| ≤ β w) →
      ∀ (ι : Type*) [Fintype ι] [DecidableEq ι] (c : ENNReal), c ≠ 0 → c ≠ ⊤ →
        (Measure.pi fun _ : ι => ν)
          {Z | c ≤ ⨆ πa ∈ Pol, ⨆ πb ∈ Pol, ENNReal.ofReal
            |∑ i, (φ (Z i) (πa (χ (Z i)), πb (χ (Z i))) -
              ∫ w, φ w (πa (χ w), πb (χ w)) ∂ν)|}
          ≤ ENNReal.ofReal C *
              ((Fintype.card ι : ENNReal) * ∫⁻ w, ENNReal.ofReal (β w ^ 2) ∂ν) ^ (1 / 2 : ℝ) / c := by
  have hJ0 : 0 ≤ ∑' k, Jterm Pol k := tsum_nonneg (Jterm_nonneg Pol)
  refine ⟨16 * ∑' k, Jterm Pol k, by positivity, ?_⟩
  intro ν _ χ hχ φ hφm hφ0 β hβm hβint hβ ι _ _ c hc0 hct
  have hsup : ∀ Z : ι → W, (⨆ πa ∈ Pol, ⨆ πb ∈ Pol, ENNReal.ofReal
      |∑ i, (φ (Z i) (πa (χ (Z i)), πb (χ (Z i))) - ∫ w, φ w (πa (χ w), πb (χ w)) ∂ν)|) =
      ⨆ t : PairIdx Pol, ENNReal.ofReal |∑ i, (pf φ χ t (Z i) - ∫ w, pf φ χ t w ∂ν)| := by
    intro Z
    apply le_antisymm
    · refine iSup₂_le fun πa ha => iSup₂_le fun πb hb => ?_
      exact le_iSup_of_le (⟨(πa, πb), ha, hb⟩ : PairIdx Pol) le_rfl
    · refine iSup_le fun t => ?_
      exact le_iSup₂_of_le t.1.1 t.2.1 (le_iSup₂_of_le t.1.2 t.2.2 le_rfl)
  simp_rw [hsup]
  refine (uniform_tail ν χ hχ Pol hPol hPmeas hperm hκ φ hφm hφ0 β hβ hβint c hc0 hct).trans ?_
  gcongr
  exact lintegral_sqrt_sum_le ν β hβm

end OPLChain
end


open MeasureTheory
open OfflinePolicyLearning.Regret

theorem solution {X W : Type*} [MeasurableSpace X] [MeasurableSpace W] {d : ℕ}
    (Pol : Set (X → Fin d)) (hPol : Pol.Nonempty) (hPmeas : ∀ π ∈ Pol, Measurable π)
    (hperm : ∀ (m : ℕ) (s : Fin m → Fin d),
      MeasurableSet {x : Fin m → X | ∃ π ∈ Pol, ∀ i, π (x i) = s i})
    (hκ : entropyIntegral Pol ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ν : Measure W) [IsProbabilityMeasure ν] (χ : W → X), Measurable χ →
      ∀ (φ : W → Fin d × Fin d → ℝ), (∀ l, Measurable fun w => φ w l) →
      (∀ w l, φ w (l, l) = 0) →
      ∀ (β : W → ℝ), Measurable β → Integrable β ν → (∀ w l, |φ w l| ≤ β w) →
      ∀ (ι : Type*) [Fintype ι] [DecidableEq ι] (c : ENNReal), c ≠ 0 → c ≠ ⊤ →
        (Measure.pi fun _ : ι => ν)
          {Z | c ≤ ⨆ πa ∈ Pol, ⨆ πb ∈ Pol, ENNReal.ofReal
            |∑ i, (φ (Z i) (πa (χ (Z i)), πb (χ (Z i))) -
              ∫ w, φ w (πa (χ w), πb (χ w)) ∂ν)|}
          ≤ ENNReal.ofReal C *
              ((Fintype.card ι : ENNReal) * ∫⁻ w, ENNReal.ofReal (β w ^ 2) ∂ν) ^ (1 / 2 : ℝ) / c :=
  OPLChain.uniform_pair_tail_bound Pol hPol hPmeas hperm hκ
