-- Prove2me | solution 1 for LefebvreVariations.alltop_recovery_three_sparse_twenty_nine
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-01T21:15:10.938436+00:00
-- url     : https://prove2.me/submissions/3b9e2df7-359d-4e27-a918-0a237eed4db6

import Mathlib
import Definitions.hex_ee.hex_c9.Def_CompressedSensingRadar_Basic

/-! Proof outline.
* Abstract part: atoms with `⟨φᵢ, φᵢ⟩ = 1` and `|⟨φᵢ, φⱼ⟩| ≤ μ` (`i ≠ j`), `2Kμ < 1 + μ`.
  For `Φ h = 0`, `(1 + μ)|hᵢ| ≤ μ‖h‖₁`; summing over a set `U` gives
  `(1 + μ) ∑_U |hᵢ| ≤ |U| μ ‖h‖₁`. With `|U| ≤ K` this is the null-space property
  `2 ∑_U |hᵢ| < ‖h‖₁` (unique BP recovery) and kills kernel vectors supported on `U`.
  OMP: if the residual is `Φ h` with `h ≠ 0` supported on the support `S` of `s`, the largest
  `|hᵢ| = M` gives `|⟨φᵢ, Φh⟩| ≥ (1 - (K-1)μ)M > KμM ≥ |⟨φⱼ, Φh⟩|` for `j ∉ S`; least squares makes
  the residual orthogonal to the chosen atoms, so each step picks a new index of `S`.
* Concrete part: `φᵢ(p) = N^{-1/2} ψ(p a + (p - b)³)`, `a = i mod N`, `b = i / N`; the Gram entry
  is `ψ(b³ - b'³)/N · ∑ₓ ψ(3(b-b')x² + …)`, a Gauss sum of modulus `√N` if `b ≠ b'`, and `0`
  (or `1` on the diagonal) if `b = b'`. So `μ = 1/√N`. -/

open CompressedSensingRadar ComplexConjugate Finset

namespace AlltopRecK

section Abstract

variable {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι] {Φ : Matrix m ι ℂ} {μ : ℝ}

def G (Φ : Matrix m ι ℂ) (i j : ι) : ℂ := ip (atom Φ i) (atom Φ j)

omit [DecidableEq ι] in
lemma ip_mulVec (i : ι) (h : ι → ℂ) : ip (atom Φ i) (Φ.mulVec h) = ∑ j, G Φ i j * h j := by
  simp only [ip, atom, G, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => ?_
  ring

lemma row_bound (h1 : ∀ i, G Φ i i = 1) (hμ : ∀ i j, i ≠ j → ‖G Φ i j‖ ≤ μ)
    (h : ι → ℂ) (hh : Φ.mulVec h = 0) (i : ι) : (1 + μ) * ‖h i‖ ≤ μ * norm1 h := by
  have e := ip_mulVec (Φ := Φ) i h
  rw [hh] at e
  have e0 : ip (atom Φ i) (0 : m → ℂ) = 0 := by simp [ip]
  rw [e0, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), h1, one_mul] at e
  have hb : ‖h i‖ ≤ ∑ j ∈ univ.erase i, μ * ‖h j‖ := by
    have : h i = -∑ j ∈ univ.erase i, G Φ i j * h j := by linear_combination -e
    rw [this, norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hμ i j (Finset.ne_of_mem_erase hj).symm) (norm_nonneg _)
  have hs : norm1 h = ‖h i‖ + ∑ j ∈ univ.erase i, ‖h j‖ :=
    (Finset.add_sum_erase _ _ (mem_univ i)).symm
  rw [← Finset.mul_sum] at hb
  rw [hs, mul_add]
  linarith

lemma ker_sum (h1 : ∀ i, G Φ i i = 1) (hμ : ∀ i j, i ≠ j → ‖G Φ i j‖ ≤ μ)
    (h : ι → ℂ) (hh : Φ.mulVec h = 0) (U : Finset ι) :
    (1 + μ) * ∑ i ∈ U, ‖h i‖ ≤ U.card * μ * norm1 h := by
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => row_bound h1 hμ h hh i).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

omit [DecidableEq ι] in
lemma supp_sum (h : ι → ℂ) (U : Finset ι) (hU : ∀ j ∉ U, h j = 0) :
    norm1 h = ∑ i ∈ U, ‖h i‖ :=
  (Finset.sum_subset (subset_univ U) (fun j _ hj => by simp [hU j hj])).symm

omit [DecidableEq ι] in
lemma norm1_pos (h : ι → ℂ) (hne : h ≠ 0) : 0 < norm1 h := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  exact lt_of_lt_of_le (norm_pos_iff.mpr hj)
    (Finset.single_le_sum (fun k _ => norm_nonneg (h k)) (mem_univ j))

lemma ker_zero (h1 : ∀ i, G Φ i i = 1) (hμ : ∀ i j, i ≠ j → ‖G Φ i j‖ ≤ μ)
    (h : ι → ℂ) (hh : Φ.mulVec h = 0) (U : Finset ι) (hU : ∀ j ∉ U, h j = 0)
    (hc : U.card * μ < 1 + μ) : h = 0 := by
  by_contra hne
  have k := ker_sum h1 hμ h hh U
  have hp := norm1_pos h hne
  rw [← supp_sum h U hU] at k
  nlinarith

lemma ker_half (h1 : ∀ i, G Φ i i = 1) (hμ : ∀ i j, i ≠ j → ‖G Φ i j‖ ≤ μ) (hμ0 : 0 ≤ μ)
    {K : ℕ} (hK : 2 * K * μ < 1 + μ) (S : Finset ι) (hS : S.card ≤ K)
    (h : ι → ℂ) (hh : Φ.mulVec h = 0) (hne : h ≠ 0) :
    2 * ∑ i ∈ S, ‖h i‖ < norm1 h := by
  have k := ker_sum h1 hμ h hh S
  have hp := norm1_pos h hne
  have hc : (S.card : ℝ) ≤ K := by exact_mod_cast hS
  have h2 : (S.card : ℝ) * μ * norm1 h ≤ K * μ * norm1 h :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hμ0) hp.le
  have h3 : 2 * K * μ * norm1 h < (1 + μ) * norm1 h := mul_lt_mul_of_pos_right hK hp
  have h4 : (1 + μ) * (2 * ∑ i ∈ S, ‖h i‖) < (1 + μ) * norm1 h := by nlinarith
  exact lt_of_mul_lt_mul_left h4 (by linarith)

theorem bp (h1 : ∀ i, G Φ i i = 1) (hμ : ∀ i j, i ≠ j → ‖G Φ i j‖ ≤ μ) (hμ0 : 0 ≤ μ)
    {K : ℕ} (hK : 2 * K * μ < 1 + μ) (s : ι → ℂ) (S : Finset ι) (hS : S.card ≤ K)
    (hsupp : ∀ j ∉ S, s j = 0) : BPRecovers Φ (Φ.mulVec s) s := by
  have key : ∀ s', Φ.mulVec s' = Φ.mulVec s →
      Φ.mulVec (s' - s) = 0 ∧
        norm1 s + (norm1 (s' - s) - 2 * ∑ i ∈ S, ‖(s' - s) i‖) ≤ norm1 s' := by
    intro s' hs'
    refine ⟨by rw [Matrix.mulVec_sub, hs', sub_self], ?_⟩
    have e1 : norm1 s' = ∑ i ∈ S, ‖s' i‖ + ∑ i ∈ Sᶜ, ‖s' i‖ :=
      (Finset.sum_add_sum_compl S _).symm
    have e2 : norm1 (s' - s) = ∑ i ∈ S, ‖(s' - s) i‖ + ∑ i ∈ Sᶜ, ‖(s' - s) i‖ :=
      (Finset.sum_add_sum_compl S _).symm
    have e3 : ∑ i ∈ Sᶜ, ‖(s' - s) i‖ = ∑ i ∈ Sᶜ, ‖s' i‖ :=
      Finset.sum_congr rfl fun j hj => by simp [hsupp j (Finset.mem_compl.mp hj)]
    have tri : ∑ i ∈ S, ‖s i‖ ≤ ∑ i ∈ S, ‖s' i‖ + ∑ i ∈ S, ‖(s' - s) i‖ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have := norm_sub_le (s' i) ((s' - s) i)
      simpa using this
    rw [supp_sum s S hsupp]
    linarith
  intro s'
  constructor
  · rintro ⟨hs', hmin⟩
    by_contra hne
    obtain ⟨hk, hle⟩ := key s' hs'
    have := ker_half h1 hμ hμ0 hK S hS _ hk (sub_ne_zero.mpr hne)
    have := hmin s rfl
    linarith
  · rintro rfl
    refine ⟨rfl, fun s'' hs'' => ?_⟩
    obtain ⟨hk, hle⟩ := key s'' hs''
    by_cases hz : s'' - s' = 0
    · rw [sub_eq_zero.mp hz]
    · have := ker_half h1 hμ hμ0 hK S hS _ hk hz
      linarith

lemma norm2_eq_zero (v : m → ℂ) (hv : norm2 v = 0) : v = 0 := by
  unfold norm2 at hv
  rw [Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ => by positivity)] at hv
  funext p
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).mp hv p (mem_univ p)
  simpa using this

omit [Fintype ι] [DecidableEq ι] in
lemma sq_sum_cast (v : m → ℂ) : ((∑ p, ‖v p‖ ^ 2 : ℝ) : ℂ) = ∑ p, conj (v p) * v p := by
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.conj_mul']

/-- A least-squares minimiser leaves a residual orthogonal to every allowed unit atom. -/
lemma ls_orth (P : ι → Prop) (y : m → ℂ) (xk : ι → ℂ) (hxk : ∀ i, P i → xk i = 0)
    (hmin : ∀ x' : ι → ℂ, (∀ i, P i → x' i = 0) →
      norm2 (y - Φ.mulVec xk) ≤ norm2 (y - Φ.mulVec x'))
    (t : ι) (ht : ¬ P t) (h1 : G Φ t t = 1) : ip (atom Φ t) (y - Φ.mulVec xk) = 0 := by
  set r := y - Φ.mulVec xk with hr
  set z := ip (atom Φ t) r with hz
  set v : ι → ℂ := xk + z • Pi.single t (1 : ℂ) with hv
  have hsupp : ∀ i, P i → v i = 0 := fun i hi => by
    have : i ≠ t := fun e => ht (e ▸ hi)
    simp [hv, hxk i hi, this]
  have hm := hmin _ hsupp
  have hres : y - Φ.mulVec v = fun p => r p - z * atom Φ t p := by
    funext p
    simp only [hv, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_single_one, hr,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, atom, Matrix.col_apply]
    ring
  rw [hres] at hm
  unfold norm2 at hm
  rw [Real.sqrt_le_sqrt_iff (Finset.sum_nonneg fun _ _ => by positivity)] at hm
  beta_reduce at hm
  have hid : ((∑ p, ‖r p - z * atom Φ t p‖ ^ 2 : ℝ) : ℂ) =
      ((∑ p, ‖r p‖ ^ 2 : ℝ) : ℂ) - (‖z‖ : ℂ) ^ 2 := by
    rw [sq_sum_cast (fun p => r p - z * atom Φ t p), sq_sum_cast r]
    beta_reduce
    have hz' : ∑ p, conj (atom Φ t p) * r p = z := rfl
    have hzc : ∑ p, conj (r p) * atom Φ t p = conj z := by
      rw [hz, ip, map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [mul_comm]
    have h1' : ∑ p, conj (atom Φ t p) * atom Φ t p = 1 := h1
    have expand : ∀ p, conj (r p - z * atom Φ t p) * (r p - z * atom Φ t p) =
        conj (r p) * r p - conj z * (conj (atom Φ t p) * r p) - z * (conj (r p) * atom Φ t p) +
          conj z * z * (conj (atom Φ t p) * atom Φ t p) := fun p => by
      simp only [map_sub, map_mul]
      ring
    rw [Finset.sum_congr rfl fun p _ => expand p]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hz', hzc, h1', ← Complex.conj_mul' z]
    ring
  have hid' : ∑ p, ‖r p - z * atom Φ t p‖ ^ 2 = ∑ p, ‖r p‖ ^ 2 - ‖z‖ ^ 2 := by
    exact_mod_cast hid
  have : ‖z‖ ^ 2 ≤ 0 := by linarith
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
    (le_antisymm this (sq_nonneg _)))

/-- OMP selection: for `h ≠ 0` supported on `S`, some index of `S` strictly beats every index
outside `S`, with a nonzero correlation. -/
lemma select (h1 : ∀ i, G Φ i i = 1) (hμ : ∀ i j, i ≠ j → ‖G Φ i j‖ ≤ μ) (hμ0 : 0 ≤ μ)
    {K : ℕ} (hK : 2 * K * μ < 1 + μ) (S : Finset ι) (hS : S.card ≤ K)
    (h : ι → ℂ) (hsupp : ∀ j ∉ S, h j = 0) (hne : h ≠ 0) :
    ∃ i0 ∈ S, 0 < ‖ip (atom Φ i0) (Φ.mulVec h)‖ ∧
      ∀ j ∉ S, ‖ip (atom Φ j) (Φ.mulVec h)‖ < ‖ip (atom Φ i0) (Φ.mulVec h)‖ := by
  obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hne
  have hj0S : j0 ∈ S := by
    by_contra hn
    exact hj0 (hsupp j0 hn)
  obtain ⟨i0, hi0S, hmax⟩ := S.exists_max_image (fun i => ‖h i‖) ⟨j0, hj0S⟩
  set M := ‖h i0‖ with hM
  have hall : ∀ i, ‖h i‖ ≤ M := fun i => by
    by_cases hi : i ∈ S
    · exact hmax i hi
    · rw [hsupp i hi, norm_zero]; exact norm_nonneg _
  have hMpos : 0 < M := lt_of_lt_of_le (norm_pos_iff.mpr hj0) (hall j0)
  have hexp : ∀ j, ip (atom Φ j) (Φ.mulVec h) = ∑ i ∈ S, G Φ j i * h i := fun j => by
    rw [ip_mulVec]
    exact (Finset.sum_subset (subset_univ S) (fun i _ hi => by simp [hsupp i hi])).symm
  set e := (S.erase i0).card with he
  have hce : e + 1 = S.card := Finset.card_erase_add_one hi0S
  have hek : (e : ℝ) + 1 ≤ K := by exact_mod_cast hce.trans_le hS
  have hup : ∀ j ∉ S, ‖ip (atom Φ j) (Φ.mulVec h)‖ ≤ (e + 1) * μ * M := fun j hj => by
    rw [hexp]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ S, ‖G Φ j i * h i‖ ≤ ∑ i ∈ S, μ * M := Finset.sum_le_sum fun i hi => by
          rw [norm_mul]
          exact mul_le_mul (hμ j i fun e => hj (e ▸ hi)) (hall i) (norm_nonneg _) hμ0
      _ = (e + 1) * μ * M := by
          rw [Finset.sum_const, nsmul_eq_mul, ← hce]; push_cast; ring
  have hlow : M - e * μ * M ≤ ‖ip (atom Φ i0) (Φ.mulVec h)‖ := by
    rw [hexp, ← Finset.add_sum_erase _ _ hi0S, h1, one_mul]
    have hr : ‖∑ i ∈ S.erase i0, G Φ i0 i * h i‖ ≤ e * μ * M := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i ∈ S.erase i0, ‖G Φ i0 i * h i‖ ≤ ∑ i ∈ S.erase i0, μ * M :=
            Finset.sum_le_sum fun i hi => by
              rw [norm_mul]
              exact mul_le_mul (hμ i0 i (Finset.ne_of_mem_erase hi).symm) (hall i)
                (norm_nonneg _) hμ0
        _ = e * μ * M := by rw [Finset.sum_const, nsmul_eq_mul, he]; ring
    have := norm_sub_le_norm_add (h i0) (-∑ i ∈ S.erase i0, G Φ i0 i * h i)
    have t := norm_add_le (h i0 + ∑ i ∈ S.erase i0, G Φ i0 i * h i)
      (-∑ i ∈ S.erase i0, G Φ i0 i * h i)
    rw [add_neg_cancel_right, norm_neg] at t
    linarith
  have hcoef : (2 * e + 1) * μ < 1 := by nlinarith
  have hgap : (e + 1) * μ * M < M - e * μ * M := by nlinarith
  have hnn : 0 ≤ (e + 1) * μ * M := by positivity
  refine ⟨i0, hi0S, by linarith, fun j hj => ?_⟩
  linarith [hup j hj]

theorem omp (h1 : ∀ i, G Φ i i = 1) (hμ : ∀ i j, i ≠ j → ‖G Φ i j‖ ≤ μ) (hμ0 : 0 ≤ μ)
    {K : ℕ} (hK : 2 * K * μ < 1 + μ) (s : ι → ℂ) (hs : IsSparse K s) :
    OMPRecovers Φ (Φ.mulVec s) s := by
  set S := univ.filter fun i => s i ≠ 0 with hSdef
  have hSc : suppCard s = S.card := by
    unfold suppCard
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp [hSdef]
  have hsuppS : ∀ j ∉ S, s j = 0 := fun j hj => by
    by_contra h
    exact hj (by simp [hSdef, h])
  have hSK : S.card ≤ K := hSc ▸ hs
  intro lam x hrun
  obtain ⟨hx0, hstep⟩ := hrun
  rw [hSc] at hstep ⊢
  set n := S.card with hn
  let T : ℕ → Finset ι := fun k => (range k).image lam
  have memT : ∀ k i, i ∈ T k ↔ ∃ l < k, lam l = i := fun k i => by simp [T]
  have suppx : ∀ k < n, ∀ i, i ∉ T (k + 1) → x (k + 1) i = 0 := fun k hk i hi =>
    (hstep k hk).2.1 i fun l hl e => hi ((memT _ _).mpr ⟨l, by omega, e⟩)
  have orth : ∀ k < n, ∀ t ∈ T (k + 1),
      ip (atom Φ t) (Φ.mulVec s - Φ.mulVec (x (k + 1))) = 0 := fun k hk t ht =>
    ls_orth (fun i => i ∉ T (k + 1)) _ _ (suppx k hk)
      (fun x' hx' => (hstep k hk).2.2 x' fun i hi =>
        hx' i fun hm => by
          obtain ⟨l, hl, e⟩ := (memT _ _).mp hm
          exact hi l (by omega) e)
      t (not_not.mpr ht) (h1 t)
  have inv : ∀ k ≤ n, T k ⊆ S ∧ (T k).card = k ∧ ∀ i ∉ T k, x k i = 0 := by
    intro k
    induction k with
    | zero => intro _; simp [T, hx0]
    | succ k ih =>
      intro hk
      obtain ⟨hTS, hTc, hxs⟩ := ih (by omega)
      have hres : Φ.mulVec s - Φ.mulVec (x k) = Φ.mulVec (s - x k) := (Matrix.mulVec_sub _ _ _).symm
      have hhS : ∀ j ∉ S, (s - x k) j = 0 := fun j hj => by
        simp [hsuppS j hj, hxs j fun h => hj (hTS h)]
      have hhne : s - x k ≠ 0 := by
        intro h0
        have hsub : S ⊆ T k := fun i hi => by
          by_contra hn'
          have : s i = x k i := by simpa [sub_eq_zero] using congrFun h0 i
          rw [hxs i hn'] at this
          exact (by simpa [hSdef] using hi : s i ≠ 0) this
        have := Finset.card_le_card hsub
        omega
      obtain ⟨i0, hi0S, hpos, hbeat⟩ := select h1 hμ hμ0 hK S hSK _ hhS hhne
      have hsel := (hstep k (by omega)).1
      rw [hres] at hsel
      have hlamS : lam k ∈ S := by
        by_contra hn'
        exact absurd (hsel i0) (not_le.mpr (hbeat _ hn'))
      have hlamT : lam k ∉ T k := by
        intro hm
        cases k with
        | zero => simp [T] at hm
        | succ k' =>
          have ho := orth k' (by omega) (lam (k' + 1)) hm
          rw [hres] at ho
          have := hsel i0
          rw [ho, norm_zero] at this
          linarith
      have hT : T (k + 1) = insert (lam k) (T k) := by
        simp [T, Finset.range_add_one, Finset.image_insert]
      refine ⟨?_, ?_, suppx k (by omega)⟩
      · rw [hT]; exact Finset.insert_subset hlamS hTS
      · rw [hT, Finset.card_insert_of_notMem hlamT, hTc]
  cases hn0 : n with
  | zero =>
    rw [hx0]
    funext j
    by_contra hj
    have hsj : s j ≠ 0 := fun h => hj (by simp [h])
    have : j ∈ S := by simp [hSdef, hsj]
    have := Finset.card_pos.mpr ⟨j, this⟩
    omega
  | succ n' =>
    obtain ⟨hTS, hTc, hxs⟩ := inv (n' + 1) (by omega)
    have hTeq : T (n' + 1) = S := Finset.eq_of_subset_of_card_le hTS (by omega)
    have hm := (hstep n' (by omega)).2.2 s fun i hi => by
      apply hsuppS
      rw [← hTeq]
      intro hm
      obtain ⟨l, hl, e⟩ := (memT _ _).mp hm
      exact hi l (by omega) e
    rw [sub_self] at hm
    have hn0' : norm2 (0 : m → ℂ) = 0 := by simp [norm2]
    rw [hn0'] at hm
    have hz := norm2_eq_zero _ (le_antisymm hm (Real.sqrt_nonneg _))
    have hk : Φ.mulVec (x (n' + 1) - s) = 0 := by
      rw [Matrix.mulVec_sub]
      rw [sub_eq_zero] at hz ⊢
      exact hz.symm
    have hsx : ∀ j ∉ S, (x (n' + 1) - s) j = 0 := fun j hj => by
      simp [hsuppS j hj, hxs j (hTeq ▸ hj)]
    have hc : (S.card : ℝ) * μ < 1 + μ := by
      have : (S.card : ℝ) ≤ K := by exact_mod_cast hSK
      nlinarith
    exact sub_eq_zero.mp (ker_zero h1 hμ _ hk S hsx hc)

end Abstract

section Concrete

open Fin.NatCast

variable (n : ℕ) [Fact n.Prime] [NeZero n]

local notation "ψ" => (ZMod.stdAddChar : AddChar (ZMod n) ℂ)

lemma sum_lin (b : ZMod n) : ∑ x : ZMod n, ψ (b * x) = if b = 0 then (n : ℂ) else 0 := by
  simp_rw [mul_comm b]
  rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar n), ZMod.card]
  split_ifs <;> simp

lemma conj_psi (x : ZMod n) : conj (ψ x) = ψ (-x) := (AddChar.map_neg_eq_conj _ _).symm

lemma gauss_mul_conj (h2 : (2 : ZMod n) ≠ 0) (c d : ZMod n) (hc : c ≠ 0) :
    (∑ x, ψ (c * x ^ 2 + d * x)) * conj (∑ x, ψ (c * x ^ 2 + d * x)) = n := by
  rw [map_sum, Finset.sum_mul_sum, Finset.sum_comm]
  have key : ∀ y : ZMod n, ∑ x, ψ (c * x ^ 2 + d * x) * conj (ψ (c * y ^ 2 + d * y)) =
      ∑ t, ψ (c * t ^ 2 + d * t) * ψ ((2 * c * t) * y) := by
    intro y
    rw [← Equiv.sum_comp (Equiv.addRight y)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [conj_psi, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    simp only [Equiv.coe_addRight]
    ring
  rw [Finset.sum_congr rfl fun y _ => key y, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_lin]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro t _ ht
    rw [if_neg (mul_ne_zero (mul_ne_zero h2 hc) ht), mul_zero]
  · simp

lemma gauss_norm (h2 : (2 : ZMod n) ≠ 0) (c d : ZMod n) (hc : c ≠ 0) :
    ‖∑ x, ψ (c * x ^ 2 + d * x)‖ ^ 2 = n := by
  have h := gauss_mul_conj n h2 c d hc
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h

def toZ (p : Fin n) : ZMod n := ((p : ℕ) : ZMod n)

def eZ : Fin n ≃ ZMod n where
  toFun := toZ n
  invFun x := ⟨x.val, ZMod.val_lt x⟩
  left_inv p := by
    ext
    simp [toZ, ZMod.val_natCast, Nat.mod_eq_of_lt p.isLt]
  right_inv x := by simp [toZ]

lemma toZ_sub (p q : Fin n) : toZ n (p - q) = toZ n p - toZ n q := by
  rw [toZ, toZ, toZ, Fin.val_sub, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub q.isLt.le,
    ZMod.natCast_self]
  ring

lemma toZ_natCast (b : ℕ) : toZ n (b : Fin n) = (b : ZMod n) := by
  rw [toZ, Fin.val_natCast, ZMod.natCast_mod]

lemma psi_natCast (k : ℕ) :
    ψ (k : ZMod n) = Complex.exp (2 * Real.pi * Complex.I * k / n) := by
  have := ZMod.stdAddChar_coe (N := n) (k : ℤ)
  push_cast at this
  exact this

lemma omega_pow (k : ℕ) : omega n ^ k = ψ (k : ZMod n) := by
  rw [psi_natCast, omega, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

noncomputable def c0 : ℂ := ((Real.sqrt n : ℝ) : ℂ)⁻¹

lemma alltop_eq (p : Fin n) : alltop n p = c0 n * ψ (toZ n p ^ 3) := by
  rw [alltop, show toZ n p ^ 3 = (((p : ℕ) ^ 3 : ℕ) : ZMod n) by simp [toZ], psi_natCast, c0]
  push_cast
  ring_nf

lemma c0_sq : conj (c0 n) * c0 n = (n : ℂ)⁻¹ := by
  rw [c0, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg _)]
  push_cast; rfl

lemma shift_cond (p q : Fin n) : ((p : ℕ) = ((q : ℕ) + 1) % n) ↔ q = p - 1 := by
  rw [eq_sub_iff_add_eq, Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  exact eq_comm

lemma shift_mulVec (v : Fin n → ℂ) : (shiftMat n).mulVec v = fun p => v (p - 1) := by
  funext p
  simp only [shiftMat, Matrix.mulVec, dotProduct, shift_cond, ite_mul, one_mul, zero_mul]
  simp

lemma shiftPow_mulVec (b : ℕ) (v : Fin n → ℂ) :
    (shiftMat n ^ b).mulVec v = fun p => v (p - b) := by
  induction b generalizing v with
  | zero => funext p; simp
  | succ b ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, shift_mulVec, ih]
    funext p
    congr 1
    push_cast
    rw [sub_sub, add_comm]

def A (i : Fin (n ^ 2)) : ZMod n := (((i : ℕ) % n : ℕ) : ZMod n)
def B (i : Fin (n ^ 2)) : ZMod n := (((i : ℕ) / n : ℕ) : ZMod n)

lemma atom_eq (i : Fin (n ^ 2)) (p : Fin n) :
    atom (gaborDict n (alltop n)) i p = c0 n * ψ (toZ n p * A n i + (toZ n p - B n i) ^ 3) := by
  simp only [atom, gaborDict, tfShift, modMat, Matrix.diagonal_pow, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_diagonal, shiftPow_mulVec, alltop_eq, Pi.pow_apply, toZ_sub, toZ_natCast]
  rw [← pow_mul, omega_pow, mul_left_comm, ← AddChar.map_add_eq_mul]
  congr 2
  simp [toZ, A, B]

lemma AB_inj (i j : Fin (n ^ 2)) (hA : A n i = A n j) (hB : B n i = B n j) : i = j := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [A, A, ZMod.natCast_eq_natCast_iff', Nat.mod_mod, Nat.mod_mod] at hA
  rw [B, B, ZMod.natCast_eq_natCast_iff'] at hB
  have hi : (i : ℕ) / n < n := Nat.div_lt_of_lt_mul (by simpa [sq] using i.isLt)
  have hj : (j : ℕ) / n < n := Nat.div_lt_of_lt_mul (by simpa [sq] using j.isLt)
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hB
  ext
  rw [← Nat.div_add_mod (i : ℕ) n, ← Nat.div_add_mod (j : ℕ) n, hA, hB]

lemma gram (i j : Fin (n ^ 2)) :
    G (gaborDict n (alltop n)) i j = (n : ℂ)⁻¹ * ψ (B n i ^ 3 - B n j ^ 3) *
      ∑ x, ψ (3 * (B n i - B n j) * x ^ 2 + (3 * (B n j ^ 2 - B n i ^ 2) + A n j - A n i) * x) := by
  rw [G, ip, mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Equiv.sum_comp (eZ n)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [atom_eq, atom_eq, star_mul', mul_mul_mul_comm, RCLike.star_def, c0_sq,
    conj_psi, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 2
  simp only [eZ, Equiv.coe_fn_mk]
  ring

lemma gram_diag (i : Fin (n ^ 2)) : G (gaborDict n (alltop n)) i i = 1 := by
  rw [gram]
  have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp [this]

lemma gram_off (h2 : (2 : ZMod n) ≠ 0) (h3 : (3 : ZMod n) ≠ 0) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ : 1 / (n : ℝ) ≤ μ ^ 2) (i j : Fin (n ^ 2)) (hij : i ≠ j) :
    ‖G (gaborDict n (alltop n)) i j‖ ≤ μ := by
  rw [gram]
  by_cases hB : B n i = B n j
  · have hA : A n j - A n i ≠ 0 := fun h => hij (AB_inj n i j (sub_eq_zero.mp h).symm hB)
    rw [hB]
    simp only [sub_self, mul_zero, zero_mul, zero_add]
    rw [sum_lin, if_neg (by simpa using hA)]
    simpa using hμ0
  · have hc : 3 * (B n i - B n j) ≠ 0 := mul_ne_zero h3 (sub_ne_zero.mpr hB)
    have h5 := gauss_norm n h2 _ (3 * (B n j ^ 2 - B n i ^ 2) + A n j - A n i) hc
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    have hsq : ‖(n : ℂ)⁻¹ * ψ (B n i ^ 3 - B n j ^ 3) *
        ∑ x, ψ (3 * (B n i - B n j) * x ^ 2 + (3 * (B n j ^ 2 - B n i ^ 2) + A n j - A n i) * x)‖ ^ 2
        ≤ μ ^ 2 := by
      rw [norm_mul, norm_mul, AddChar.norm_apply, mul_one, mul_pow, h5, norm_inv,
        Complex.norm_natCast]
      refine le_trans (le_of_eq ?_) hμ
      field_simp
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hμ0 two_ne_zero).mp hsq

lemma synth_eq (s : Fin (n ^ 2) → ℂ) :
    (tfSynth n s).mulVec (alltop n) = (gaborDict n (alltop n)).mulVec s := by
  rw [tfSynth, Matrix.sum_mulVec]
  funext p
  simp only [Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, gaborDict]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]

/-- Recovery for the Alltop Gabor dictionary of prime length `n ≥ 5`, given `μ ≥ 1/√n` with
`2Kμ < 1 + μ`. -/
theorem recovery (h2 : (2 : ZMod n) ≠ 0) (h3 : (3 : ZMod n) ≠ 0) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ : 1 / (n : ℝ) ≤ μ ^ 2) {K : ℕ} (hK : 2 * K * μ < 1 + μ)
    (s : Fin (n ^ 2) → ℂ) (hs : IsSparse K s) :
    BPRecovers (gaborDict n (alltop n)) ((tfSynth n s).mulVec (alltop n)) s ∧
    OMPRecovers (gaborDict n (alltop n)) ((tfSynth n s).mulVec (alltop n)) s := by
  rw [synth_eq]
  have hd := gram_diag n
  have ho := gram_off n h2 h3 hμ0 hμ
  refine ⟨?_, omp hd ho hμ0 hK s hs⟩
  refine bp hd ho hμ0 hK s (univ.filter fun i => s i ≠ 0) ?_ fun j hj => ?_
  · refine le_trans (le_of_eq ?_) hs
    unfold suppCard
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp
  · by_contra h
    exact hj (by simp [h])

end Concrete

end AlltopRecK

instance : Fact (Nat.Prime 29) := ⟨by norm_num⟩

open CompressedSensingRadar in
theorem solution (s : Fin (29 ^ 2) → ℂ) (hs : IsSparse 3 s) :
    BPRecovers (gaborDict 29 (alltop 29)) ((tfSynth 29 s).mulVec (alltop 29)) s ∧
    OMPRecovers (gaborDict 29 (alltop 29)) ((tfSynth 29 s).mulVec (alltop 29)) s :=
  AlltopRecK.recovery 29 (by decide) (by decide) (μ := 19 / 100) (by norm_num) (by norm_num)
    (by norm_num) s hs
