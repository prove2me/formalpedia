-- Prove2me | solution 1 for FullyConnectedAreaLaw.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:38:55.522994+00:00
-- url     : https://prove2.me/submissions/3545c08e-5cef-440e-ba55-a17ac62b0173

import Mathlib
import Definitions.hex_7c.hex_06.Def_FullyConnectedAreaLaw_Basic
import Definitions.hex_e6.hex_a0.Def_FullyConnectedAreaLaw_Model

set_option autoImplicit false

open scoped BigOperators Matrix

noncomputable section

open FullyConnectedAreaLaw
open Classical

namespace L2Aux

variable {n d : ℕ}

lemma supp_mul_apply (X Y : Op n d) (Z Z' : Finset (Fin n)) (hZ : Disjoint Z Z')
    (oX : Matrix (↥Z → Fin d) (↥Z → Fin d) ℂ) (oY : Matrix (↥Z' → Fin d) (↥Z' → Fin d) ℂ)
    (hX : ∀ x y : Cfg n d, X x y = if (∀ i, i ∉ Z → x i = y i) then
      oX (fun i => x i) (fun i => y i) else 0)
    (hY : ∀ x y : Cfg n d, Y x y = if (∀ i, i ∉ Z' → x i = y i) then
      oY (fun i => x i) (fun i => y i) else 0)
    (x y : Cfg n d) :
    (X * Y) x y = if (∀ i, i ∉ Z → i ∉ Z' → x i = y i) then
      oX (fun i => x i) (fun i => y i) * oY (fun i => x i) (fun i => y i) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hxy : ∀ i, i ∉ Z → i ∉ Z' → x i = y i
  · rw [if_pos hxy]
    set w : Cfg n d := fun i => if i ∈ Z then y i else x i with hw
    have hw1 : ∀ i, i ∉ Z → x i = w i := by
      intro i hi; simp [hw, hi]
    have hw2 : ∀ i, i ∉ Z' → w i = y i := by
      intro i hi
      by_cases hiZ : i ∈ Z
      · simp [hw, hiZ]
      · simp only [hw, hiZ, if_false]; exact hxy i hiZ hi
    rw [Finset.sum_eq_single w]
    · rw [hX, hY, if_pos hw1, if_pos hw2]
      congr 1
      · congr 1
        funext i
        simp [hw, i.2]
      · congr 1
        funext i
        have : (i : Fin n) ∉ Z := fun h => Finset.disjoint_left.mp hZ h i.2
        simp [hw, this]
    · intro v _ hv
      rw [hX, hY]
      by_cases h1 : ∀ i, i ∉ Z → x i = v i
      · by_cases h2 : ∀ i, i ∉ Z' → v i = y i
        · exfalso
          apply hv
          funext i
          by_cases hi : i ∈ Z
          · have hi' : i ∉ Z' := fun h => Finset.disjoint_left.mp hZ hi h
            rw [h2 i hi', ← hw2 i hi']
          · rw [← h1 i hi, hw1 i hi]
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hxy]
    apply Finset.sum_eq_zero
    intro v _
    push Not at hxy
    obtain ⟨i, hiZ, hiZ', hne⟩ := hxy
    rw [hX, hY]
    by_cases h1 : ∀ j, j ∉ Z → x j = v j
    · rw [if_pos h1, if_neg, mul_zero]
      intro h2
      exact hne ((h1 i hiZ).trans (h2 i hiZ'))
    · rw [if_neg h1, zero_mul]

/-- Operators supported on disjoint sets commute. -/
lemma supp_commute (X Y : Op n d) (Z Z' : Finset (Fin n)) (hX : IsSupportedOn X Z)
    (hY : IsSupportedOn Y Z') (hZ : Disjoint Z Z') : X * Y = Y * X := by
  obtain ⟨oX, hoX⟩ := hX
  obtain ⟨oY, hoY⟩ := hY
  ext x y
  rw [supp_mul_apply X Y Z Z' hZ oX oY hoX hoY, supp_mul_apply Y X Z' Z hZ.symm oY oX hoY hoX]
  have hc : (∀ i, i ∉ Z → i ∉ Z' → x i = y i) ↔ (∀ i, i ∉ Z' → i ∉ Z → x i = y i) :=
    ⟨fun h i a b => h i b a, fun h i a b => h i b a⟩
  by_cases h : ∀ i, i ∉ Z → i ∉ Z' → x i = y i
  · rw [if_pos h, if_pos (hc.mp h), mul_comm]
  · rw [if_neg h, if_neg (fun h' => h (hc.mpr h'))]

lemma dcomm_zero (a h b : Op n d) (hah : a * h = h * a) (hab : a * b = b * a) :
    a * (h * b - b * h) - (h * b - b * h) * a = 0 := by
  have e1 : a * (h * b) = h * b * a := by
    rw [← mul_assoc, hah, mul_assoc, hab, ← mul_assoc]
  have e2 : a * (b * h) = b * h * a := by
    rw [← mul_assoc, hab, mul_assoc, hah, ← mul_assoc]
  rw [mul_sub, e1, e2, sub_mul, sub_self]

section Norms

open scoped Matrix.Norms.L2Operator

lemma opNorm_eq (X : Op n d) : opNorm X = ‖X‖ := rfl

lemma norm_comm_le (X Y : Op n d) : ‖X * Y - Y * X‖ ≤ 2 * ‖X‖ * ‖Y‖ := by
  calc ‖X * Y - Y * X‖ ≤ ‖X * Y‖ + ‖Y * X‖ := norm_sub_le _ _
    _ ≤ ‖X‖ * ‖Y‖ + ‖Y‖ * ‖X‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖X‖ * ‖Y‖ := by ring

lemma norm_dcomm_le (a h b : Op n d) :
    ‖a * (h * b - b * h) - (h * b - b * h) * a‖ ≤ 4 * ‖a‖ * ‖h‖ * ‖b‖ := by
  calc ‖a * (h * b - b * h) - (h * b - b * h) * a‖ ≤ 2 * ‖a‖ * ‖h * b - b * h‖ :=
        norm_comm_le _ _
    _ ≤ 2 * ‖a‖ * (2 * ‖h‖ * ‖b‖) := by
        gcongr
        exact norm_comm_le _ _
    _ = 4 * ‖a‖ * ‖h‖ * ‖b‖ := by ring

/-- `|⟨Ω, XΩ⟩| ≤ ‖X‖` for a unit vector `Ω`. -/
lemma re_expect_le (X : Op n d) (Ω : Vec n d) (hΩ : vnorm Ω = 1) :
    (expect X Ω).re ≤ ‖X‖ := by
  have hvn : ‖(WithLp.toLp 2 Ω : EuclideanSpace ℂ (Cfg n d))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    unfold vnorm at hΩ
    rw [← hΩ]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Complex.normSq_eq_norm_sq]
  have hinner : expect X Ω = inner ℂ (WithLp.toLp 2 Ω : EuclideanSpace ℂ (Cfg n d))
      (Matrix.toEuclideanCLM (n := Cfg n d) (𝕜 := ℂ) X (WithLp.toLp 2 Ω)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    unfold expect FullyConnectedAreaLaw.inner
    simp only [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_toLp, dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  calc (expect X Ω).re ≤ ‖expect X Ω‖ := Complex.re_le_norm _
    _ = ‖inner ℂ (WithLp.toLp 2 Ω : EuclideanSpace ℂ (Cfg n d))
      (Matrix.toEuclideanCLM (n := Cfg n d) (𝕜 := ℂ) X (WithLp.toLp 2 Ω))‖ := by rw [hinner]
    _ ≤ ‖(WithLp.toLp 2 Ω : EuclideanSpace ℂ (Cfg n d))‖ *
        ‖Matrix.toEuclideanCLM (n := Cfg n d) (𝕜 := ℂ) X (WithLp.toLp 2 Ω)‖ :=
        norm_inner_le_norm _ _
    _ ≤ 1 * (‖X‖ * 1) := by
        rw [hvn]
        gcongr
        calc ‖Matrix.toEuclideanCLM (n := Cfg n d) (𝕜 := ℂ) X (WithLp.toLp 2 Ω)‖
            ≤ ‖Matrix.toEuclideanCLM (n := Cfg n d) (𝕜 := ℂ) X‖ *
              ‖(WithLp.toLp 2 Ω : EuclideanSpace ℂ (Cfg n d))‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ = ‖X‖ * 1 := by rw [hvn]; rfl
    _ = ‖X‖ := by ring

end Norms


lemma finner_conjTranspose {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (ψ φ : ι → ℂ) :
    inner ψ (Aᴴ *ᵥ φ) = inner (A *ᵥ ψ) φ := by
  unfold FullyConnectedAreaLaw.inner
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  refine Finset.sum_congr rfl (fun y _ => ?_)
  ring

lemma finner_conj {ι : Type} [Fintype ι] (ψ φ : ι → ℂ) : inner φ ψ = star (inner ψ φ) := by
  unfold FullyConnectedAreaLaw.inner
  rw [star_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [star_mul', star_star, mul_comm]

lemma finner_sub_right {ι : Type} [Fintype ι] (ψ φ φ' : ι → ℂ) :
    inner ψ (φ - φ') = inner ψ φ - inner ψ φ' := by
  unfold FullyConnectedAreaLaw.inner; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_); simp [mul_sub]

lemma finner_add_right {ι : Type} [Fintype ι] (ψ φ φ' : ι → ℂ) :
    inner ψ (φ + φ') = inner ψ φ + inner ψ φ' := by
  unfold FullyConnectedAreaLaw.inner; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_); simp [mul_add]

lemma finner_sub_left {ι : Type} [Fintype ι] (ψ ψ' φ : ι → ℂ) :
    inner (ψ - ψ') φ = inner ψ φ - inner ψ' φ := by
  unfold FullyConnectedAreaLaw.inner; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_); simp [sub_mul]

lemma finner_smul_right {ι : Type} [Fintype ι] (ψ φ : ι → ℂ) (c : ℂ) :
    inner ψ (c • φ) = c * inner ψ φ := by
  unfold FullyConnectedAreaLaw.inner; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_); simp; ring

lemma finner_smul_left {ι : Type} [Fintype ι] (ψ φ : ι → ℂ) (c : ℂ) :
    inner (c • ψ) φ = star c * inner ψ φ := by
  unfold FullyConnectedAreaLaw.inner; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_); simp [star_mul']; ring

lemma vnorm_sq_eq {ι : Type} [Fintype ι] (ψ : ι → ℂ) : vnorm ψ ^ 2 = (inner ψ ψ).re := by
  unfold vnorm FullyConnectedAreaLaw.inner
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun x _ => Complex.normSq_nonneg _)), Complex.re_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Complex.normSq_apply]
  simp [Complex.mul_re]

lemma finner_self_im {ι : Type} [Fintype ι] (ψ : ι → ℂ) : (inner ψ ψ).im = 0 := by
  unfold FullyConnectedAreaLaw.inner
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  simp [Complex.mul_im]; ring

/-- The gap bounds the variance by the double commutator. -/
lemma var_le_dcomm (A H : Op n d) (hA : A.IsHermitian) (hH : H.IsHermitian) (Ω : Vec n d)
    (E0 Δ : ℝ) (hgs : IsGappedGroundState H Ω E0 Δ) :
    ((expect (A * A) Ω).re - (expect A Ω).re ^ 2) * Δ ≤
      (1 / 2) * (expect (A * (H * A - A * H) - (H * A - A * H) * A) Ω).re := by
  obtain ⟨hΩn, hHΩ, hgap⟩ := hgs
  have hΩΩ : inner Ω Ω = 1 := by
    have h1 := vnorm_sq_eq Ω
    rw [hΩn, one_pow] at h1
    apply Complex.ext
    · rw [← h1]; simp
    · rw [finner_self_im]; simp
  set u := A *ᵥ Ω with hu
  set mC := expect A Ω with hmC
  have hmC_conj : star mC = mC := by
    rw [hmC]
    unfold expect
    rw [← finner_conj, ← hA.eq, finner_conjTranspose, hA.eq]
  have hmC_real : (mC.re : ℂ) = mC := by
    apply Complex.ext
    · simp
    · have := congrArg Complex.im hmC_conj
      simp only [Complex.star_def, Complex.conj_im] at this
      simp; linarith
  set ψ := u - mC • Ω with hψ
  have horth : inner Ω ψ = 0 := by
    rw [hψ, finner_sub_right, finner_smul_right, hΩΩ, mul_one]
    unfold expect at hmC
    rw [hu, ← hmC, sub_self]
  have hg := hgap ψ horth
  -- the norm of `ψ`
  have huu : inner u u = expect (A * A) Ω := by
    unfold expect
    rw [hu, ← Matrix.mulVec_mulVec, ← finner_conjTranspose, hA.eq]
  have huΩ : inner u Ω = mC := by
    rw [finner_conj, hu]
    have : inner Ω (A *ᵥ Ω) = mC := rfl
    rw [this, hmC_conj]
  have hψψ : inner ψ ψ = expect (A * A) Ω - mC * mC := by
    rw [hψ, finner_sub_left, finner_sub_right, finner_sub_right, finner_smul_right,
      finner_smul_left, finner_smul_left, finner_smul_right, huu, huΩ, hΩΩ, hmC_conj]
    have : inner Ω u = mC := rfl
    rw [this]
    ring
  -- the energy of `ψ`
  set K := H - (E0 : ℂ) • (1 : Op n d) with hK
  have hKΩ : K *ᵥ Ω = 0 := by
    rw [hK, Matrix.sub_mulVec, hHΩ, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
  have hKh : Kᴴ = K := by
    rw [hK, Matrix.conjTranspose_sub, hH.eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp
  have hKψ : K *ᵥ ψ = K *ᵥ u := by
    rw [hψ, Matrix.mulVec_sub, Matrix.mulVec_smul, hKΩ, smul_zero, sub_zero]
  have hΩK : inner Ω (K *ᵥ u) = 0 := by
    rw [← hKh, finner_conjTranspose, hKΩ]
    unfold FullyConnectedAreaLaw.inner; simp
  have hEψ : expect K ψ = inner u (K *ᵥ u) := by
    unfold expect
    rw [hKψ, hψ, finner_sub_left, finner_smul_left, hΩK, mul_zero, sub_zero]
  -- the double commutator
  have hAadj : ∀ v w : Vec n d, inner v (A *ᵥ w) = inner (A *ᵥ v) w := by
    intro v w
    rw [← finner_conjTranspose, hA.eq]
  have hHadj : ∀ v w : Vec n d, inner v (H *ᵥ w) = inner (H *ᵥ v) w := by
    intro v w
    rw [← finner_conjTranspose, hH.eq]
  have hdc : expect (A * (H * A - A * H) - (H * A - A * H) * A) Ω = 2 * inner u (K *ᵥ u) := by
    unfold expect
    have e1 : (A * (H * A - A * H) - (H * A - A * H) * A) *ᵥ Ω =
        A *ᵥ (H *ᵥ u) - A *ᵥ (A *ᵥ (H *ᵥ Ω)) - (H *ᵥ (A *ᵥ u) - A *ᵥ (H *ᵥ u)) := by
      rw [hu]
      simp only [Matrix.sub_mulVec, Matrix.mulVec_sub, ← Matrix.mulVec_mulVec]
    rw [e1, finner_sub_right, finner_sub_right, finner_sub_right]
    rw [hHΩ, Matrix.mulVec_smul, Matrix.mulVec_smul, finner_smul_right]
    rw [hAadj Ω (H *ᵥ u), hHadj Ω (A *ᵥ u), hHΩ, finner_smul_left, hAadj Ω (A *ᵥ Ω), ← hu]
    have hst : star (E0 : ℂ) = E0 := by simp
    rw [hst]
    have hKu : K *ᵥ u = H *ᵥ u - (E0 : ℂ) • u := by
      rw [hK, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hKu, finner_sub_right, finner_smul_right]
    ring
  rw [hEψ, vnorm_sq_eq, hψψ] at hg
  rw [hdc]
  have him : mC.im = 0 := by
    have := congrArg Complex.im hmC_conj
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  have hre : (expect (A * A) Ω - mC * mC).re = (expect (A * A) Ω).re - (expect A Ω).re ^ 2 := by
    rw [← hmC]
    simp [Complex.sub_re, Complex.mul_re, him, sq]
  rw [hre] at hg
  have : (2 * inner u (K *ᵥ u)).re = 2 * (inner u (K *ᵥ u)).re := by simp
  rw [this]
  linarith


/-- A union bound: a set meeting `T` contains some point of `T`. -/
lemma union_bound (f : Finset (Fin n) → ℝ) (hf : ∀ Z, 0 ≤ f Z) (T : Finset (Fin n)) :
    ∑ Z, (if (Z ∩ T).Nonempty then f Z else 0) ≤
      ∑ i ∈ T, ∑ Z, (if i ∈ Z then f Z else 0) := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun Z _ => ?_)
  split_ifs with hZ
  · obtain ⟨i, hi⟩ := hZ
    rw [Finset.mem_inter] at hi
    have hle := Finset.single_le_sum (f := fun j => if j ∈ Z then f Z else 0)
      (fun j _ => by split_ifs <;> simp [hf Z]) hi.2
    simp only [if_pos hi.1] at hle
    exact hle
  · exact Finset.sum_nonneg (fun j _ => by split_ifs <;> simp [hf Z])

lemma dcomm_sum (a h : Finset (Fin n) → Op n d) :
    (∑ Z, a Z) * ((∑ Z, h Z) * (∑ Z, a Z) - (∑ Z, a Z) * (∑ Z, h Z)) -
      ((∑ Z, h Z) * (∑ Z, a Z) - (∑ Z, a Z) * (∑ Z, h Z)) * (∑ Z, a Z) =
    ∑ Z'', ∑ Z, ∑ Z', (a Z'' * (h Z * a Z' - a Z' * h Z) - (h Z * a Z' - a Z' * h Z) * a Z'') := by
  have hC : (∑ Z, h Z) * (∑ Z, a Z) - (∑ Z, a Z) * (∑ Z, h Z) =
      ∑ Z, ∑ Z', (h Z * a Z' - a Z' * h Z) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (f := fun Z' Z => a Z' * h Z),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun Z _ => ?_)
    rw [← Finset.sum_sub_distrib]
  rw [hC, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun Z'' _ => ?_)
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun Z _ => ?_)
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]

end L2Aux

open L2Aux in
open scoped Matrix.Norms.L2Operator in
set_option maxHeartbeats 4000000 in
/-- **Lemma 2** (gap–variance trade-off). arXiv:2411.02140v3, Lemma 2, SI p. 6 (PDF 17).

Standing model: `n` qudits of dimension `d < n`, `H = Σ_Z h_Z` a `k`-local Hamiltonian with
(S.5), `Ω` a nondegenerate ground state of `H` (energy `E₀`) with gap at least `Δ > 0`.
Let `A_L = Σ_{Z ⊆ L, |Z| ≤ k_A} a_Z` be Hermitian, each `a_Z` supported on `Z`, with
`Σ_{Z ∋ i} ‖a_Z‖ ≤ 1` for all `i ∈ L` (Eq. (S.44)). Then
`Var_Ω(A_L) · Δ ≤ γ_{k_A}² ḡ |L|` with `γ_{k_A}² = 18 k_A² k (k + k_A)`, and `γ_k = 6k² = γ`. -/
theorem solution {n d k : ℕ} (g0 g1 : ℝ) (h : Finset (Fin n) → Op n d)
    (hdn : d < n) (hloc : IsKLocalFamily k h) (hkac : KacBound g0 g1 h)
    (Ω : Vec n d) (E0 Δ : ℝ) (hΔ : 0 < Δ) (hgs : IsGappedGroundState (ham h) Ω E0 Δ)
    (L : Finset (Fin n)) (kA : ℕ) (a : Finset (Fin n) → Op n d)
    (ha_supp : ∀ Z, IsSupportedOn (a Z) Z)
    (ha_zero : ∀ Z : Finset (Fin n), ¬ (Z ⊆ L ∧ Z.card ≤ kA) → a Z = 0)
    (ha_ext : ∀ i ∈ L,
      ∑ Z ∈ (Finset.univ.filter fun Z : Finset (Fin n) => i ∈ Z), opNorm (a Z) ≤ 1)
    (ha_herm : (∑ Z : Finset (Fin n), a Z).IsHermitian) :
    ((expect ((∑ Z : Finset (Fin n), a Z) * (∑ Z : Finset (Fin n), a Z)) Ω).re
        - (expect (∑ Z : Finset (Fin n), a Z) Ω).re ^ 2) * Δ
      ≤ 18 * (kA : ℝ) ^ 2 * k * (k + kA) * gbar g0 g1 * L.card ∧
    Real.sqrt (18 * (k : ℝ) ^ 2 * k * (k + k)) = gammaK k := by
  refine ⟨?_, ?_⟩
  swap
  · unfold gammaK
    rw [show (18 : ℝ) * k ^ 2 * k * (k + k) = (6 * k ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  set A := ∑ Z : Finset (Fin n), a Z with hAdef
  have hHsum : ham h = ∑ Z, h Z := rfl
  have hH : (ham h).IsHermitian := by
    show (∑ Z, h Z)ᴴ = ∑ Z, h Z
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl (fun Z _ => (hloc Z).1.eq)
  -- basic facts
  have hΩΩ : inner Ω Ω = 1 := by
    have h1 := vnorm_sq_eq Ω
    rw [hgs.1, one_pow] at h1
    apply Complex.ext
    · rw [← h1]; simp
    · rw [finner_self_im]; simp
  have hd : 0 < d := by
    by_contra h0
    have h00 : d = 0 := by omega
    subst h00
    have hemp : IsEmpty (Cfg n 0) := ⟨fun x => (x ⟨0, by omega⟩).elim0⟩
    have : inner Ω Ω = 0 := by
      unfold FullyConnectedAreaLaw.inner
      exact Finset.sum_of_isEmpty _
    rw [hΩΩ] at this
    exact one_ne_zero this
  have hn0 : 0 < n := by omega
  have hg0 : 0 ≤ g0 := le_trans (norm_nonneg _) (hkac.1 ⟨0, hn0⟩)
  have hg1 : 0 ≤ g1 := by
    have h01 : (⟨0, hn0⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this
    have := hkac.2 _ _ h01
    have hnn : 0 ≤ ∑ Z ∈ (Finset.univ.filter fun Z : Finset (Fin n) =>
        (⟨0, hn0⟩ : Fin n) ∈ Z ∧ (⟨1, by omega⟩ : Fin n) ∈ Z), opNorm (h Z) :=
      Finset.sum_nonneg (fun Z _ => norm_nonneg _)
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have := le_trans hnn this
    rwa [le_div_iff₀ hnR, zero_mul] at this
  -- the variance bound
  have hvar := var_le_dcomm A (ham h) ha_herm hH Ω E0 Δ hgs
  have hre := re_expect_le (A * (ham h * A - A * ham h) - (ham h * A - A * ham h) * A) Ω hgs.1
  -- termwise bound for the double commutator
  set na : Finset (Fin n) → ℝ := fun Z => ‖a Z‖ with hna
  set nh : Finset (Fin n) → ℝ := fun Z => ‖h Z‖ with hnh
  have hna0 : ∀ Z, 0 ≤ na Z := fun Z => norm_nonneg _
  have hnh0 : ∀ Z, 0 ≤ nh Z := fun Z => norm_nonneg _
  set T : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → ℝ := fun Z'' Z Z' =>
    if (Z ∩ Z').Nonempty then
      (if (Z'' ∩ (Z ∪ Z')).Nonempty then 4 * na Z'' * nh Z * na Z' else 0) else 0 with hT
  have hB : ‖A * (ham h * A - A * ham h) - (ham h * A - A * ham h) * A‖ ≤
      ∑ Z'', ∑ Z, ∑ Z', T Z'' Z Z' := by
    rw [hHsum, hAdef, dcomm_sum]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun Z'' _ => ?_)
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun Z _ => ?_)
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun Z' _ => ?_)
    by_cases h1 : (Z ∩ Z').Nonempty
    · by_cases h2 : (Z'' ∩ (Z ∪ Z')).Nonempty
      · simp only [hT, if_pos h1, if_pos h2]
        exact norm_dcomm_le _ _ _
      · have he : Z'' ∩ (Z ∪ Z') = ∅ := Finset.not_nonempty_iff_eq_empty.mp h2
        have hd1 : Disjoint Z'' Z := by
          rw [Finset.disjoint_iff_inter_eq_empty]
          apply Finset.subset_empty.mp
          rw [← he]
          exact Finset.inter_subset_inter_left Finset.subset_union_left
        have hd2 : Disjoint Z'' Z' := by
          rw [Finset.disjoint_iff_inter_eq_empty]
          apply Finset.subset_empty.mp
          rw [← he]
          exact Finset.inter_subset_inter_left Finset.subset_union_right
        rw [dcomm_zero _ _ _ (supp_commute _ _ _ _ (ha_supp Z'') (hloc Z).2.1 hd1)
          (supp_commute _ _ _ _ (ha_supp Z'') (ha_supp Z') hd2)]
        simp [hT, h1, h2]
    · have hdisj : Disjoint Z Z' :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp h1)
      rw [supp_commute _ _ _ _ (hloc Z).2.1 (ha_supp Z') hdisj, sub_self, mul_zero, zero_mul,
        sub_zero, norm_zero]
      simp [hT, h1]
  -- combinatorial bounds
  have hsa : ∀ Z, a Z ≠ 0 → Z ⊆ L ∧ Z.card ≤ kA := by
    intro Z hZ; by_contra hc; exact hZ (ha_zero Z hc)
  have hsh : ∀ Z, h Z ≠ 0 → Z.card ≤ k := by
    intro Z hZ; by_contra hc; push Not at hc; exact hZ ((hloc Z).2.2 hc)
  have hrow : ∀ i, ∑ Z, (if i ∈ Z then na Z else 0) ≤ 1 := by
    intro i
    by_cases hi : i ∈ L
    · have := ha_ext i hi
      rw [Finset.sum_filter] at this
      exact this
    · have : ∑ Z, (if i ∈ Z then na Z else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro Z _
        split_ifs with hiZ
        · have : a Z = 0 := by
            apply ha_zero
            rintro ⟨hZL, -⟩
            exact hi (hZL hiZ)
          simp [hna, this]
        · rfl
      rw [this]; norm_num
  have hC1 : ∀ S : Finset (Fin n), ∑ Z, (if (Z ∩ S).Nonempty then na Z else 0) ≤ S.card := by
    intro S
    calc _ ≤ ∑ i ∈ S, ∑ Z, (if i ∈ Z then na Z else 0) := union_bound na hna0 S
      _ ≤ ∑ i ∈ S, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hrow i)
      _ = S.card := by simp
  have hhrow : ∀ i, ∑ Z, (if i ∈ Z then nh Z else 0) ≤ g0 + g1 := by
    intro i
    have hnn : ∀ Z, 0 ≤ (if (Z ∩ Finset.univ.erase i).Nonempty then
        (if i ∈ Z then nh Z else 0) else 0) := by
      intro Z; split_ifs <;> simp [hnh0]
    have hpt : ∀ Z, (if i ∈ Z then nh Z else 0) ≤ (if Z = {i} then nh Z else 0) +
        (if (Z ∩ Finset.univ.erase i).Nonempty then (if i ∈ Z then nh Z else 0) else 0) := by
      intro Z
      by_cases hiZ : i ∈ Z
      · by_cases hZi : Z = {i}
        · rw [if_pos hiZ, if_pos hZi]
          have : 0 ≤ (if (Z ∩ Finset.univ.erase i).Nonempty then nh Z else 0) := by
            split_ifs <;> simp [hnh0]
          linarith
        · have hne : (Z ∩ Finset.univ.erase i).Nonempty := by
            by_contra hc
            apply hZi
            rw [Finset.not_nonempty_iff_eq_empty] at hc
            ext j
            constructor
            · intro hj
              by_contra hji
              rw [Finset.mem_singleton] at hji
              have : j ∈ Z ∩ Finset.univ.erase i :=
                Finset.mem_inter.mpr ⟨hj, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩⟩
              rw [hc] at this
              exact Finset.notMem_empty _ this
            · intro hj
              rw [Finset.mem_singleton] at hj
              rw [hj]
              exact hiZ
          rw [if_pos hiZ, if_neg hZi, if_pos hne, zero_add]
      · rw [if_neg hiZ]
        have h1 : 0 ≤ (if Z = {i} then nh Z else 0) := by split_ifs <;> simp [hnh0]
        simp only [ite_self, add_zero]
        exact h1
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    calc ∑ Z, (if i ∈ Z then nh Z else 0)
        ≤ ∑ Z, ((if Z = {i} then nh Z else 0) +
          (if (Z ∩ Finset.univ.erase i).Nonempty then (if i ∈ Z then nh Z else 0) else 0)) :=
          Finset.sum_le_sum (fun Z _ => hpt Z)
      _ = nh {i} + ∑ Z, (if (Z ∩ Finset.univ.erase i).Nonempty then
          (if i ∈ Z then nh Z else 0) else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp
      _ ≤ g0 + ∑ j ∈ Finset.univ.erase i, ∑ Z, (if j ∈ Z then (if i ∈ Z then nh Z else 0) else 0) :=
          add_le_add (hkac.1 i) (union_bound _ (fun Z => by split_ifs <;> simp [hnh0]) _)
      _ ≤ g0 + ∑ j ∈ Finset.univ.erase i, g1 / n := by
          gcongr with j hj
          have hji : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          have := hkac.2 i j hji
          rw [Finset.sum_filter] at this
          calc ∑ Z, (if j ∈ Z then (if i ∈ Z then nh Z else 0) else 0)
              = ∑ Z, (if i ∈ Z ∧ j ∈ Z then opNorm (h Z) else 0) := by
                refine Finset.sum_congr rfl (fun Z _ => ?_)
                by_cases h1 : i ∈ Z <;> by_cases h2 : j ∈ Z <;> simp [h1, h2, hnh, opNorm_eq]
            _ ≤ g1 / n := this
      _ ≤ g0 + g1 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          have : ((n - 1 : ℕ) : ℝ) * (g1 / n) ≤ g1 := by
            rw [Nat.cast_sub (by omega), ← mul_div_assoc, div_le_iff₀ hnR]
            push_cast
            nlinarith
          linarith
  have hC2 : ∀ S : Finset (Fin n),
      ∑ Z, (if (Z ∩ S).Nonempty then nh Z else 0) ≤ S.card * (g0 + g1) := by
    intro S
    calc _ ≤ ∑ i ∈ S, ∑ Z, (if i ∈ Z then nh Z else 0) := union_bound nh hnh0 S
      _ ≤ ∑ i ∈ S, (g0 + g1) := Finset.sum_le_sum (fun i _ => hhrow i)
      _ = S.card * (g0 + g1) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hC3 : ∑ Z', na Z' * Z'.card ≤ kA * L.card := by
    calc ∑ Z', na Z' * Z'.card
        ≤ ∑ Z', (kA : ℝ) * (if (Z' ∩ L).Nonempty then na Z' else 0) := by
          refine Finset.sum_le_sum (fun Z' _ => ?_)
          by_cases ha : a Z' = 0
          · simp [hna, ha]
          · obtain ⟨hZL, hcard⟩ := hsa Z' ha
            by_cases hne : Z'.Nonempty
            · have hne' : (Z' ∩ L).Nonempty := by
                rw [Finset.inter_eq_left.mpr hZL]; exact hne
              rw [if_pos hne']
              have : (Z'.card : ℝ) ≤ kA := by exact_mod_cast hcard
              nlinarith [hna0 Z']
            · rw [Finset.not_nonempty_iff_eq_empty] at hne
              subst hne
              simp
      _ = (kA : ℝ) * ∑ Z', (if (Z' ∩ L).Nonempty then na Z' else 0) := by rw [Finset.mul_sum]
      _ ≤ kA * L.card := by
          gcongr
          exact hC1 L
  -- the triple sum
  have hinner : ∀ Z Z', ∑ Z'', T Z'' Z Z' ≤
      (if (Z ∩ Z').Nonempty then 4 * nh Z * na Z' * ((k : ℝ) + kA) else 0) := by
    intro Z Z'
    by_cases h1 : (Z ∩ Z').Nonempty
    · simp only [hT, if_pos h1]
      have hrw : ∑ Z'', (if (Z'' ∩ (Z ∪ Z')).Nonempty then 4 * na Z'' * nh Z * na Z' else 0) =
          4 * nh Z * na Z' * ∑ Z'', (if (Z'' ∩ (Z ∪ Z')).Nonempty then na Z'' else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun Z'' _ => ?_)
        split_ifs <;> ring
      rw [hrw]
      have hcard : 4 * nh Z * na Z' * ((Z ∪ Z').card : ℝ) ≤ 4 * nh Z * na Z' * ((k : ℝ) + kA) := by
        by_cases hh : h Z = 0
        · simp [hnh, hh]
        · by_cases ha : a Z' = 0
          · simp [hna, ha]
          · have c1 := hsh Z hh
            have c2 := (hsa Z' ha).2
            have c3 := Finset.card_union_le Z Z'
            have : ((Z ∪ Z').card : ℝ) ≤ (k : ℝ) + kA := by exact_mod_cast (by omega)
            have hp : 0 ≤ 4 * nh Z * na Z' := by
              have := hnh0 Z; have := hna0 Z'; positivity
            exact mul_le_mul_of_nonneg_left this hp
      have hp : 0 ≤ 4 * nh Z * na Z' := by
        have := hnh0 Z; have := hna0 Z'; positivity
      calc 4 * nh Z * na Z' * ∑ Z'', (if (Z'' ∩ (Z ∪ Z')).Nonempty then na Z'' else 0)
          ≤ 4 * nh Z * na Z' * ((Z ∪ Z').card : ℝ) := mul_le_mul_of_nonneg_left (hC1 _) hp
        _ ≤ _ := hcard
    · simp [hT, h1]
  have hgg : 0 ≤ g0 + g1 := by linarith
  have hTsum : ∑ Z'', ∑ Z, ∑ Z', T Z'' Z Z' ≤ 4 * kA * (k + kA) * (g0 + g1) * L.card := by
    have hreord : ∑ Z'', ∑ Z, ∑ Z', T Z'' Z Z' = ∑ Z', ∑ Z, ∑ Z'', T Z'' Z Z' := by
      rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl (fun Z _ => Finset.sum_comm)]
      rw [Finset.sum_comm]
    rw [hreord]
    calc ∑ Z', ∑ Z, ∑ Z'', T Z'' Z Z'
        ≤ ∑ Z', ∑ Z, (if (Z ∩ Z').Nonempty then 4 * nh Z * na Z' * ((k : ℝ) + kA) else 0) :=
          Finset.sum_le_sum (fun Z' _ => Finset.sum_le_sum (fun Z _ => hinner Z Z'))
      _ = ∑ Z', 4 * na Z' * ((k : ℝ) + kA) * ∑ Z, (if (Z ∩ Z').Nonempty then nh Z else 0) := by
          refine Finset.sum_congr rfl (fun Z' _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun Z _ => ?_)
          split_ifs <;> ring
      _ ≤ ∑ Z', 4 * na Z' * ((k : ℝ) + kA) * (Z'.card * (g0 + g1)) := by
          refine Finset.sum_le_sum (fun Z' _ => ?_)
          have hp : 0 ≤ 4 * na Z' * ((k : ℝ) + kA) := by have := hna0 Z'; positivity
          exact mul_le_mul_of_nonneg_left (hC2 Z') hp
      _ = 4 * ((k : ℝ) + kA) * (g0 + g1) * ∑ Z', na Z' * Z'.card := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun Z' _ => ?_)
          ring
      _ ≤ 4 * ((k : ℝ) + kA) * (g0 + g1) * (kA * L.card) := by
          have hp : 0 ≤ 4 * ((k : ℝ) + kA) * (g0 + g1) := by positivity
          exact mul_le_mul_of_nonneg_left hC3 hp
      _ = 4 * kA * (k + kA) * (g0 + g1) * L.card := by ring
  have hTzero : k = 0 → ∑ Z'', ∑ Z, ∑ Z', T Z'' Z Z' = 0 := by
    intro hk
    apply Finset.sum_eq_zero; intro Z'' _
    apply Finset.sum_eq_zero; intro Z _
    apply Finset.sum_eq_zero; intro Z' _
    simp only [hT]
    split_ifs with h1 h2
    · obtain ⟨x, hx⟩ := h1
      have hZne : 0 < Z.card := Finset.card_pos.mpr ⟨x, (Finset.mem_inter.mp hx).1⟩
      have : h Z = 0 := (hloc Z).2.2 (by omega)
      simp [hnh, this]
    · rfl
    · rfl
  -- conclusion
  unfold gbar
  have hfinal : ((expect (A * A) Ω).re - (expect A Ω).re ^ 2) * Δ ≤
      (1 / 2) * ∑ Z'', ∑ Z, ∑ Z', T Z'' Z Z' := by
    calc _ ≤ (1 / 2) * (expect (A * (ham h * A - A * ham h) - (ham h * A - A * ham h) * A) Ω).re :=
          hvar
      _ ≤ (1 / 2) * ‖A * (ham h * A - A * ham h) - (ham h * A - A * ham h) * A‖ := by
          gcongr
      _ ≤ (1 / 2) * ∑ Z'', ∑ Z, ∑ Z', T Z'' Z Z' := by gcongr
  rcases Nat.eq_zero_or_pos k with hk | hk
  · rw [hTzero hk, mul_zero] at hfinal
    have : (0 : ℝ) ≤ 18 * (kA : ℝ) ^ 2 * k * (k + kA) * (g0 + g1) * L.card := by positivity
    linarith
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hkA : 2 * (kA : ℝ) ≤ 18 * (kA : ℝ) ^ 2 * k := by
      rcases Nat.eq_zero_or_pos kA with hkA | hkA
      · rw [hkA]; norm_num
      · have : (1 : ℝ) ≤ kA := by exact_mod_cast hkA
        nlinarith
    have hP : 0 ≤ ((k : ℝ) + kA) * (g0 + g1) * L.card := by positivity
    have : (1 / 2) * (4 * kA * (k + kA) * (g0 + g1) * L.card) ≤
        18 * (kA : ℝ) ^ 2 * k * (k + kA) * (g0 + g1) * L.card := by
      have := mul_le_mul_of_nonneg_right hkA hP
      nlinarith
    linarith
