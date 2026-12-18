-- Prove2me | solution 1 for SuperaddPerm.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:45:10.256168+00:00
-- url     : https://prove2.me/submissions/4531f36c-e457-4ac4-83d1-21b1bffe8181

import Mathlib
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics

set_option autoImplicit false
set_option linter.unusedSectionVars false

open SuperaddPerm
open Matrix
open scoped ComplexOrder

namespace L41Proof

section State

variable {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜] [Nontrivial 𝒜]

/-- The top of the real spectrum. -/
noncomputable def lmax (x : 𝒜) : ℝ := sSup (spectrum ℝ x)

lemma spec_bdd (x : 𝒜) : BddAbove (spectrum ℝ x) := by
  refine ⟨‖x‖, fun t ht => ?_⟩
  have h := spectrum.norm_le_norm_of_mem (spectrum.algebraMap_mem ℂ ht)
  have e : ‖algebraMap ℝ ℂ t‖ = |t| := by simp
  rw [e] at h
  exact le_trans (le_abs_self t) h

lemma spec_nonempty (x : 𝒜) (hx : IsSelfAdjoint x) : (spectrum ℝ x).Nonempty :=
  CFC.spectrum_nonempty ℝ x hx

lemma le_lmax (x : 𝒜) (hx : IsSelfAdjoint x) : x ≤ algebraMap ℝ 𝒜 (lmax x) :=
  (le_algebraMap_iff_spectrum_le hx).mpr (fun _ ht => le_csSup (spec_bdd x) ht)

lemma lmax_le (x : 𝒜) (hx : IsSelfAdjoint x) (r : ℝ) (h : x ≤ algebraMap ℝ 𝒜 r) : lmax x ≤ r :=
  csSup_le (spec_nonempty x hx) ((le_algebraMap_iff_spectrum_le hx).mp h)

lemma lmax_algebraMap (r : ℝ) : lmax (algebraMap ℝ 𝒜 r) = r := by
  unfold lmax
  rw [spectrum.scalar_eq, csSup_singleton]

lemma lmax_smul (x : 𝒜) (hx : IsSelfAdjoint x) (c : ℝ) (hc : 0 ≤ c) : lmax (c • x) = c * lmax x := by
  unfold lmax
  rw [spectrum.smul_eq_smul c x (spec_nonempty x hx), Real.sSup_smul_of_nonneg hc, smul_eq_mul]

/-- The sublinear functional `x ↦ λ_max(Re x)`. -/
noncomputable def Nf (x : 𝒜) : ℝ := lmax ((realPart x : selfAdjoint 𝒜) : 𝒜)

lemma re_sa (x : 𝒜) : IsSelfAdjoint ((realPart x : selfAdjoint 𝒜) : 𝒜) := (realPart x).2

lemma Nf_add (x y : 𝒜) : Nf (x + y) ≤ Nf x + Nf y := by
  unfold Nf
  have h1 := le_lmax _ (re_sa x)
  have h2 := le_lmax _ (re_sa y)
  apply lmax_le _ (re_sa (x + y))
  have e : ((realPart (x + y) : selfAdjoint 𝒜) : 𝒜) =
      ((realPart x : selfAdjoint 𝒜) : 𝒜) + ((realPart y : selfAdjoint 𝒜) : 𝒜) := by
    rw [map_add]; rfl
  rw [e, map_add]
  exact add_le_add h1 h2

lemma Nf_hom (c : ℝ) (hc : 0 < c) (x : 𝒜) : Nf (c • x) = c * Nf x := by
  unfold Nf
  rw [map_smul]
  rw [show (((c • realPart x : selfAdjoint 𝒜)) : 𝒜) = c • ((realPart x : selfAdjoint 𝒜) : 𝒜) from rfl]
  exact lmax_smul _ (re_sa x) c hc.le

lemma Nf_sa (x : 𝒜) (hx : IsSelfAdjoint x) : Nf x = lmax x := by
  unfold Nf
  rw [show ((realPart x : selfAdjoint 𝒜) : 𝒜) = x from by
    have := selfAdjoint.realPart_coe (x := (⟨x, hx⟩ : selfAdjoint 𝒜))
    exact congrArg Subtype.val this]


lemma lmax_zero : lmax (0 : 𝒜) = 0 := by
  have := lmax_algebraMap (𝒜 := 𝒜) 0
  rwa [map_zero] at this

lemma Nf_zero : Nf (0 : 𝒜) = 0 := by
  unfold Nf
  rw [map_zero]
  exact lmax_zero

lemma re_I_smul_sa (x : 𝒜) (hx : IsSelfAdjoint x) :
    ((realPart (Complex.I • x) : selfAdjoint 𝒜) : 𝒜) = 0 := by
  rw [realPart_apply_coe, star_smul, hx.star_eq, Complex.star_def, Complex.conj_I, neg_smul,
    add_neg_cancel, smul_zero]

lemma Nf_I_smul (x : 𝒜) (hx : IsSelfAdjoint x) : Nf (Complex.I • x) = 0 := by
  unfold Nf
  rw [re_I_smul_sa x hx]
  exact lmax_zero

lemma Nf_neg_I_smul (x : 𝒜) (hx : IsSelfAdjoint x) : Nf (-(Complex.I • x)) = 0 := by
  rw [← smul_neg]
  exact Nf_I_smul (-x) hx.neg

lemma g_I_smul (g : 𝒜 →ₗ[ℝ] ℝ) (hg : ∀ x, g x ≤ Nf x) (x : 𝒜) (hx : IsSelfAdjoint x) :
    g (Complex.I • x) = 0 := by
  have h1 := hg (Complex.I • x)
  have h2 := hg (-(Complex.I • x))
  rw [Nf_I_smul x hx] at h1
  rw [Nf_neg_I_smul x hx, map_neg] at h2
  linarith

/-- The complexification `z ↦ g(z) − i g(iz)` of a real functional. -/
noncomputable def cplx (g : 𝒜 →ₗ[ℝ] ℝ) : 𝒜 →ₗ[ℂ] ℂ where
  toFun z := (g z : ℂ) - Complex.I * (g (Complex.I • z) : ℂ)
  map_add' x y := by
    simp only [map_add, smul_add, Complex.ofReal_add]
    ring
  map_smul' c z := by
    have hc : c • z = c.re • z + c.im • (Complex.I • z) := by
      conv_lhs => rw [← Complex.re_add_im c]
      rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
    have hc2 : Complex.I • (c • z) = c.re • (Complex.I • z) - c.im • z := by
      rw [hc, smul_add, smul_comm Complex.I c.re, smul_comm Complex.I c.im, smul_smul,
        Complex.I_mul_I, neg_one_smul, smul_neg, sub_eq_add_neg]
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [hc2, hc, map_add, map_sub, g.map_smul c.re z, g.map_smul c.im (Complex.I • z),
      g.map_smul c.re (Complex.I • z), g.map_smul c.im z, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
    conv_rhs => rw [← Complex.re_add_im c]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring

lemma cplx_apply (g : 𝒜 →ₗ[ℝ] ℝ) (z : 𝒜) :
    cplx g z = (g z : ℂ) - Complex.I * (g (Complex.I • z) : ℂ) := rfl

lemma exists_state (x0 : 𝒜) (hx0 : x0 ≠ 0) (hsa : IsSelfAdjoint x0) :
    ∃ ω : 𝒜 →ₗ[ℂ] ℂ, IsCStarState ω ∧ ω x0 = lmax x0 := by
  obtain ⟨g, hg1, hg2⟩ := exists_extension_of_le_sublinear
    (LinearPMap.mkSpanSingleton (K := ℝ) x0 (lmax x0) hx0) Nf Nf_hom Nf_add (by
      intro v
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp v.2
      have hv : (LinearPMap.mkSpanSingleton (K := ℝ) x0 (lmax x0) hx0) v = c * lmax x0 := by
        have e : v = ⟨c • x0, by rw [hc]; exact v.2⟩ := Subtype.ext hc.symm
        rw [e]
        erw [LinearPMap.mkSpanSingleton'_apply]
        rfl
      rw [hv, ← hc]
      rcases lt_trichotomy c 0 with h | h | h
      · have e1 : c • x0 = (-c) • (-x0) := by rw [smul_neg, neg_smul, neg_neg]
        rw [e1, Nf_hom (-c) (by linarith) (-x0)]
        have hsub := Nf_add x0 (-x0)
        rw [add_neg_cancel, Nf_zero, Nf_sa x0 hsa] at hsub
        nlinarith
      · rw [h, zero_smul, Nf_zero, zero_mul]
      · rw [Nf_hom c h x0, Nf_sa x0 hsa])
  refine ⟨cplx g, ⟨?_, ?_⟩, ?_⟩
  · intro a
    have hx : IsSelfAdjoint (star a * a) := IsSelfAdjoint.star_mul_self a
    have hnn : 0 ≤ star a * a := star_mul_self_nonneg a
    rw [cplx_apply, g_I_smul g hg2 _ hx, Complex.ofReal_zero, mul_zero, sub_zero]
    have h1 := hg2 (-(star a * a))
    rw [Nf_sa _ hx.neg, map_neg] at h1
    have h2 : lmax (-(star a * a)) ≤ 0 := by
      apply lmax_le _ hx.neg
      rw [map_zero]
      exact neg_nonpos.mpr hnn
    have h3 : 0 ≤ g (star a * a) := by linarith
    exact_mod_cast h3
  · rw [cplx_apply, g_I_smul g hg2 _ (IsSelfAdjoint.one 𝒜), Complex.ofReal_zero, mul_zero,
      sub_zero]
    have h1 := hg2 1
    have h2 := hg2 (-1)
    have hl1 : lmax (1 : 𝒜) = 1 := by
      have := lmax_algebraMap (𝒜 := 𝒜) 1
      rwa [map_one] at this
    have hlm1 : lmax (-1 : 𝒜) = -1 := by
      have := lmax_algebraMap (𝒜 := 𝒜) (-1)
      rwa [map_neg, map_one] at this
    rw [Nf_sa _ (IsSelfAdjoint.one 𝒜), hl1] at h1
    rw [Nf_sa _ (IsSelfAdjoint.one 𝒜).neg, map_neg, hlm1] at h2
    have : g 1 = 1 := by linarith
    rw [this, Complex.ofReal_one]
  · rw [cplx_apply, g_I_smul g hg2 _ hsa, Complex.ofReal_zero, mul_zero, sub_zero]
    have := hg1 ⟨x0, Submodule.mem_span_singleton_self x0⟩
    rw [this]
    erw [LinearPMap.mkSpanSingleton_apply]


lemma state_nonneg (ω : 𝒜 →ₗ[ℂ] ℂ) (hω : IsCStarState ω) (y : 𝒜) (hy : 0 ≤ y) : 0 ≤ ω y := by
  rw [StarOrderedRing.nonneg_iff] at hy
  induction hy using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    exact hω.1 s
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add]; exact add_nonneg hx hy

lemma state_algebraMap (ω : 𝒜 →ₗ[ℂ] ℂ) (hω : IsCStarState ω) (r : ℝ) :
    ω (algebraMap ℝ 𝒜 r) = r := by
  rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, map_smul, hω.2, smul_eq_mul, mul_one]

lemma state_le (ω : 𝒜 →ₗ[ℂ] ℂ) (hω : IsCStarState ω) (a : 𝒜) (ha : IsSelfAdjoint a) :
    (ω a).re ≤ lmax a := by
  have h := state_nonneg ω hω _ (sub_nonneg.mpr (le_lmax a ha))
  rw [map_sub, state_algebraMap ω hω] at h
  have := (Complex.nonneg_iff.mp h).1
  simp only [Complex.sub_re, Complex.ofReal_re] at this
  linarith

lemma exists_state_any (a : 𝒜) (ha : IsSelfAdjoint a) :
    ∃ ω : 𝒜 →ₗ[ℂ] ℂ, IsCStarState ω ∧ ω a = lmax a := by
  by_cases h0 : a = 0
  · obtain ⟨ω, hω, _⟩ := exists_state (1 : 𝒜) one_ne_zero (IsSelfAdjoint.one 𝒜)
    refine ⟨ω, hω, ?_⟩
    rw [h0, map_zero, lmax_zero, Complex.ofReal_zero]
  · exact exists_state a h0 ha

end State

section Body

variable {k : ℕ} {𝒜 : Type*} [CStarAlgebra 𝒜] [Nontrivial 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]

lemma ofMatrix_expand (A : Matrix (Fin k) (Fin k) ℂ) :
    CStarMatrix.ofMatrix A = ∑ i, ∑ j, A i j • CStarMatrix.ofMatrix (Matrix.single i j (1 : ℂ)) := by
  change A = ∑ i, ∑ j, A i j • Matrix.single i j (1 : ℂ)
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.smul_single, smul_eq_mul, mul_one]

lemma trace_rho (Γ : CStarMatrix (Fin k) (Fin k) ℂ →ₗ[ℂ] 𝒜) (ω : 𝒜 →ₗ[ℂ] ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (ρ : Matrix (Fin k) (Fin k) ℂ)
    (hρ : ρ = fun i j => ω (Γ (CStarMatrix.ofMatrix (Matrix.single j i 1)))) :
    (A * ρ).trace = ω (Γ (CStarMatrix.ofMatrix A)) := by
  subst hρ
  rw [ofMatrix_expand A, map_sum, map_sum]
  simp only [map_sum, map_smul, smul_eq_mul]
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  rfl


lemma k_pos (Γ : CompletelyPositiveMap (CStarMatrix (Fin k) (Fin k) ℂ) 𝒜)
    (hΓ : Γ.toLinearMap 1 = 1) : 0 < k := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h
    exfalso
    have h1 : (1 : CStarMatrix (Fin 0) (Fin 0) ℂ) = 0 := by
      ext i
      exact Fin.elim0 i
    rw [h1, map_zero] at hΓ
    exact zero_ne_one hΓ
  · exact h

lemma x_bounds (hk : 0 < k) (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsHermitian)
    (hA₁ : opNorm A ≤ 1) :
    CStarMatrix.ofMatrix A ≤ 1 ∧ -1 ≤ CStarMatrix.ofMatrix A := by
  letI : Algebra ℝ (CStarMatrix (Fin k) (Fin k) ℂ) := Algebra.complexToReal
  have hxsa : IsSelfAdjoint (CStarMatrix.ofMatrix A) := by
    rw [CStarMatrix.ofMatrix_eq_ofMatrixStarAlgEquiv]
    exact (Matrix.isHermitian_iff_isSelfAdjoint.mp hA).map _
  have hb : ∀ t ∈ spectrum ℝ (CStarMatrix.ofMatrix A), |t| ≤ 1 := by
    intro t ht
    have h1 : algebraMap ℝ ℂ t ∈ spectrum ℂ (CStarMatrix.ofMatrix A) :=
      spectrum.algebraMap_mem ℂ ht
    have e1 : spectrum ℂ (CStarMatrix.ofMatrix A) = spectrum ℂ A := by
      rw [CStarMatrix.ofMatrix_eq_ofMatrixStarAlgEquiv]
      exact AlgEquiv.spectrum_eq (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin k) (A := ℂ)) A
    have e2 : spectrum ℂ A = spectrum ℂ (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ) A) :=
      (AlgEquiv.spectrum_eq (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ)) A).symm
    rw [e1, e2] at h1
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have h2 := spectrum.norm_le_norm_of_mem h1
    have e3 : ‖algebraMap ℝ ℂ t‖ = |t| := by simp
    rw [e3] at h2
    exact le_trans h2 hA₁
  constructor
  · have := (le_algebraMap_iff_spectrum_le hxsa (r := (1 : ℝ))).mpr
      (fun t ht => le_trans (le_abs_self t) (hb t ht))
    rwa [map_one] at this
  · have := (algebraMap_le_iff_le_spectrum hxsa (r := (-1 : ℝ))).mpr
      (fun t ht => by have := hb t ht; rw [abs_le] at this; exact this.1)
    rwa [map_neg, map_one] at this

/-- **Lemma 4.1**. -/
theorem main (Γ : CompletelyPositiveMap (CStarMatrix (Fin k) (Fin k) ℂ) 𝒜)
    (hΓ : Γ.toLinearMap 1 = 1) (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsHermitian)
    (hA₁ : opNorm A ≤ 1) :
    supportFn (cstarOutputBody Γ.toLinearMap) A =
        sSup (spectrum ℝ (Γ.toLinearMap (CStarMatrix.ofMatrix A))) ∧
      sSup (spectrum ℝ (Γ.toLinearMap (CStarMatrix.ofMatrix A))) =
        ‖(1 : 𝒜) + Γ.toLinearMap (CStarMatrix.ofMatrix A)‖ - 1 := by
  have hk := k_pos Γ hΓ
  obtain ⟨hx1, hxm1⟩ := x_bounds hk A hA hA₁
  set a := Γ.toLinearMap (CStarMatrix.ofMatrix A) with ha_def
  have ha1 : a ≤ 1 := by
    rw [← hΓ]
    exact OrderHomClass.mono Γ hx1
  have ham1 : -1 ≤ a := by
    have h := OrderHomClass.mono Γ hxm1
    have e : Γ (-1) = -1 := by
      rw [map_neg]
      show -Γ.toLinearMap 1 = -1
      rw [hΓ]
    rw [e] at h
    exact h
  have hasa : IsSelfAdjoint a := by
    have h := IsSelfAdjoint.of_nonneg (sub_nonneg.mpr ha1)
    have e : a = 1 - (1 - a) := by abel
    rw [e]
    exact (IsSelfAdjoint.one 𝒜).sub h
  constructor
  · unfold supportFn
    have hG : IsGreatest ((fun ρ => (A * ρ).trace.re) '' cstarOutputBody Γ.toLinearMap) (lmax a) := by
      constructor
      · obtain ⟨ω, hω, hωa⟩ := exists_state_any a hasa
        refine ⟨fun i j => ω (Γ.toLinearMap (CStarMatrix.ofMatrix (Matrix.single j i 1))),
          ⟨ω, hω, rfl⟩, ?_⟩
        simp only
        rw [trace_rho Γ.toLinearMap ω A _ rfl, ← ha_def, hωa, Complex.ofReal_re]
      · rintro _ ⟨ρ, ⟨ω, hω, hρ⟩, rfl⟩
        simp only
        rw [trace_rho Γ.toLinearMap ω A ρ hρ, ← ha_def]
        exact state_le ω hω a hasa
    rw [hG.csSup_eq]
    rfl
  · have hb : 0 ≤ 1 + a := by
      have := add_le_add_left ham1 1
      rw [neg_add_cancel, add_comm] at this
      exact this
    have hbsa : IsSelfAdjoint (1 + a) := IsSelfAdjoint.of_nonneg hb
    have hnorm : lmax (1 + a) = ‖1 + a‖ := by
      apply le_antisymm
      · exact lmax_le _ hbsa _ (IsSelfAdjoint.le_algebraMap_norm_self hbsa)
      · exact le_csSup (spec_bdd _) (CStarAlgebra.norm_mem_spectrum_of_nonneg hb)
    have hshift : lmax (1 + a) = 1 + lmax a := by
      apply le_antisymm
      · apply lmax_le _ hbsa
        rw [map_add, map_one, add_comm (1 : 𝒜), add_comm (1 : 𝒜)]
        exact add_le_add_left (le_lmax a hasa) 1
      · have h := le_lmax (1 + a) hbsa
        have h2 : a ≤ algebraMap ℝ 𝒜 (lmax (1 + a) - 1) := by
          rw [map_sub, map_one]
          have := sub_le_sub_right h 1
          rwa [add_sub_cancel_left] at this
        have := lmax_le a hasa _ h2
        linarith
    show lmax a = ‖1 + a‖ - 1
    rw [← hnorm, hshift]
    ring

end Body

end L41Proof

open L41Proof

/-- **Lemma 4.1** (Lovitz–Wu, arXiv:2608.25961v2, p. 21). -/
theorem solution {k : ℕ} {𝒜 : Type*} [CStarAlgebra 𝒜] [Nontrivial 𝒜] [PartialOrder 𝒜]
    [StarOrderedRing 𝒜]
    (Γ : CompletelyPositiveMap (CStarMatrix (Fin k) (Fin k) ℂ) 𝒜) (hΓ : Γ.toLinearMap 1 = 1)
    (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsHermitian) (hA₁ : opNorm A ≤ 1) :
    supportFn (cstarOutputBody Γ.toLinearMap) A =
        sSup (spectrum ℝ (Γ.toLinearMap (CStarMatrix.ofMatrix A))) ∧
    sSup (spectrum ℝ (Γ.toLinearMap (CStarMatrix.ofMatrix A))) =
        ‖(1 : 𝒜) + Γ.toLinearMap (CStarMatrix.ofMatrix A)‖ - 1 :=
  main Γ hΓ A hA hA₁
