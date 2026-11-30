-- Prove2me | solution 1 for PositivityTheory.HtPt.Famproj.nonempty_equiv_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:14:53.988238+00:00
-- url     : https://prove2.me/submissions/170e4205-50c6-418a-88bf-d6d3f236dd42

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_ba.hex_e4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FamprojAlg
import Theorems.hex_6c.hex_01.Thm_PositivityTheory_HtPt_Famproj_eigProj_dual
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul


section
noncomputable section
namespace PositivityTheory.HtPt.Famproj
open NumberField GlobalTheory.CompanionTheory.Ar.HT
section Sub
variable {A Ω V : Type} [CommRing A] [Field Ω] [Algebra A Ω] [AddCommGroup V] [Module Ω V] [Module A V]
  [IsScalarTower A Ω V]
end Sub
section Chart
variable {A Ω : Type} [CommRing A] [Field Ω] [Algebra A Ω] {E : Type} [Field E] [NumberField E]
  {c : E ≃+* E} {p R N : ℕ} {V : Type} [AddCommGroup V] [Module Ω V] [Module A V] [IsScalarTower A Ω V]
  (D : HTChart A Ω c p R N V)
private theorem integralBasis_repr_eq_trace_mul_dualInt (z : E) (k : Module.Free.ChooseBasisIndex ℤ (𝓞 E)) :
    (integralBasis E).repr z k = Algebra.trace ℚ E (z * dualInt E k) := by
  classical
  have hd : ∀ i, Algebra.trace ℚ E (integralBasis E i * dualInt E k) = if i = k then 1 else 0 := by
    intro i
    have := (Algebra.traceForm ℚ E).apply_dualBasis_right (traceForm_nondegenerate ℚ E)
      (Algebra.traceForm_isSymm ℚ) (integralBasis E) i k
    simpa [dualInt, Algebra.traceForm_apply] using this
  conv_rhs => rw [← (integralBasis E).sum_repr z]
  rw [Finset.sum_mul, map_sum]
  simp only [smul_mul_assoc, map_smul, hd, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
private theorem sum_dualInt_mul_integralBasis_eq_one : ∑ k, dualInt E k * integralBasis E k = 1 := by
  classical
  have key : ∀ y : E, Algebra.traceForm ℚ E (∑ k, dualInt E k * integralBasis E k - 1) y = 0 := by
    intro y
    rw [Algebra.traceForm_apply, sub_mul, one_mul, map_sub, Finset.sum_mul, map_sum,
      Algebra.trace_eq_matrix_trace (integralBasis E) y, Matrix.trace, sub_eq_zero]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, integralBasis_repr_eq_trace_mul_dualInt]
    congr 1
    ring
  exact sub_eq_zero.mp ((traceForm_nondegenerate ℚ E).1 _ key)
private theorem coe_mul_dualInt_eq_sum (a : 𝓞 E) (j : Module.Free.ChooseBasisIndex ℤ (𝓞 E)) :
    (a : E) * dualInt E j = ∑ l, ((RingOfIntegers.basis E).repr (a * RingOfIntegers.basis E l) j : E) *
      dualInt E l := by
  classical
  set db := (Algebra.traceForm ℚ E).dualBasis (traceForm_nondegenerate ℚ E) (integralBasis E)
  have hdb : ∀ l, dualInt E l = db l := fun l => rfl
  conv_lhs => rw [← db.sum_repr ((a : E) * dualInt E j)]
  apply Finset.sum_congr rfl
  intro l _
  rw [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply, ← hdb]
  have ht : Algebra.trace ℚ E ((a : E) * dualInt E j * integralBasis E l) =
      ((RingOfIntegers.basis E).repr (a * RingOfIntegers.basis E l) j : ℚ) := by
    rw [show (a : E) * dualInt E j * integralBasis E l = ((a : E) * integralBasis E l) * dualInt E j by ring,
      ← integralBasis_repr_eq_trace_mul_dualInt, integralBasis_apply, show (a : E) = algebraMap (𝓞 E) E a from rfl, ← map_mul,
      integralBasis_repr_apply]
    simp
  rw [ht, Algebra.smul_def]
  simp
private theorem rho_mul_eigProj' {K L : Type} [Field K] [AddCommGroup L] [Module K L]
    (ρ : 𝓞 E →+* Module.End K L) (σ : E →+* K) (a : 𝓞 E) :
    ρ a * eigProj ρ σ = σ (a : E) • eigProj ρ σ := by
  classical
  calc ρ a * eigProj ρ σ = ∑ l, σ (dualInt E l) • ρ (a * RingOfIntegers.basis E l) := by
        unfold eigProj
        rw [Finset.mul_sum]
        simp only [mul_smul_comm, map_mul]
    _ = ∑ l, σ (dualInt E l) • ∑ j, ((RingOfIntegers.basis E).repr (a * RingOfIntegers.basis E l) j : K) •
          ρ (RingOfIntegers.basis E j) := by
        apply Finset.sum_congr rfl
        intro l _
        conv_lhs => rw [← (RingOfIntegers.basis E).sum_repr (a * RingOfIntegers.basis E l)]
        simp only [map_sum, map_zsmul, Int.cast_smul_eq_zsmul]
    _ = ∑ j, (∑ l, ((RingOfIntegers.basis E).repr (a * RingOfIntegers.basis E l) j : K) * σ (dualInt E l)) •
          ρ (RingOfIntegers.basis E j) := by
        simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro l _
        rw [mul_comm]
    _ = ∑ j, (σ (a : E) * σ (dualInt E j)) • ρ (RingOfIntegers.basis E j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← map_mul, coe_mul_dualInt_eq_sum, map_sum]
        simp only [map_mul, map_intCast]
    _ = σ (a : E) • eigProj ρ σ := by
        unfold eigProj
        rw [Finset.smul_sum]
        simp only [smul_smul]
private theorem eigProj_eq_self_of_eigenvector {K L : Type} [Field K] [AddCommGroup L] [Module K L]
    (ρ : 𝓞 E →+* Module.End K L) (σ : E →+* K) (x : L) (hx : ∀ a : 𝓞 E, ρ a x = σ (a : E) • x) :
    eigProj ρ σ x = x := by
  classical
  unfold eigProj
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, hx, smul_smul]
  rw [← Finset.sum_smul]
  have h1 : ∑ k, σ (dualInt E k) * σ ((RingOfIntegers.basis E k : 𝓞 E) : E) = 1 := by
    rw [← map_one σ, ← sum_dualInt_mul_integralBasis_eq_one, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [integralBasis_apply, map_mul]
  rw [h1, one_smul]
end Chart
end PositivityTheory.HtPt.Famproj
end
end

set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Famproj
open NumberField GlobalTheory.CompanionTheory.Ar.HT
namespace PositivityTheory.HtPt.Famproj
theorem _root_.solution {A Ω L : Type} [CommRing A] [Field Ω] [Algebra A Ω] [AddCommGroup L] [Module Ω L]
    {E : Type} [Field E] [NumberField E] (ρ : 𝓞 E →+* Module.End Ω L) (ρ' : 𝓞 E →+* Module.End Ω (Module.Dual Ω L))
    (h : ∀ a w, ρ' a w = w ∘ₗ ρ a) (σ : E →+* Ω) (X : Submodule A (Module.Dual Ω L)) (W : Submodule Ω L)
    (hW : W = eigSp ρ σ) :
    Nonempty (eigQuot ρ' σ X ≃ₗ[A] X.map (W.dualRestrict.restrictScalars A)) := by
  classical
  unfold eigQuot
  set F := (eigProj ρ' σ).restrictScalars A with hF
  set G := W.dualRestrict.restrictScalars A with hG
  have hker : ∀ w : Module.Dual Ω L, F w = 0 ↔ G w = 0 := by
    intro w
    constructor
    · intro hw
      ext ⟨x, hx⟩
      have hxW : ∀ a : 𝓞 E, ρ a x = σ (a : E) • x := by
        intro a
        rw [hW] at hx
        have := (Submodule.mem_iInf _).mp hx a
        rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at this
        simpa using this
      have h1 := congrArg (fun f : Module.Dual Ω L => f x) hw
      simp only [hF, LinearMap.restrictScalars_apply, eigProj_dual ρ ρ' h σ w x, eigProj_eq_self_of_eigenvector ρ σ x hxW,
        LinearMap.zero_apply] at h1
      simpa [hG, Submodule.dualRestrict_apply] using h1
    · intro hw
      ext e
      simp only [hF, LinearMap.restrictScalars_apply, eigProj_dual ρ ρ' h σ w e, LinearMap.zero_apply]
      have hPe : eigProj ρ σ e ∈ W := by
        rw [hW]
        apply (Submodule.mem_iInf _).mpr
        intro a
        rw [LinearMap.mem_ker, LinearMap.sub_apply, ← Module.End.mul_apply, rho_mul_eigProj']
        simp
      have := congrArg (fun f : Module.Dual Ω W => f ⟨_, hPe⟩) hw
      simpa [hG, Submodule.dualRestrict_apply] using this
  have hk : LinearMap.ker (F.comp X.subtype) = LinearMap.ker (G.comp X.subtype) := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply]
    exact hker x
  have h1 : LinearMap.range (F.comp X.subtype) = X.map F := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have h2 : LinearMap.range (G.comp X.subtype) = X.map G := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  exact ⟨(LinearEquiv.ofEq _ _ h1.symm).trans ((F.comp X.subtype).quotKerEquivRange.symm.trans
    ((Submodule.quotEquivOfEq _ _ hk).trans ((G.comp X.subtype).quotKerEquivRange.trans
      (LinearEquiv.ofEq _ _ h2))))⟩
end PositivityTheory.HtPt.Famproj
