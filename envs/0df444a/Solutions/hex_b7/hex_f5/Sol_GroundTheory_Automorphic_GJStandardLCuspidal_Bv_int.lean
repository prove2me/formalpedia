-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardLCuspidal.Bv_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:52:31.397264+00:00
-- url     : https://prove2.me/submissions/2777b6b3-3457-4331-a52b-2613cccb746b

import Mathlib
import Definitions.hex_4a.hex_ee.Def_GroundTheory_AutomorphicForms_GL2_GJStandardL
import Definitions.hex_52.hex_48.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRepBasic
import Definitions.hex_f2.hex_d5.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeSatakeRep
import Definitions.hex_d1.hex_0b.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLCuspidalGen
import Theorems.hex_e2.hex_14.Thm_GroundTheory_Automorphic_GJStandardLCuspidal_Iv_int
import Theorems.hex_38.hex_13.Thm_GroundTheory_Global_RayClassGroup_finite
import Definitions.hex_7a.hex_7b.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsSiegel
import Definitions.hex_50.hex_76.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspCompact
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Theorems.hex_ad.hex_dc.Thm_GroundTheory_Automorphic_CuspidalSpectrum_coeFn_cuspToL2
import Theorems.hex_f7.hex_35.Thm_GroundTheory_Automorphic_RightCosetSpace_coeFn_rightTranslate
import Theorems.hex_b6.hex_62.Thm_GroundTheory_Automorphic_RightCosetSpace_measurePreserving_rightMul
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_14.hex_da.Thm_GroundTheory_Global_IdeleClassGroup_mk_surjective
import Definitions.hex_ed.hex_bf.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_NonemptyAdelicDecomposition
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
import Definitions.hex_52.hex_e7.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCusp
import Theorems.hex_c4.hex_95.Thm_GroundTheory_Automorphic_AutomorphicForm_apply_mul_toOne

/- Private copy of GroundTheory.Automorphic.CuspidalSpectrum.coe_cuspRep_apply with its own proof. -/
section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
variable (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.CuspidalSpectrum
private theorem _root_.GroundTheory.Automorphic.CuspidalSpectrum.coe_cuspRep_apply (g : Reduction.normOneGL K n) (v : cuspidalL2 μ) :
    ((cuspRep μ g v : cuspidalL2 μ) : Lp ℂ 2 (quotientMeasure Γ₁ μ)) =
      RightCosetSpace.rightTranslate Γ₁ μ g (v : Lp ℂ 2 (quotientMeasure Γ₁ μ)) := rfl
end GroundTheory.Automorphic.CuspidalSpectrum
end
end

/- Private copy of GroundTheory.Automorphic.CuspidalSpectrum.cuspToL2_rightTranslate with its own proof. -/
section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
variable (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.CuspidalSpectrum
private theorem _root_.GroundTheory.Automorphic.CuspidalSpectrum.cuspToL2_rightTranslate (g : Reduction.normOneGL K n) (φ ψ : cuspForms K n)
    (hψ : (ψ : AdelicGLn.AdelicGL K n → ℂ) =
      Automorphic.rightTranslate (g : AdelicGLn.AdelicGL K n) (φ : AdelicGLn.AdelicGL K n → ℂ)) :
    cuspToL2 μ ψ = cuspRep μ g (cuspToL2 μ φ) := by
  refine Subtype.ext ?_
  rw [coe_cuspRep_apply]
  have h1 := (measurePreserving_rightMul μ g).quasiMeasurePreserving.ae_eq (coeFn_cuspToL2 μ φ)
  have h2 : cuspQuot ψ.2.1.isLeftInvariant =
      fun q => cuspQuot φ.2.1.isLeftInvariant (rightMul Γ₁ g q) := by
    funext q
    obtain ⟨y, rfl⟩ := mk_surjective Γ₁ q
    rw [rightMul_mk, cuspQuot_mk, cuspQuot_mk, hψ]
    rfl
  refine Lp.ext ((coeFn_cuspToL2 μ ψ).trans ?_)
  rw [h2]
  exact h1.symm.trans (coeFn_rightTranslate Γ₁ μ g _).symm
end GroundTheory.Automorphic.CuspidalSpectrum
end
end

/- Private copy of GroundTheory.Automorphic.AutomorphicForm.cuspFormLp_rightTranslate_eq_rep with its own proof. -/
section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.AutomorphicForm
open NumberField MeasureTheory Filter Topology CuspidalSpectrum RightCosetSpace
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
variable {K n}
variable (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.AutomorphicForm
private theorem _root_.GroundTheory.Automorphic.AutomorphicForm.cuspFormLp_rightTranslate_eq_rep {φ ψ : cuspForms K n} (hφ : φ ∈ centralCuspForms K n)
    (g : AdelicGLn.AdelicGL K n)
    (hψ : (ψ : AdelicGLn.AdelicGL K n → ℂ) = Automorphic.rightTranslate g (φ : AdelicGLn.AdelicGL K n → ℂ)) :
    cuspToL2 μ ψ = cuspRep μ (toOne g) (cuspToL2 μ φ) :=
  cuspToL2_rightTranslate μ (toOne g) φ ψ (by
    rw [hψ]
    funext x
    exact (apply_mul_toOne hφ x g).symm)
end GroundTheory.Automorphic.AutomorphicForm
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.HeckeAlgebra
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJStandardLCuspidal
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open AutomorphicForm CuspidalSpectrum AdelicGLn GLnLocal RestrictedTensor
open scoped TensorProduct Classical
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
  (P : CuspidalAutomorphicRepresentation K n) (D : AdelicDecomposition P.toModule)
  (a : D.toDecomposition.W₁) (x : ∀ v, D.finite.W v) (hx : IsRestricted D.finite.ξ x)
  (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.GJStandardLCuspidal
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) (g : GL (Fin n) (v.adicCompletion K)) (y : D.finite.W v) :
    Bv P D a x hx μ v (D.finite.π v g y) = cuspRep μ (toOne (Ev v g)) (Bv P D a x hx μ v y) :=
  cuspFormLp_rightTranslate_eq_rep μ (P.le_central (Iv D a x hx v y).2) (Ev v g)
    (ψ := ((Iv D a x hx v (D.finite.π v g y) : P.carrier) : cuspForms K n)) (by rw [Iv_int]; rfl)
end GroundTheory.Automorphic.GJStandardLCuspidal
