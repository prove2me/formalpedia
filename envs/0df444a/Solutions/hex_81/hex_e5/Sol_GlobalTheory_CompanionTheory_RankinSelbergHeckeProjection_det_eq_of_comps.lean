-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection.det_eq_of_comps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:18:50.444722+00:00
-- url     : https://prove2.me/submissions/ade26e72-af8b-44b2-9543-d37eb8b1c505

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_9f.hex_7c.Def_GroundTheory_AutomorphicForms_GL2_ExistsEqPowMulOfValuationLe
import Definitions.hex_b7.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeProjectionEigenform
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection
open GroundTheory.Automorphic.Reduction
namespace GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection
theorem _root_.solution {h h' : G2}
    (hf : ∀ v : Pl, GeneralLinearGroup.det (finAt v h) = GeneralLinearGroup.det (finAt v h'))
    (hi : ∀ w, GeneralLinearGroup.det (infAt w h) = GeneralLinearGroup.det (infAt w h')) :
    GeneralLinearGroup.det h = GeneralLinearGroup.det h' := by
  have e1 : ∀ (v : Pl) (g : G2), ((GeneralLinearGroup.det g : (𝔸[ℚ])ˣ) : 𝔸[ℚ]).2 v =
      ((GeneralLinearGroup.det (finAt v g) : (Qv v)ˣ) : Qv v) := fun v g =>
    RingHom.map_det (finEval v) (g : Matrix (Fin 2) (Fin 2) 𝔸[ℚ])
  have e2 : ∀ (w : InfinitePlace ℚ) (g : G2), ((GeneralLinearGroup.det g : (𝔸[ℚ])ˣ) : 𝔸[ℚ]).1 w =
      ((GeneralLinearGroup.det (infAt w g) : (w.Completion)ˣ) : w.Completion) := fun w g =>
    RingHom.map_det (infEval w) (g : Matrix (Fin 2) (Fin 2) 𝔸[ℚ])
  apply Units.ext
  refine Prod.ext (funext fun w => ?_) (Subtype.ext (funext fun v => ?_))
  · rw [e2, e2, hi]
  · exact (e1 v h).trans ((congrArg _ (hf v)).trans (e1 v h').symm)
end GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection
