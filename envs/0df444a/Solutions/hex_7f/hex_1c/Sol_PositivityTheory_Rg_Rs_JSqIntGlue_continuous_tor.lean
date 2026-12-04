-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.JSqIntGlue.continuous_tor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:35:01.804857+00:00
-- url     : https://prove2.me/submissions/ee467869-3df0-462f-8f3a-ad3242546557

import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_6f.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_SquareIntegrableCovers_SetLIntegralLeOfCover
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_32.hex_91.Thm_GroundTheory_Automorphic_Reduction_continuous_diagUnits
import Theorems.hex_74.hex_d9.Thm_GroundTheory_Automorphic_Reduction_continuous_posIdele_subtype
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Polynomial
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary
open scoped Pointwise ENNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.JSqIntGlue
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace PositivityTheory.Rg.Rs.JSqIntGlue
theorem _root_.solution : Continuous fun x : Fin n → ℝ => An.tor K x := by
  have hp : Continuous fun r : {r : ℝ // 0 < r} => GroundTheory.Automorphic.Reduction.posIdele (K := K) r.1 r.2 :=
    GroundTheory.Automorphic.Reduction.continuous_posIdele_subtype
  have hq : ∀ i : Fin n, Continuous fun x : Fin n → ℝ =>
      GroundTheory.Automorphic.Reduction.posIdele (K := K) (Real.exp (x i)) (Real.exp_pos _) := fun i =>
    hp.comp (f := fun x : Fin n → ℝ => (⟨Real.exp (x i), Real.exp_pos _⟩ : {r : ℝ // 0 < r}))
      ((Real.continuous_exp.comp (continuous_apply i)).subtype_mk _)
  have hd : Continuous fun x : Fin n → ℝ => GroundTheory.Automorphic.Reduction.diagUnits n
      (fun i => GroundTheory.Automorphic.Reduction.posIdele (K := K) (Real.exp (x i)) (Real.exp_pos _)) :=
    (GroundTheory.Automorphic.Reduction.continuous_diagUnits n).comp (continuous_pi hq)
  exact hd
end PositivityTheory.Rg.Rs.JSqIntGlue
