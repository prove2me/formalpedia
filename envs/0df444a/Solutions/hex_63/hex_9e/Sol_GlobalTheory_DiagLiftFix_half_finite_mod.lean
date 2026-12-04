-- Prove2me | solution 1 for GlobalTheory.DiagLiftFix.half_finite_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:53:28.393394+00:00
-- url     : https://prove2.me/submissions/80d9197c-04f8-4140-97f3-1cfc4925e325

import Mathlib
import Definitions.hex_04.hex_0e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DiagonalPaddingLift
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepThetaDatumHalfEqSmul
import Definitions.hex_81.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchrodingerIntertwinerSchwartzBruhatIsTheta
import Definitions.hex_4d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemCompletedHomLatticeIffFrameStabiliserAction
import Definitions.hex_5b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrameMatrixMovedHomIntegralReduction
import Definitions.hex_4d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypePlacesLocalDatumBlockTriangularLaw
import Definitions.hex_9c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameHeckeIntegralUnitsEqResidueCharProduct
import Definitions.hex_0d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharTrivialOnIdempotentIntegralUnits
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_e8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PadOneMemSecondBlockTriangular
import Theorems.hex_69.hex_ea.Thm_GlobalTheory_LatFinMod_latO_finite_mod
import Theorems.hex_f9.hex_e0.Thm_GlobalTheory_PlaceModelSum_idem_smul_half


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Lev Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DiagLiftFix
open GlobalTheory.PlaceModel GlobalTheory.PlaceDatum GlobalTheory.SplitHecke
variable {D : D7} {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ}
  {ΛS ΛS' : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT ΛT' : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
namespace GlobalTheory.DiagLiftFix
theorem _root_.solution (hS : ΛS.FG) (hT : ΛT.FG) {a : AE D} (ha : a * a = a) (k : ℕ) (hk : 0 < k) :
    ∃ R : Set (WO S T), R.Finite ∧ ∀ t ∈ (latO S T ΛS ΛT fun _ => True) ⊓ half S T a,
      ∃ r ∈ R, ∃ u ∈ (latO S T ΛS ΛT fun _ => True) ⊓ half S T a, t = r + k • u := by
  obtain ⟨R, hR, hRt⟩ := GlobalTheory.LatFinMod.latO_finite_mod D S T ΛS ΛT hS hT (fun _ => True) k hk
  refine ⟨(fun r => a • r) '' R, hR.image _, fun t ht => ?_⟩
  have ht1 := (AddSubgroup.mem_inf.1 ht).1
  have ht2 : a • t = t := (AddSubgroup.mem_inf.1 ht).2
  obtain ⟨r, hr, u, hu, rfl⟩ := hRt t ht1
  refine ⟨a • r, Set.mem_image_of_mem _ hr, a • u, GlobalTheory.PlaceModelSum.idem_smul_half ha hu, ?_⟩
  rw [← ht2, smul_add, smul_comm a k u]
end GlobalTheory.DiagLiftFix
