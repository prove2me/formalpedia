-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Ldexb.UnitA.exists_S
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T18:45:53.524328+00:00
-- url     : https://prove2.me/submissions/751cd2cb-b1bd-438f-8980-4cacc507a9f6

import Definitions.hex_e9.hex_db.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameConj
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_c5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationAlgebraMapEqOfInertPlace
import Definitions.hex_0a.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalUnitExistence_ExistsLocUnit
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem
import Theorems.hex_48.hex_14.Thm_GlobalTheory_ThK_Dbl_Frame_ae_locInt
import Theorems.hex_02.hex_0d.Thm_GlobalTheory_ThK_Dbl_Hgt_LocInt_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ldexb PositivityTheory.SiegelWeilFormula.Ldexb.UnitA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.SiegelWeilFormula.Ldexb.UnitA
theorem _root_.solution (ξ : E) : ∃ S : Finset (Pl F), ∀ v ∉ S,
    inclR (Fv F v) ξ ∈ intLoc F E v ∧ inclR (Fv F v) ξ⁻¹ ∈ intLoc F E v := by
  have h := (GlobalTheory.ThK.Dbl.Frame.ae_locInt (F := F) ξ).and (GlobalTheory.ThK.Dbl.Frame.ae_locInt (F := F) ξ⁻¹)
  refine ⟨(Filter.eventually_cofinite.1 h).toFinset, fun v hv => ?_⟩
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hv
  exact ⟨hv.1.mem, hv.2.mem⟩
end PositivityTheory.SiegelWeilFormula.Ldexb.UnitA
