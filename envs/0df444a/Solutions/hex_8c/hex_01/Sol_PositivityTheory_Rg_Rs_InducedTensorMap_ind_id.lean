-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.InducedTensorMap.ind_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:02:06.644119+00:00
-- url     : https://prove2.me/submissions/adf54d3d-4e04-4843-a679-ea596ec8ecf1

import Definitions.hex_76.hex_4f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMapC
import Definitions.hex_3c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEvalSum
import Definitions.hex_8c.hex_21.Def_GroundTheory_PAdicHodge_ACrisBdR
import Definitions.hex_93.hex_42.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMapD
import Theorems.hex_99.hex_67.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_good_id
import Theorems.hex_7a.hex_6b.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_ind_left
import Theorems.hex_d1.hex_14.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_ind_levi
import Theorems.hex_26.hex_cd.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_ext_res
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_aa.hex_b6.Thm_GlobalTheory_DiscSMO_ext_res
import Theorems.hex_d1.hex_4e.Thm_GlobalTheory_WeilDeligne_WD_ind
import Theorems.hex_ab.hex_dd.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_tensOp_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ}
namespace PositivityTheory.Rg.Rs.InducedTensorMap
theorem _root_.solution {U₁ : Submodule ℂ (Sm E r)} {U₂ : Submodule ℂ (Sm E s)} (hU₁ : IsStable U₁) (hU₂ : IsStable U₂)
    {F : GA E (r + s) → ℂ} (hF : IsInd U₁ U₂ F) : ind LinearMap.id LinearMap.id F = F := by
  refine ext_res (ind_left (good_id hU₁ hU₂) hF) hF.1 fun k g => ?_
  rw [ind_levi (good_id hU₁ hU₂) hF, tensOp_id (hF.2 k g)]
end PositivityTheory.Rg.Rs.InducedTensorMap
