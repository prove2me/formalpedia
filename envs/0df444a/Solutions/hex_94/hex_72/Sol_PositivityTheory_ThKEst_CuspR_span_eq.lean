-- Prove2me | solution 1 for PositivityTheory.ThKEst.CuspR.span_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:06:41.034482+00:00
-- url     : https://prove2.me/submissions/e28fdb7a-0fa0-444b-b871-d37fcc24599d

import Definitions.hex_1b.hex_47.Def_Development_WeilBound_ThetaLifts_FrameEstimates_TowerRallisLemma
import Definitions.hex_85.hex_45.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LatMeas
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
import Definitions.hex_eb.hex_b5.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CuspRapidOf
import Theorems.hex_fa.hex_14.Thm_PositivityTheory_ThKEst_CuspR_incV_mulVec
import Theorems.hex_55.hex_2b.Thm_PositivityTheory_ThKEst_CuspR_mem_cols
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.SiegelSet GlobalTheory.Orb Matrix
open Formalism.UG (cT)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n r : ℕ} {J : Matrix (Fin n) (Fin n) E}
open PositivityTheory.ThKEst.CuspR
open LatticeQuotientMeasure
omit [NumberField E]
namespace PositivityTheory.ThKEst.CuspR
theorem _root_.solution (C : Matrix (Fin n) (Fin r) E) (x : Fin n → AE F E) :
    x ∈ Submodule.span (AE F E) (incV F '' (Submodule.span E (Set.range Cᵀ) : Set (Fin n → E))) ↔
      ∃ a, x = adMat F C *ᵥ a := by
  have e : Submodule.span (AE F E) (incV F '' (Submodule.span E (Set.range Cᵀ) : Set (Fin n → E))) =
      LinearMap.range (adMat F C).mulVecLin := by
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨a, rfl⟩ := mem_cols hu
      exact ⟨incV F a, (incV_mulVec C a).symm⟩
    · rw [Matrix.range_mulVecLin]
      refine Submodule.span_mono ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨Cᵀ i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
  rw [e]
  exact ⟨fun ⟨a, ha⟩ => ⟨a, ha.symm⟩, fun ⟨a, ha⟩ => ⟨a, ha.symm⟩⟩
end PositivityTheory.ThKEst.CuspR
