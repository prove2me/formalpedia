-- Prove2me | solution 1 for CompanionTheory.RgGu.SRC.StageC.consec_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:42:53.780608+00:00
-- url     : https://prove2.me/submissions/fe39019d-607d-486d-8539-e54b2fb42ab2

import Mathlib
import Definitions.hex_fc.hex_8f.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_SegRepOf
import Definitions.hex_8f.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeCuspidalPairLength
import Definitions.hex_44.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdMapInjective
import Definitions.hex_06.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleAppendEquivStatement
import Definitions.hex_85.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjacentQuotientOfTwoSegment
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_d6.hex_57.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_StageC
import Theorems.hex_ff.hex_7a.Thm_CompanionTheory_RgGu_SRC_StageC_blocks_eq
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult GlobalTheory.Published GlobalTheory.SegmentRepModel CompanionTheory.Pf1.SegRepC
open CompanionTheory CompanionTheory.RgGu CompanionTheory.RgGu.SRC
open CompanionTheory.RgGu.SRC.StageC
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace CompanionTheory.RgGu.SRC.StageC
theorem _root_.solution {d : ℕ} (σ : IrrRep (GL (Fin d) k)) (l : ℕ) (h : ∑ a, (tcl σ l a).1 = l * d) :
    Nonempty ((multiProd (consecBlocks l d) (segTerm σ.ρ l)).Equiv (prodIrr (tcl σ l) h)) := by
  have he : stdBlocks (fun a => (tcl σ l a).1) h = consecBlocks l d := blocks_eq l d h
  unfold prodIrr
  rw [he]
  exact ⟨multiProdEquiv (consecBlocks l d) fun a => IrrGL.equivOf _ _ _⟩
end CompanionTheory.RgGu.SRC.StageC
