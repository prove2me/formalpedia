-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Bump.trace_mixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:43:27.526243+00:00
-- url     : https://prove2.me/submissions/79eed291-3935-4df6-abdd-b001f14183be

import Definitions.hex_dd.hex_68.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_ArchSlice
import Definitions.hex_6e.hex_72.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_DictHaar
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_29.hex_83.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_TracePiReal
import Theorems.hex_53.hex_26.Thm_PositivityTheory_ThKG_Loc_Bump_trace_pi_real
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Bump
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKG.Loc.Cone
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open GlobalTheory.Doubling
open Classical
namespace PositivityTheory.ThKG.Loc.Bump
theorem _root_.solution (h : IsCMExt F E σ) (t : AF F) (r : InfinitePlace F → ℝ)
    (hr : ∀ w, InfinitePlace.Completion.extensionEmbedding w (t.1 w) = r w) :
    Algebra.trace ℝ (mixedEmbedding.mixedSpace F) (evI F t) = ∑ w, r w := by
  have := h.1
  haveI : IsEmpty {w : InfinitePlace F // w.IsComplex} :=
    ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 w.2 (IsTotallyReal.isReal w.1)⟩
  rw [Algebra.trace_prod_apply, Subsingleton.elim (evI F t).2 0, map_zero, add_zero, trace_pi_real,
    ← (Equiv.subtypeUnivEquiv fun w : InfinitePlace F => IsTotallyReal.isReal w).sum_comp]
  refine Finset.sum_congr rfl fun w _ => ?_
  have := (InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply w.2 (t.1 w)).trans (hr w)
  exact_mod_cast this
end PositivityTheory.ThKG.Loc.Bump
