-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Desc.Piece.TrI.continuousSMul_actO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:23:38.995354+00:00
-- url     : https://prove2.me/submissions/a59a5f35-7d30-4ced-a691-b5c7b46db17c

import Definitions.hex_37.hex_94.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_DoubleTransferAlt
import Definitions.hex_31.hex_01.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_IsClosedRank
import Definitions.hex_24.hex_75.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVanishing_Pieces
import Definitions.hex_f4.hex_eb.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_IsPretransitiveActO
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_68.hex_fb.Thm_PositivityTheory_RgUd_T_Desc_SLF_continuous_cj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Piece PositivityTheory.RgUd.TP.Desc.Piece.TrI
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.TP.Desc.Piece.Tr
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {N : ℕ}
namespace PositivityTheory.RgUd.TP.Desc.Piece.TrI
theorem _root_.solution {r : ℕ} (b : Fin r → Matrix (Fin N) (Fin N) k) :
    @ContinuousSMul (GL (Fin N) k) (Orb b) (actO b).toSMul _ _ := by
  letI := actO b
  refine ⟨?_⟩
  show Continuous (fun p : GL (Fin N) k × Orb b => (⟨fun i => cj p.1 (p.2.1 i), cj_mem_orb p.2.2 p.1⟩ : Orb b))
  have hc : ∀ i : Fin r, Continuous (fun p : GL (Fin N) k × Orb b => cj p.1 (p.2.1 i)) := by
    intro i
    have h1 : Continuous (fun p : GL (Fin N) k × Orb b => p.2.1 i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    have h2 : Continuous (fun p : GL (Fin N) k × Orb b => (p.1, p.2.1 i)) := continuous_fst.prodMk h1
    exact (continuous_cj (n := N)).comp h2
  exact Continuous.subtype_mk (continuous_pi hc) _
end PositivityTheory.RgUd.TP.Desc.Piece.TrI
