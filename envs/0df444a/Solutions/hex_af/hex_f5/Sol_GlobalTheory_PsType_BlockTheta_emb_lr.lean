-- Prove2me | solution 1 for GlobalTheory.PsType.BlockTheta.emb_lr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:58:17.751672+00:00
-- url     : https://prove2.me/submissions/797d32f8-e95f-4f71-ad80-2d6629403678

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_de.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeadingPrincipalMinorMulModConductorStatement
import Definitions.hex_c6.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeCharacterBlockDiagonal
import Theorems.hex_ae.hex_0b.Thm_GlobalTheory_PsType_BlockTheta_castAdd_eq
import Theorems.hex_87.hex_93.Thm_GlobalTheory_PsType_BlockTheta_natAdd_eq
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_8d.hex_4d.Thm_P2M_GlobalTheory_SmGL_val_emb__6050fcaf31c9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType Matrix
noncomputable section
open GlobalTheory GlobalTheory.PsType GlobalTheory.PsType.BlockTheta
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {r t : ℕ}
namespace GlobalTheory.PsType.BlockTheta
theorem _root_.solution (a : GL (Fin r) k) (b : GL (Fin t) k) (i : Fin r) (j : Fin t) :
    (emb₂ k (stdSum (rfl : r + t = r + t)) (a, b)).val (Fin.castAdd t i) (Fin.natAdd r j) = 0 := by
  rw [castAdd_eq, natAdd_eq]
  exact (congrFun (congrFun (val_emb₂ k (stdSum (rfl : r + t = r + t)) (a, b)) _) _).trans (by simp)
end GlobalTheory.PsType.BlockTheta
