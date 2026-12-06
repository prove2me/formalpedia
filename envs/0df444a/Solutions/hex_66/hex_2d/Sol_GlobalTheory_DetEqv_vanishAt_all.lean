-- Prove2me | solution 1 for GlobalTheory.DetEqv.vanishAt_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:27:19.866774+00:00
-- url     : https://prove2.me/submissions/c7e180f9-757a-43bc-807f-f8fe1d9143e4

import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_dd.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantVanishingAtZeroStatement
import Definitions.hex_3e.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantFunctionalLargeRankVanishStatement
import Definitions.hex_db.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilInvariantFunctionalInductionStatement
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitWeilEquivariantFunctionalUniqueStatement
import Definitions.hex_68.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitWeilEquivariantFunctionalBlockStatement
import Definitions.hex_8c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransposeInvLeviEmb
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ad.hex_93.Thm_GlobalTheory_T_determinant_vanishing_at_zero
import Theorems.hex_7b.hex_73.Thm_GlobalTheory_T_invariant_functional_large_rank_vanish
import Theorems.hex_d4.hex_32.Thm_GlobalTheory_T_split_weil_equivariant_functional_unique
import Theorems.hex_66.hex_6d.Thm_GlobalTheory_T_weil_invariant_functional_induction


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL GlobalTheory.SplitWeil
open GlobalTheory GlobalTheory.DetEqv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.DetEqv
theorem _root_.solution : ∀ n : ℕ, VanishAt k n
  | 0 => GlobalTheory.T.determinant_vanishing_at_zero k
  | n + 1 => by
    intro Y _ m hm μ hμ L hL
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact GlobalTheory.T.invariant_functional_large_rank_vanish k n (solution n) Y (m' + 1) hm μ hμ L hL (fun Φ hΦ =>
      GlobalTheory.T.weil_invariant_functional_induction k n Y m' μ L hL (fun Φ' hΦ' =>
        GlobalTheory.T.split_weil_equivariant_functional_unique k n (solution n) Y m' (by omega) μ hμ L hL Φ' hΦ') Φ hΦ)
end GlobalTheory.DetEqv
