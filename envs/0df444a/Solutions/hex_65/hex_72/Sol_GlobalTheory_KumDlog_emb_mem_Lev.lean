-- Prove2me | solution 1 for GlobalTheory.KumDlog.emb_mem_Lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:31:21.638981+00:00
-- url     : https://prove2.me/submissions/d7f3a316-6ab4-42be-83db-34c99ca61eba

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_f5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntPrimeDivRootOfUnitySubOnePowStatement
import Definitions.hex_bf.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAlmostGaloisCoordinatesStatement
import Definitions.hex_1b.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TraceTowerAlmostDualBasesAdjoinKummerRootStatement
import Definitions.hex_8c.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationModIntegralExtensionPCubeStatement
import Definitions.hex_5e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationModIntegralAlmostDualPSqIsIntStatement
import Definitions.hex_9b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerLevelEmbeddingInjectiveRangeAdjoinRootsStatement
import Definitions.hex_6f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerGaloisFixedEqDivLevelElementsStatement
import Definitions.hex_36.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerLevelAdjoinRootsIntegrallyClosedQuotientStatement
import Definitions.hex_fc.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDlogDerivationsTowerLevelModIntegralStatement
import Definitions.hex_9d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDlogDerivationsGluedTowerLevelsStatement
import Definitions.hex_a5.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KaehlerRelationDerivationModIntegralStatement
import Definitions.hex_80.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerGnExponentsKummerCochainsStatement
import Definitions.hex_77.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCochainEqDlogCombinationFiniteLevel
import Theorems.hex_46.hex_6a.Thm_GlobalTheory_T_towerLevelEmbedding_injective_range_adjoinRoots


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
noncomputable section
open GlobalTheory GlobalTheory.KumDlog
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.KumDlog
theorem _root_.solution {T : Tower p Ω} {n : ℕ} {ι : On p n →ₐ[O0 p] Ω} (hΩ : IsClo p Ω) (hn : 1 ≤ n)
    (hι : IsEmb T n ι) (x : On p n) : ι x ∈ Lev T n := by
  rw [← (GlobalTheory.T.towerLevelEmbedding_injective_range_adjoinRoots p Ω hΩ T n hn ι hι).2]; exact ⟨x, rfl⟩
end GlobalTheory.KumDlog
