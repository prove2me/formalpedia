-- Prove2me | solution 2 for GlobalTheory.T.goodPart_levelForm_infinitePlace_eq_classSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T22:22:37.917562+00:00
-- url     : https://prove2.me/submissions/89d6afa0-762a-452c-807d-476387ead6e7

import Mathlib
import Definitions.hex_ec.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodPartLevelFormInfinitePlaceEqClassSum
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_cc.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodPartLevelFormInfinitePlaceEqClassSumStatement
import Theorems.hex_23.hex_73.Thm_GlobalTheory_hv_map_embedding


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Matrix
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type} (B : BlockDat K G Pl0) (ℓ : Lvl K G) (v0 : InfinitePlace K) (s : ℕ), BlockHyp B ℓ v0 s → ∀ v : InfinitePlace K, (B.HV ℓ).map v.embedding = ((Nat.card ℓ.P : ℂ)⁻¹) • (((B.vE ℓ).map v.embedding).conjTranspose * B.S.H.map v.embedding * (B.vE ℓ).map v.embedding) := by
  first | exact @GlobalTheory.hv_map_embedding | exact GlobalTheory.hv_map_embedding | (intros; apply GlobalTheory.hv_map_embedding <;> assumption)
end _root_.GlobalTheory.T
