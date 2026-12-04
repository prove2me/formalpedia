-- Prove2me | solution 1 for GlobalTheory.Mem.R3.LiftBrg.ActQ.prod_of_mem_or
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:14:34.436655+00:00
-- url     : https://prove2.me/submissions/a888fb3f-d7fa-4311-b937-01450cc623f3

import Mathlib
import Definitions.hex_4a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemParLevOfQ
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_b1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReductionConjFrameEqCastReductionAtLevelPrimeStatement
import Definitions.hex_24.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelCharacterInvMulDiagEmbeddingEqCharDetStatement
import Definitions.hex_86.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpperParahoricCharacterInvEqInvDetBlockStatement
import Definitions.hex_2d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnCharacterComplexEqLevelCharacterStatement
import Definitions.hex_6a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistResidueCharacterComplexEqLevelCharacterStatement
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagLiftTranslationMemTypeLevelCharacter
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.LiftBrg GlobalTheory.Mem.R3.LiftBrg.ActQ
namespace GlobalTheory.Mem.R3.LiftBrg.ActQ
theorem _root_.solution {α β : Type} [CommMonoid β] {A B S : Finset α} (hS : ∀ x, x ∈ S ↔ x ∈ A ∨ x ∈ B)
    (h : Disjoint A B) (f : α → β) : ∏ x ∈ S, f x = (∏ x ∈ A, f x) * ∏ x ∈ B, f x := by
  classical
  rw [← Finset.prod_union h]
  congr 1
  ext x
  rw [hS, Finset.mem_union]
end GlobalTheory.Mem.R3.LiftBrg.ActQ
