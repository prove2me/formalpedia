-- Prove2me | solution 1 for GlobalTheory.Mem.RowSides.goodForm_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:20:45.548107+00:00
-- url     : https://prove2.me/submissions/5c99a840-7c63-413b-a80e-d830f2fbeae9

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_b8.hex_67.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceCharacterEqReferenceIff
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Definitions.hex_63.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunIffRowSlopeBound
import Definitions.hex_1c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfRangeEq
import Theorems.hex_62.hex_ad.Thm_Formalism_DivisionValues_ValuationLatticeField_mem_valLatF
import Theorems.hex_10.hex_33.Thm_Formalism_L2_DIV_mem_valLatF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField IsDedekindDomain Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Indef Formalism.BasicNotions
open scoped Matrix InnerProductSpace ComplexOrder
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.RowSides
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  (B : BlockDat K G Pl0) (ℓ : Lvl K G)
namespace GlobalTheory.Mem.RowSides
theorem _root_.solution (u : Fin (B.nV ℓ) → K) : goodForm B ℓ u ∈ intForms B.S ↔ u ∈ B.Mt ℓ := by
  show _ ↔ (B.vE ℓ).mulVec u ∈ valLatF B.S.I B.S.Nab
  rw [Formalism.L2.DIV.mem_valLatF]
  rfl
end GlobalTheory.Mem.RowSides
