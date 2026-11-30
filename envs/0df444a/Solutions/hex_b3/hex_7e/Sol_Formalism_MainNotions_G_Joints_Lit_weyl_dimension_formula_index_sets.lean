-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.Lit.weyl_dimension_formula_index_sets
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:54:23.072585+00:00
-- url     : https://prove2.me/submissions/df3624d7-896d-48b1-b8ae-656bab3aae8e

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_01.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_IndexOffRange
import Definitions.hex_b1.hex_ce.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_FinalP
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_FirstTermSizeBound
import Definitions.hex_08.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_JointsLit
import Theorems.hex_75.hex_97.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_Top_stdCountGT
import Theorems.hex_cb.hex_02.Thm_Formalism_L2_G_Model_weylQ
import Theorems.hex_fd.hex_64.Thm_Formalism_MainNotions_G_ColumnFamilies_restStd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.Lit
namespace Formalism.MainNotions.G.Joints.Lit
theorem _root_.solution (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.SelectionLemmas.admB3 D := by
  intro n N mu hdom
  have e : Nat.card {I : ℤ → Finset (Fin n) // IsSt mu I} =
      Nat.card {I : ℤ → Finset (Fin n) // Formalism.InvariantFactorPaths.GelfandTsetlinBases.IsStd (pEnd mu) I} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun I => Formalism.MainNotions.G.ColumnFamilies.restStd n N mu I)
  rw [e, (Formalism.InvariantFactorPaths.GelfandTsetlinBases.Top.stdCountGT n (pEnd mu) hdom).2]
  exact Formalism.L2.G.Model.weylQ n (pEnd mu) hdom
end Formalism.MainNotions.G.Joints.Lit
