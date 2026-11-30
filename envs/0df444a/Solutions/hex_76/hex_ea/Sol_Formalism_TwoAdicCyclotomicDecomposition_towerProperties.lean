-- Prove2me | solution 1 for Formalism.TwoAdicCyclotomicDecomposition.towerProperties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T15:00:42.540864+00:00
-- url     : https://prove2.me/submissions/fc94d76f-a842-43ef-9f4b-80b76a3cbbb4

import Definitions.hex_0b.hex_ce.Def_Formalism_TameInertiaTowers_FinalGroup
import Definitions.hex_21.hex_8a.Def_Formalism_TameInertiaTowers_CentralOrderTwo_Galois
import Definitions.hex_34.hex_7c.Def_Formalism_TameInertiaTowers_CentralOrderTwo_ConjEqInvOfPowEqOne
import Definitions.hex_14.hex_8b.Def_Formalism_TameInertiaTowers_CentralOrderTwo_DecompositionSubgroupIndex
import Definitions.hex_e5.hex_e2.Def_Formalism_TameInertiaTowers_CentralOrderTwo_OddEqOneOfSubOneMem
import Definitions.hex_93.hex_66.Def_Formalism_TameInertiaTowers_TowerFieldFoundations
import Theorems.hex_14.hex_f6.Thm_Formalism_TwoAdicCyclotomicDecomposition_tower_field_foundations
import Theorems.hex_5e.hex_fa.Thm_Formalism_TwoAdicCyclotomicDecomposition_centralExtAbelian
import Theorems.hex_a8.hex_e0.Thm_Formalism_TwoAdicCyclotomicDecomposition_coinvLength
import Theorems.hex_9c.hex_17.Thm_Formalism_TwoAdicCyclotomicDecomposition_commGen
import Theorems.hex_13.hex_51.Thm_Formalism_TwoAdicCyclotomicDecomposition_decompModel
import Theorems.hex_ee.hex_e2.Thm_Formalism_TwoAdicCyclotomicDecomposition_gamEModel
import Theorems.hex_8a.hex_9d.Thm_Formalism_TwoAdicCyclotomicDecomposition_gensModel
import Theorems.hex_86.hex_73.Thm_Formalism_TwoAdicCyclotomicDecomposition_genusAbelian
import Theorems.hex_59.hex_5c.Thm_Formalism_TwoAdicCyclotomicDecomposition_genusModel
import Theorems.hex_46.hex_9c.Thm_Formalism_TwoAdicCyclotomicDecomposition_ggModel
import Theorems.hex_6a.hex_c7.Thm_Formalism_TwoAdicCyclotomicDecomposition_gmRank
import Theorems.hex_4d.hex_55.Thm_Formalism_TwoAdicCyclotomicDecomposition_invLength
import Theorems.hex_d4.hex_39.Thm_Formalism_TwoAdicCyclotomicDecomposition_normalOrderTwoCentral
import Theorems.hex_da.hex_fe.Thm_Formalism_TwoAdicCyclotomicDecomposition_pGroupGen
import Theorems.hex_83.hex_57.Thm_Formalism_TwoAdicCyclotomicDecomposition_quotCyclic
import Theorems.hex_cd.hex_21.Thm_Formalism_TwoAdicCyclotomicDecomposition_rankBound
import Theorems.hex_eb.hex_44.Thm_Formalism_TwoAdicCyclotomicDecomposition_twistVal
import Theorems.hex_bf.hex_1d.Thm_Formalism_TwoAdicCyclotomicDecomposition_twoAdicOrder
import Theorems.hex_30.hex_07.Thm_Formalism_TwoAdicCyclotomicDecomposition_twoAdicVal
import Theorems.hex_73.hex_2e.Thm_Formalism_TwoAdicCyclotomicDecomposition_unitsTwoPow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.TwoAdicCyclotomicDecomposition
namespace Formalism.TwoAdicCyclotomicDecomposition
theorem _root_.solution :
    (UnitsTwoPow ∧ QuotCyclic ∧ TwoAdicOrder ∧ TwoAdicVal ∧ DecompModel ∧ GmRank ∧ GensModel ∧
      GamEModel ∧ GGModel ∧ CentralExtAbelian ∧ CommGen ∧ RankBound ∧
      NormalOrderTwoCentral ∧ TwistVal ∧ CoinvLength ∧ PGroupGen ∧ GenusModel ∧ GenusAbelian) ∧
    InvLength ∧
    (LayerExists ∧ LayerGalois ∧ LayerConj ∧ LayerReal ∧ LayerDecompTwo ∧ LayerInertiaTwo ∧
      LayerEFGTwo ∧ LayerInertiaTame ∧ LayerFrob) :=
  ⟨⟨unitsTwoPow, quotCyclic, twoAdicOrder, twoAdicVal, decompModel, gmRank, gensModel, gamEModel,
      ggModel, centralExtAbelian, commGen, rankBound,
      normalOrderTwoCentral, twistVal, coinvLength, pGroupGen, genusModel, genusAbelian⟩,
    invLength, tower_field_foundations⟩
end Formalism.TwoAdicCyclotomicDecomposition
