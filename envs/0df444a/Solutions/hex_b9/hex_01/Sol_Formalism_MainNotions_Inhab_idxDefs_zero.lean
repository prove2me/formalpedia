-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.idxDefs_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:13:43.647052+00:00
-- url     : https://prove2.me/submissions/3a021935-8af5-4bf0-8c7b-4d9fc9b52f3c

import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_1e.hex_40.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraZero
import Definitions.hex_c7.hex_ee.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraKer
import Definitions.hex_f5.hex_71.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraNch
import Definitions.hex_67.hex_87.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraNew
import Theorems.hex_18.hex_f9.Thm_Formalism_BasicNotions_Idx_IjIdx_of_subsingleton
import Theorems.hex_59.hex_9a.Thm_Formalism_BasicNotions_Idx_jwIdx_of_subsingleton


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions NumberField IsDedekindDomain
open scoped TensorProduct
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (D : D7) (X : DivX D) [∀ j, Subsingleton (X.MjH j).V] [∀ μ j, Subsingleton (D.what₂.MtL μ j)]
    (hI : ∀ μ j w, D.what₂.Ij μ j w = 0) (hj : ∀ μ j w, D.what₂.jw μ j w = 0) : IdxDefs D X where
  Ij_def := fun μ j w _ _ => by rw [hI, Idx.IjIdx_of_subsingleton]
  jw_def := fun μ j w _ _ => by rw [hj, Idx.jwIdx_of_subsingleton]
end Formalism.MainNotions.Inhab
