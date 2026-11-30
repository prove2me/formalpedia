-- Prove2me | solution 1 for GroundTheory.Automorphic.Whittaker.eq_one_of_forall_norm_zpow_sub_one_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T00:02:07.507554+00:00
-- url     : https://prove2.me/submissions/7290ca94-e7aa-41d2-96b9-2cc3226fb8d1

import Mathlib
import Definitions.hex_c4.hex_a7.Def_GroundTheory_AutomorphicForms_FiniteBruhat
import Definitions.hex_5e.hex_ed.Def_GroundTheory_AutomorphicForms_Iwasawa
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_d7.hex_d1.Def_GroundTheory_AutomorphicForms_MeasuresModulus
import Definitions.hex_70.hex_4e.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_NormZpow
import Definitions.hex_1d.hex_7b.Def_GroundTheory_AutomorphicForms_WhittakerGroups
import Theorems.hex_1f.hex_36.Thm_P2M_GroundTheory_Variant__N1_eq_one_of_forall_norm_zpow_sub_one_lt_cdf30090e0e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Whittaker
open Matrix DoubleCoset
namespace GroundTheory.Automorphic.Whittaker
theorem _root_.solution {z : ℂ} (h : ∀ m : ℤ, ‖z ^ m - 1‖ < 1) : z = 1 :=
  _root_.GroundTheory.Variant₂.N1.eq_one_of_forall_norm_zpow_sub_one_lt h
end GroundTheory.Automorphic.Whittaker
