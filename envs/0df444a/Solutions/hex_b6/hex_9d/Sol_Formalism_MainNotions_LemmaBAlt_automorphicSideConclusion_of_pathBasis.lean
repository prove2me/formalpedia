-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.automorphicSideConclusion_of_pathBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:00:49.834936+00:00
-- url     : https://prove2.me/submissions/0c20e2cb-fab7-4b01-bff0-a7047afbef25

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Theorems.hex_0d.hex_6a.Thm_P2M_Formalism_MainNotions_LemmaBAlt_map_Psi__63d805e8cd9c
import Theorems.hex_41.hex_2c.Thm_Formalism_MainNotions_LemmaBAlt_canonical_Psi_ne_zero_of_path_basis
import Theorems.hex_c0.hex_76.Thm_Formalism_MainNotions_LemmaBAlt_canonical_Psi_linear_independent
import Theorems.hex_96.hex_ad.Thm_Formalism_MainNotions_LemmaBAlt_divided_power_zero_of_gl_action_zero
import Theorems.hex_80.hex_0b.Thm_Formalism_MainNotions_LemmaBAlt_gl_action_canonical_Psi_eq_zero
import Theorems.hex_53.hex_39.Thm_Formalism_MainNotions_LemmaBAlt_weight_of_canonical_Psi_support

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h17 : PathBasisOverRing D) : AutomorphicSideConclusion D := by
  intro p _ O _ _ _ _ N n LL B mu
  refine ⟨?_, canonical_Psi_linear_independent D h17 (FF O) LL B mu⟩
  rintro P rfl
  refine ⟨canonical_Psi_ne_zero_of_path_basis D h17 O P, fun m hm => weight_of_canonical_Psi_support LL P O m hm, ?_⟩
  intro a b hab k hk
  rw [← map_Psi' (Int.castRingHom O)]
  exact divided_power_zero_of_gl_action_zero LL Set.univ a b hab.ne _ (gl_action_canonical_Psi_eq_zero LL P a b hab) O k hk
end Formalism.MainNotions.LemmaBAlt
