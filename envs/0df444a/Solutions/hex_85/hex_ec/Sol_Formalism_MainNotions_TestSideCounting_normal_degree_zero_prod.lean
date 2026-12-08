-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.normal_degree_zero_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T00:52:57.58738+00:00
-- url     : https://prove2.me/submissions/0d865536-89f0-48b5-b8f7-edbbfebbf905

import Definitions.hex_26.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_NormDegUniv
import Definitions.hex_0f.hex_fb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_SubstSPtrue
import Definitions.hex_2d.hex_14.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_NormalDegreeZeroMul
import Theorems.hex_3c.hex_4a.Thm_Formalism_MainNotions_TestSideCounting_normal_degree_zero_one
import Theorems.hex_49.hex_90.Thm_Formalism_MainNotions_TestSideCounting_normal_degree_zero_mul
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.L2.G.Model (Lin)
variable {R : Type} [CommRing R] {n' k : ℕ}
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution {r : ℕ} {α : Type} (s : Finset α) (f : α → MvPolynomial (TV n' k) R)
    (h : ∀ i ∈ s, f i ∈ NDsub R n' k r 0) : ∏ i ∈ s, f i ∈ NDsub R n' k r 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact normal_degree_zero_one r
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact normal_degree_zero_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
end Formalism.MainNotions.TestSideCounting
