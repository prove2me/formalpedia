-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.mahler_decay_products_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:05:10.992031+00:00
-- url     : https://prove2.me/submissions/f04843f6-07e7-498f-aa48-3295bfc37ae6

import Definitions.hex_a9.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PadicGeMulNat
import Definitions.hex_1a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemBoundedDegreeExponentsIff
import Theorems.hex_4a.hex_f9.Thm_Formalism_MainNotions_G_GLWeightTheory_asm_newton
import Theorems.hex_39.hex_b6.Thm_Formalism_MainNotions_G_GLWeightTheory_mem_bounded_degree_exponents_iff
import Theorems.hex_e9.hex_b9.Thm_Formalism_MainNotions_G_GLWeightTheory_asm_q_ge
import Theorems.hex_3d.hex_8d.Thm_Formalism_MainNotions_G_GLWeightTheory_asm_multi
import Theorems.hex_59.hex_d5.Thm_Formalism_MainNotions_G_GLWeightTheory_asm_dec_prod
import Theorems.hex_29.hex_3e.Thm_Formalism_MainNotions_G_GLWeightTheory_asm_clause2
import Theorems.hex_8f.hex_66.Thm_Formalism_MainNotions_G_GLWeightTheory_padicGe_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h1 : ∀ p, p.Prime → HDec p) (h2 : ∀ p, p.Prime → HMul p) : UnitFunctionExpansion D := by
  intro p hp _
  haveI := Fact.mk hp
  refine ⟨fun u hu => ?_, fun N m us var hus c => ?_⟩
  · have hd := h1 p hp u hu
    have ha : ∀ j : ℕ, PadicGe p (mah (unitFn p u) j) ((j : ℝ) / 4) := fun j =>
      padicGe_mono (hd j) (le_of_eq (by ring))
    exact ⟨⟨mah (unitFn p u), asm_newton _, ha⟩,
      fun c => asm_clause2 p (unitFn p u) _ (asm_newton _) ha c⟩
  · let F : Fin N → ℕ → ℚ := fun k n =>
      ∏ i ∈ Finset.univ.filter (fun i => var i = k), unitFn p (us i) n
    have hF : ∀ k, Dec p (1 / 4) 0 (F k) := fun k =>
      asm_dec_prod (h2 p hp) (by norm_num) _ _ fun i _ => h1 p hp (us i) (hus i)
    refine ⟨boundedDegreeExponents (Fin N) c, fun j => ∏ k, mah (F k) (j k), fun j hj =>
      ⟨mem_bounded_degree_exponents_iff.mp hj, padicGe_mono (asm_q_ge F hF j) (by positivity)⟩, fun x => ?_⟩
    have hfib : (∏ i, unitFn p (us i) (x (var i))) = ∏ k, F k (x k) := by
      rw [← Finset.prod_fiberwise Finset.univ var (fun i => unitFn p (us i) (x (var i)))]
      refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]
    rw [hfib]
    exact asm_multi F hF c x
end Formalism.MainNotions.G.GLWeightTheory
