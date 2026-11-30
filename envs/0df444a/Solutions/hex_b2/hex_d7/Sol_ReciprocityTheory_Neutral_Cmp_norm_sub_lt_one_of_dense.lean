-- Prove2me | solution 1 for ReciprocityTheory.Neutral.Cmp.norm_sub_lt_one_of_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:21:25.344703+00:00
-- url     : https://prove2.me/submissions/3a459796-2203-4253-b763-b707fd9aaf39

import Definitions.hex_ba.hex_54.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_LocalFieldAutomorphisms_ContinuousGK
import Definitions.hex_d7.hex_81.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_LocalFieldAutomorphisms_Inertia
import Theorems.hex_ed.hex_d1.Thm_ReciprocityTheory_Neutral_Cmp_norm_add_le_max_padic
import Theorems.hex_6f.hex_d7.Thm_ReciprocityTheory_Neutral_Cmp_exists_integral_approx
import Theorems.hex_c1.hex_b3.Thm_ReciprocityTheory_Neutral_Cmp_norm_map_GK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.Neutral ReciprocityTheory.Neutral.Cmp
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] {p : ℕ} [Fact p.Prime]
namespace ReciprocityTheory.Neutral.Cmp
theorem _root_.solution {A : ValuationSubring Ω} {ι : Ω →+* PadicAlgCl p} (h : Compat p A ι) (σ : GK F ι)
    (g : PadicAlgCl p → PadicAlgCl p)
    (hg : ∀ x y : PadicAlgCl p, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖g x - g y‖ ≤ ‖x - y‖)
    (H : ∀ b ∈ A, ‖σ (ι b) - g (ι b)‖ < 1) (x : PadicAlgCl p) (hx : ‖x‖ ≤ 1) :
    ‖σ x - g x‖ < 1 := by
  obtain ⟨b, hb, hxb⟩ := exists_integral_approx F h x hx
  have hyb : ‖ι b‖ ≤ 1 := (h b).1 hb
  have e : σ x - g x = σ (x - ι b) + ((σ (ι b) - g (ι b)) + (g (ι b) - g x)) := by
    rw [map_sub]; ring
  rw [e]
  have h1 : ‖σ (x - ι b)‖ < 1 := by rw [norm_map_GK]; exact hxb
  have h3 : ‖g (ι b) - g x‖ < 1 := by
    refine (hg _ _ hyb hx).trans_lt ?_
    rw [norm_sub_rev]; exact hxb
  refine (norm_add_le_max_padic _ _).trans_lt (max_lt h1 ?_)
  exact (norm_add_le_max_padic _ _).trans_lt (max_lt (H b hb) h3)
end ReciprocityTheory.Neutral.Cmp
