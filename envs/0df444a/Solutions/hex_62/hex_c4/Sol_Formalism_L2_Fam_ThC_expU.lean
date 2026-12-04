-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.expU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:11:44.947093+00:00
-- url     : https://prove2.me/submissions/39691e1c-3a22-499c-961a-35212771969d

import Definitions.hex_ce.hex_ff.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCW
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b0.hex_65.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCI
import Theorems.hex_8a.hex_cc.Thm_Formalism_L2_Fam_ThC_allSome_fam
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.Fam.ThC
theorem _root_.solution (D : D7) : ExpU D := by
  classical
  rintro χ τ a b ⟨n, hn, e⟩ ⟨m, hm, e'⟩
  by_contra hab
  have hk : n - m ≠ 0 := by
    intro h
    apply hab
    have : (n : ℚ) = m := by exact_mod_cast sub_eq_zero.1 h
    linarith
  let u : ℂ := Complex.exp (((Real.pi / ((n - m : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I)
  have hu : u ≠ 0 := Complex.exp_ne_zero _
  have hn1 : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  let x := mkU (D := D) (fun τ' => if τ' = τ then u else 1) (fun τ' => by split_ifs; exacts [hu, one_ne_zero])
  have h1 : finPart D (x : AE D) = 1 := finPart_mkAE _ _
  have h2 : ∀ τ', τ' ≠ τ → th0 D τ' (infPart D (x : AE D)) = 1 := fun τ' h => (cmpAt_mkAE _ _ τ').trans (if_neg h)
  have h3 : th0 D τ (infPart D (x : AE D)) = u := (cmpAt_mkAE _ _ τ).trans (if_pos rfl)
  have a1 := allSome_fam.1 e x h1 h2
  have a2 := allSome_fam.1 e' x h1 h2
  rw [a1, h3, hn1, Complex.ofReal_one, div_one] at a2
  have a3 : u ^ (n - m) = 1 := by rw [zpow_sub₀ hu, a2, div_self (zpow_ne_zero _ hu)]
  have a4 : u ^ (n - m) = -1 := by
    rw [← Complex.exp_int_mul, ← Complex.exp_pi_mul_I]
    congr 1
    have : ((n - m : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 hk
    rw [Complex.ofReal_div, Complex.ofReal_intCast]
    field_simp
  rw [a3] at a4
  norm_num at a4
end Formalism.L2.Fam.ThC
