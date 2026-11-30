-- Prove2me | solution 1 for PositivityTheory.KReal.harmonic_stable_first_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:43:36.726144+00:00
-- url     : https://prove2.me/submissions/9846f2dd-21ff-4d52-9c90-be520c0598e9

import Definitions.hex_f2.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLie
import Definitions.hex_25.hex_d8.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreHarm
import Theorems.hex_cc.hex_fb.Thm_PositivityTheory_KReal_Harm_mp_comm
import Theorems.hex_35.hex_5a.Thm_PositivityTheory_KReal_Harm_isPC_brk
import Theorems.hex_52.hex_a7.Thm_PositivityTheory_KReal_Harm_homogComponent_comm_first_action
import Theorems.hex_b6.hex_f4.Thm_PositivityTheory_KReal_mem_harm1_iff
import Theorems.hex_20.hex_79.Thm_PositivityTheory_KReal_lie1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
namespace PositivityTheory.KReal
namespace Harm
section MP
variable {σ : Type}
end MP
variable {p q r s : ℕ}
end Harm
open Harm
variable {p q r s : ℕ}
private theorem minusPart_apply_eq_zero_of_commutator {σ : Type} (T A B : Module.End ℂ (MvPolynomial σ ℂ))
    (hT : ∀ e P, homogeneousComponent e (T P) = T (homogeneousComponent e P))
    (h : T * A - A * T = B) {x : MvPolynomial σ ℂ} (hA : minusPart A x = 0) (hB : minusPart B x = 0) :
    minusPart A (T x) = 0 := by
  have h1 := mp_comm T A B hT h x
  rw [hA, hB, map_zero, zero_sub, neg_eq_zero] at h1
  exact h1
end PositivityTheory.KReal
end
end

set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
open Harm
variable {p q r s : ℕ}
namespace PositivityTheory.KReal
theorem _root_.solution : KSt (units (fockAct1 p q r s)) (harm1 p q r s) := by
  unfold KSt units
  intro a b hab x hx
  rw [mem_harm1_iff] at hx ⊢
  intro Z hZ
  exact minusPart_apply_eq_zero_of_commutator _ _ _ (homogComponent_comm_first_action hab) (lie1 p q r s _ _) (hx Z hZ) (hx _ (isPC_brk hab hZ))
end PositivityTheory.KReal
