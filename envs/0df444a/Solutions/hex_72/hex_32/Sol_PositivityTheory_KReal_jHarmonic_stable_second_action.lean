-- Prove2me | solution 1 for PositivityTheory.KReal.jHarmonic_stable_second_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:45:49.95013+00:00
-- url     : https://prove2.me/submissions/22639adf-b6f7-4ecb-9c74-120752273346

import Definitions.hex_f2.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLie
import Definitions.hex_25.hex_d8.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreHarm
import Theorems.hex_cc.hex_fb.Thm_PositivityTheory_KReal_Harm_mp_comm
import Theorems.hex_c5.hex_3c.Thm_PositivityTheory_KReal_Harm_mp_zero
import Theorems.hex_11.hex_40.Thm_PositivityTheory_KReal_Harm_mp_add_right
import Theorems.hex_02.hex_7e.Thm_PositivityTheory_KReal_Harm_mp_smul_right
import Theorems.hex_35.hex_5a.Thm_PositivityTheory_KReal_Harm_isPC_brk
import Theorems.hex_53.hex_68.Thm_PositivityTheory_KReal_Harm_homogComponent_comm_second_action
import Theorems.hex_cf.hex_84.Thm_PositivityTheory_KReal_fockAct1_fockAct2_commute
import Theorems.hex_79.hex_81.Thm_PositivityTheory_KReal_lie2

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
private theorem minusPart_zero {σ : Type} (A : Module.End ℂ (MvPolynomial σ ℂ)) :
    minusPart A (0 : MvPolynomial σ ℂ) = 0 := by
  simpa using mp_smul_right A 0 0
private theorem mem_jHarm_iff' (g : Pol p q r s) : g ∈ jHarm p q r s ↔
    (∀ Z : Mat p q, IsPC Z → minusPart (fockAct1 p q r s Z) g = 0) ∧
      ∀ Y : Mat r s, IsPC Y → minusPart (fockAct2 p q r s Y) g = 0 := by
  unfold jHarm
  constructor
  · intro hg
    induction hg using Submodule.span_induction with
    | mem x hx => exact ⟨hx.1, hx.2⟩
    | zero => exact ⟨fun Z _ => minusPart_zero _, fun Y _ => minusPart_zero _⟩
    | add x y _ _ hx hy =>
      exact ⟨fun Z hZ => by rw [mp_add_right, hx.1 Z hZ, hy.1 Z hZ, add_zero],
        fun Y hY => by rw [mp_add_right, hx.2 Y hY, hy.2 Y hY, add_zero]⟩
    | smul c x _ hx =>
      exact ⟨fun Z hZ => by rw [mp_smul_right, hx.1 Z hZ, smul_zero],
        fun Y hY => by rw [mp_smul_right, hx.2 Y hY, smul_zero]⟩
  · intro h
    exact Submodule.subset_span ⟨h.1, h.2⟩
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
theorem _root_.solution : KSt (units (fockAct2 p q r s)) (jHarm p q r s) := by
  unfold KSt units
  intro a b hab x hx
  rw [mem_jHarm_iff'] at hx ⊢
  exact ⟨fun Z hZ => minusPart_apply_eq_zero_of_commutator _ _ 0 (homogComponent_comm_second_action hab) (by rw [fockAct1_fockAct2_commute, sub_self]) (hx.1 Z hZ) (mp_zero x),
    fun Y hY => minusPart_apply_eq_zero_of_commutator _ _ _ (homogComponent_comm_second_action hab) (lie2 p q r s _ _) (hx.2 Y hY) (hx.2 _ (isPC_brk hab hY))⟩
end PositivityTheory.KReal
