-- Prove2me | solution 1 for GlobalTheory.JumpSets.sz_win
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:14:39.806146+00:00
-- url     : https://prove2.me/submissions/818cc9e4-8004-4bfe-bd58-dd9530136d67

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_cb.hex_61.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JumpSetDistinctOfRealPlaceFacts
import Theorems.hex_33.hex_c3.Thm_GlobalTheory_JumpSets_wj_eq
import Theorems.hex_e0.hex_6b.Thm_P2M_GlobalTheory_JumpSets_w___le_top_3bd70f757a0b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JumpSets
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.AdmissibleParameterJ
variable {D : D7}
namespace GlobalTheory.JumpSets
theorem _root_.solution {L : SizeData₂ D} (hP : AdmPar L) (j : ℕ) (hj1 : 1 ≤ j) (hjm : j ≤ D.R.m) (ρ : D.what₂.Tau) :
    L.sc.w'' D.R.n ≤ ((sz D j ρ : ℚ) : ℝ) ∧ ((sz D j ρ : ℚ) : ℝ) ≤ L.sc.b + L.etaSz + 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  have hw'' : 0 < L.sc.w'' D.R.n := by
    have := L.Sc_pos; have := L.etaSz_pos
    have : (0 : ℝ) ≤ D.R.t := by positivity
    linarith
  rw [← wj_eq]
  by_cases hth : (D.eTau ρ : D.R.GG) ∈ D.host.thickPlaces
  · have := L.win_thick j hj1 hjm ρ hth
    constructor <;> linarith [this.1, this.2]
  by_cases htop : (D.eTau ρ : D.R.GG) ∈ D.host.topPlaces
  · unfold Host.topPlaces at htop
    obtain ⟨t0, ht0, hg⟩ := Finset.mem_image.1 htop
    have hw := L.win_top j hj1 hjm ρ ⟨t0, ht0⟩ hg.symm
    have hb := L.bT_ge ⟨t0, ht0⟩
    have h3' := h3 ⟨t0, ht0⟩
    have := w''_le_top L
    have := L.etaSz_pos
    constructor <;> linarith [hw.1, hw.2]
  · have hthin : D.host.IsThin (D.eTau ρ : D.R.GG) := ⟨(D.eTau ρ).2, htop, hth⟩
    have hw := L.win_thin j hj1 hjm ρ hthin
    have := L.etaSz_pos
    constructor <;> linarith [hw.1, hw.2]
end GlobalTheory.JumpSets
