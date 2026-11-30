-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.std_cutW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:54:40.619014+00:00
-- url     : https://prove2.me/submissions/5afbb4c6-25f4-410d-9437-474bbf88f0c5

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_4c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_StandardHypothesesOfScaleHyp
import Theorems.hex_12.hex_6a.Thm_Formalism_MainNotions_BridgeLemma_std_uS
import Theorems.hex_3b.hex_2c.Thm_Formalism_MainNotions_BridgeLemma_std_cut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Bridge Formalism.QuantumDeterminants
variable {D : D7} {large₂ : SizeData₂ D} {C' Cl Cg cb Cu cT CT C0 : ℝ}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (H : Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0) (w w' : D.what₂.Word) (τ : D.what₂.Tau) (X : ℝ)
    (hne : uS D w τ ≠ uS D w' τ) (hD4 : 4 ≤ (D.s.Del : ℝ)) (hX : X ≤ (D.s.Del : ℝ) - 4) :
    HasCut (uS D w τ) (uS D w' τ) X := by
  obtain ⟨_, d2, _⟩ := H.2.1
  have hk := D.R.m_add_three_le_k
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have hil := i.isLt
  have h0 : i.val ≠ 0 := by
    intro h
    apply hi
    have e : i = ⟨0, by omega⟩ := Fin.ext h
    unfold uS
    rw [e, D.hcW_first w τ (by omega), D.hcW_first w' τ (by omega)]
  have h1 : i.val ≠ D.R.k - 1 := by
    intro h
    apply hi
    have e : i = ⟨D.R.k - 1, by omega⟩ := Fin.ext h
    unfold uS
    rw [e, D.hcW_last w τ (by omega), D.hcW_last w' τ (by omega)]
  have ei : i.val - 1 + 1 + 1 = i.val + 1 := by omega
  have a := d2 w (i.val - 1 + 1) (by omega) (by omega)
  have b := d2 w' (i.val - 1 + 1) (by omega) (by omega)
  rw [ei] at a b
  rw [std_uS, std_uS] at hi
  refine ⟨_, _, std_cut (uS D w τ) (uS D w' τ) i (vOne D τ (i.val - 1 + 1) - 1 / 2) (D.s.Del : ℝ) ?_ hD4, by linarith⟩
  rw [std_uS, std_uS]
  rcases a with a | a <;> rcases b with b | b
  · exact absurd (by rw [a τ, b τ]) hi
  · exact Or.inl ⟨a τ, b τ⟩
  · exact Or.inr ⟨a τ, b τ⟩
  · exact absurd (by rw [a τ, b τ]) hi
end Formalism.MainNotions.BridgeLemma
