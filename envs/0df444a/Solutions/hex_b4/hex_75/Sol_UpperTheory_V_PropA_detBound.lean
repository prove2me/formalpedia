-- Prove2me | solution 1 for UpperTheory.V.PropA.detBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:55:22.730351+00:00
-- url     : https://prove2.me/submissions/ebe085f8-a63a-4fa0-85d0-07f78e87c194

import Mathlib
import Definitions.hex_03.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_CokLenLeOfRangeLe
import Definitions.hex_5d.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_DetFactor
import Definitions.hex_5b.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_PadicUnitsDistanceLeMax
import Definitions.hex_80.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_NormVal
import Definitions.hex_3b.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_DetBound
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_8e.hex_92.Thm_UpperTheory_V_PropA_ball
import Theorems.hex_45.hex_33.Thm_UpperTheory_V_PropA_detFactor
import Theorems.hex_33.hex_99.Thm_UpperTheory_V_PropA_normVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d



set_option autoImplicit false
open UpperTheory.V UpperTheory.V.PropA
namespace UpperTheory.V.PropA
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (u : ℤ_[l]) (c : ℕ), IsLevel l u c → ∀ (j R : ℕ) (S : Matrix (Fin R) (Fin R) ℤ_[l]),
      ∃ s : Fin R → ℤ_[l], ∀ e : ℕ, vl l ((u ^ l ^ j) ^ e • S - 1).det ≤ ∑ i, (((j + c : ℕ) : ℕ∞) + vl l (s i - e)) := by
  intro l _ u c hc j R S
  let φ : ℤ_[l] →+* PadicAlgCl l := (algebraMap ℚ_[l] (PadicAlgCl l)).comp PadicInt.Coe.ringHom
  have hφ : ∀ x, ‖φ x‖ = ‖x‖ := by
    intro x
    show ‖algebraMap ℚ_[l] (PadicAlgCl l) (x : ℚ_[l])‖ = ‖x‖
    rw [← PadicInt.padic_norm_e_of_padicInt]
    exact PadicAlgCl.norm_extends l (x : ℚ_[l])
  obtain ⟨z, hz⟩ := detFactor (PadicAlgCl l) R (S.map φ)
  choose s hs using fun i => ball l u c hc j (z i)
  refine ⟨s, fun e => ?_⟩
  apply normVal l R (j + c) _ (fun i => s i - e)
  set a : ℤ_[l] := (u ^ l ^ j) ^ e with ha
  have hdet : φ (a • S - 1).det = ∏ i, (φ a * z i - 1) := by
    rw [RingHom.map_det, ← hz (φ a)]
    congr 1
    ext p q
    simp [Matrix.sub_apply, Matrix.one_apply, RingHom.mapMatrix_apply]
  rw [← hφ, hdet, norm_prod]
  apply Finset.prod_le_prod
  · intro i _
    positivity
  · intro i _
    exact hs i e
end UpperTheory.V.PropA
