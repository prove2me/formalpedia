-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.PMul.entry_le_of_lg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:26:57.078486+00:00
-- url     : https://prove2.me/submissions/a1df5c03-51d6-40a2-911a-8b45723093c7

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_f7.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_EntryLeOfLg
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH)
open scoped Classical
attribute [local instance] PositivityTheory.Rg.BcB.E.borelH
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.CG.PMul
variable {n : ℕ}
namespace PositivityTheory.Rg.BcB.CG.PMul
theorem _root_.solution {y : G n} {R : ℝ} (h : lg y.val ≤ R) (p q : Fin n) :
    ‖y.val p q‖ ≤ Real.exp R ∧ ‖(y⁻¹ : G n).val p q‖ ≤ Real.exp R := by
  unfold lg at h
  set S := ∑ a, ∑ b, (‖y.val a b‖ ^ 2 + ‖(y.val)⁻¹ a b‖ ^ 2) with hS
  have hS0 : 0 ≤ S := by positivity
  have h1 : 1 + S ≤ Real.exp R := (Real.log_le_iff_le_exp (by linarith)).1 h
  have hterm : ‖y.val p q‖ ^ 2 + ‖(y.val)⁻¹ p q‖ ^ 2 ≤ S := by
    have e1 : ‖y.val p q‖ ^ 2 + ‖(y.val)⁻¹ p q‖ ^ 2 ≤ ∑ b, (‖y.val p b‖ ^ 2 + ‖(y.val)⁻¹ p b‖ ^ 2) :=
      Finset.single_le_sum (f := fun b => ‖y.val p b‖ ^ 2 + ‖(y.val)⁻¹ p b‖ ^ 2) (fun _ _ => by positivity)
        (Finset.mem_univ q)
    have e2 : ∑ b, (‖y.val p b‖ ^ 2 + ‖(y.val)⁻¹ p b‖ ^ 2) ≤ S :=
      Finset.single_le_sum (f := fun a => ∑ b, (‖y.val a b‖ ^ 2 + ‖(y.val)⁻¹ a b‖ ^ 2)) (fun _ _ => by positivity)
        (Finset.mem_univ p)
    linarith
  have hinv : (y⁻¹ : G n).val = (y.val)⁻¹ := Matrix.coe_units_inv y
  rw [hinv]
  have a1 := norm_nonneg (y.val p q)
  have a2 := norm_nonneg ((y.val)⁻¹ p q)
  constructor <;> nlinarith [sq_nonneg (‖y.val p q‖ - 1), sq_nonneg (‖(y.val)⁻¹ p q‖ - 1)]
end PositivityTheory.Rg.BcB.CG.PMul
