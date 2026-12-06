-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.pTest_entry_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:50:00.035019+00:00
-- url     : https://prove2.me/submissions/ee3a09b5-2067-4d47-b0bc-09a203e465bd

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_ea.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthContinuousProperSublevel
import Definitions.hex_11.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PTestVeryCuspMulConst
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
open NumberField IsDedekindDomain Matrix MeasureTheory Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH)
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b n : ℕ}
namespace PositivityTheory.Rg.BcB.CG
theorem _root_.solution {y : G n} {R : ℝ} (h : lg y.val ≤ R) (i j : Fin n) :
    ‖y.val i j‖ ^ 2 ≤ Real.exp R ∧ ‖(y⁻¹).val i j‖ ^ 2 ≤ Real.exp R := by
  have hinv : (y⁻¹ : G n).val = y.val⁻¹ := Matrix.coe_units_inv y
  set S : ℝ := 1 + ∑ a, ∑ b, (‖y.val a b‖ ^ 2 + ‖y.val⁻¹ a b‖ ^ 2) with hS
  have h0 : 0 ≤ ∑ a, ∑ b, (‖y.val a b‖ ^ 2 + ‖y.val⁻¹ a b‖ ^ 2) :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by positivity
  have hpos : 0 < S := by rw [hS]; linarith
  have hSR : S ≤ Real.exp R := (Real.log_le_iff_le_exp hpos).1 h
  have h1 : ‖y.val i j‖ ^ 2 + ‖y.val⁻¹ i j‖ ^ 2 ≤ ∑ b, (‖y.val i b‖ ^ 2 + ‖y.val⁻¹ i b‖ ^ 2) :=
    Finset.single_le_sum (f := fun b => ‖y.val i b‖ ^ 2 + ‖y.val⁻¹ i b‖ ^ 2) (fun b _ => by positivity)
      (Finset.mem_univ j)
  have h2 : ∑ b, (‖y.val i b‖ ^ 2 + ‖y.val⁻¹ i b‖ ^ 2) ≤ ∑ a, ∑ b, (‖y.val a b‖ ^ 2 + ‖y.val⁻¹ a b‖ ^ 2) :=
    Finset.single_le_sum (f := fun a => ∑ b, (‖y.val a b‖ ^ 2 + ‖y.val⁻¹ a b‖ ^ 2))
      (fun a _ => Finset.sum_nonneg fun b _ => by positivity) (Finset.mem_univ i)
  rw [hinv]
  constructor <;> nlinarith [sq_nonneg ‖y.val i j‖, sq_nonneg ‖y.val⁻¹ i j‖]
end PositivityTheory.Rg.BcB.CG
