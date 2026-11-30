-- Prove2me | solution 1 for GlobalTheory.PointFlag.flag_sat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:51:30.031698+00:00
-- url     : https://prove2.me/submissions/df30e351-8185-4c19-b345-a5ada62ba2a8

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_e4.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizePropertiesStatement
import Definitions.hex_38.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NearTrivialPointwise
import Definitions.hex_84.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalFlagExistsUniqueSemistable
import Theorems.hex_1e.hex_59.Thm_GlobalTheory_PointFlag_isSat_bot
import Theorems.hex_12.hex_7a.Thm_GlobalTheory_PointFlag_fg_of_le
import Theorems.hex_95.hex_1f.Thm_GlobalTheory_PointFlag_frm_unit
import Theorems.hex_69.hex_36.Thm_GlobalTheory_Count_FrameMajorant_frm_unit
import Theorems.hex_0e.hex_17.Thm_GlobalTheory_T_canonicalLatticeFiltration_size_properties


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.PointFlag
variable (I : AutInst) (x : I.GA)
variable {I x} {a : ℕ} {S : Fin (a + 1) → Submodule (𝓞 I.E) (Fin I.n → I.E)} {τ : Fin a → ℝ}
namespace GlobalTheory.PointFlag
theorem _root_.solution (h : HasFlag I x S τ) (m : Fin (a + 1)) :
    IsSat (Formalism.HermitianLatticesTheory.realize (bas I) (frm I x)) (lamX I x) (S m) := by
  obtain ⟨h0, -, -, -, hi, -⟩ := h
  induction m using Fin.cases with
  | zero => rw [h0]; exact isSat_bot _ _ (frm_unit I x) (fg_of_le I x le_rfl)
  | succ k => rw [(hi k).2.2.1]; exact (GlobalTheory.T.canonicalLatticeFiltration_size_properties I x _ (hi k).1).1
end GlobalTheory.PointFlag
