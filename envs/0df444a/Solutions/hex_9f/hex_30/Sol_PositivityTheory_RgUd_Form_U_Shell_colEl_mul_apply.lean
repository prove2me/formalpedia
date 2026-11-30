-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Shell.colEl_mul_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:21:54.510529+00:00
-- url     : https://prove2.me/submissions/49eecd36-f897-426b-b0db-1ffcc75083ae

import Definitions.hex_e3.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_DerKer
import Definitions.hex_fb.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalizedAbsCharacterization
import Definitions.hex_c6.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_PositiveShells_ContinuousColElVal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Shell
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Form.U.Shell
theorem _root_.solution {m N : ℕ} (h : m + 2 ≤ N) (x : Fin (m + 1) → k) (M : Matrix (Fin N) (Fin N) k) (i j : Fin N) :
    ((colEl k m N h x : Matrix (Fin N) (Fin N) k) * M) i j =
      M i j + if hi : (i : ℕ) ≤ m then x ⟨i, by omega⟩ * M ⟨m + 1, by omega⟩ j else 0 := by
  rw [mul_apply]
  simp_rw [colEl_val, add_mul, Finset.sum_add_distrib]
  have e1 : ∑ l, (1 : Matrix (Fin N) (Fin N) k) i l * M l j = M i j := by rw [← mul_apply, Matrix.one_mul]
  rw [e1]
  congr 1
  by_cases hi : (i : ℕ) ≤ m
  · rw [dif_pos hi, Finset.sum_eq_single ⟨m + 1, by omega⟩]
    · rw [dif_pos ⟨rfl, hi⟩]
    · intro l _ hl
      rw [dif_neg (fun c => hl (Fin.ext c.1)), zero_mul]
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · rw [dif_neg hi]
    exact Finset.sum_eq_zero fun l _ => by rw [dif_neg (fun c => hi c.2), zero_mul]
end PositivityTheory.RgUd.Form.U.Shell
