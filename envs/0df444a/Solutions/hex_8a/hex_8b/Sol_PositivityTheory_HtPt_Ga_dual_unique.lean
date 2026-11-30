-- Prove2me | solution 1 for PositivityTheory.HtPt.Ga.dual_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:46:31.697128+00:00
-- url     : https://prove2.me/submissions/166e779e-4f4b-485b-90b4-e5e15520c7b2

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_9b.hex_25.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GaGram
import Definitions.hex_17.hex_d6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GaSurj
import Definitions.hex_ac.hex_79.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_DualUnique
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ga
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] {N : ℕ}
namespace PositivityTheory.HtPt.Ga
theorem _root_.solution (t : A) (G H Z : Matrix (Fin N) (Fin N) A) (h : G * H = 1 + t • Z)
    (a a' r : Fin N → A) (ha : ∀ j, ∃ z, ∑ l, a l * G l j = r j + t * z)
    (ha' : ∀ j, ∃ z, ∑ l, a' l * G l j = r j + t * z) : ∃ x : Fin N → A, a = a' + t • x := by
  choose z hz using ha
  choose z' hz' using ha'
  have h1 : Matrix.vecMul (a - a') G = t • (z - z') := by
    ext j
    rw [Matrix.sub_vecMul]
    change ∑ l, a l * G l j - ∑ l, a' l * G l j = t * (z j - z' j)
    rw [hz, hz']
    ring
  have h2 := congrArg (fun v => Matrix.vecMul v H) h1
  simp only [Matrix.vecMul_vecMul, h, Matrix.vecMul_add, Matrix.vecMul_one, Matrix.vecMul_smul,
    Matrix.smul_vecMul] at h2
  refine ⟨Matrix.vecMul (z - z') H - Matrix.vecMul (a - a') Z, ?_⟩
  rw [smul_sub, ← h2]
  abel
end PositivityTheory.HtPt.Ga
