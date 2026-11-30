-- Prove2me | solution 1 for GlobalTheory.Amp.UEmb.eI_ne_mI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:51:42.891265+00:00
-- url     : https://prove2.me/submissions/9c5efd15-b7fd-4656-af5a-2808dadfb58a

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.UEmb
variable {k r : ℕ} (u : Matrix (Fin r) (Fin r) ℂ) (a b : Fin r) (m n : Fin (k + 1))
namespace GlobalTheory.Amp.UEmb
theorem _root_.solution : eI k r a ≠ mI k r m := by
  have ha := a.2
  have va : (eI k r a).val = a.val := rfl
  have vsa : (esI k r a).val = 2 * r + k - a.val := rfl
  have hm := m.2
  have vm : (mI k r m).val = r + m.val := rfl
  intro h
  have h' := congrArg Fin.val h
  rw [va, vm] at h'
  omega
end GlobalTheory.Amp.UEmb
