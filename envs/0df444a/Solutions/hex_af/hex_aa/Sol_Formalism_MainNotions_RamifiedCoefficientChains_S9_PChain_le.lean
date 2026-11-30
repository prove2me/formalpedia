-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.PChain.le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:20:40.274591+00:00
-- url     : https://prove2.me/submissions/f3e40063-7760-4d7d-8959-64f82caafe60

import Mathlib
import Definitions.hex_86.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeFiniteCohomologyGeneratorBound
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains
variable {O : Type} [CommRing O] {FF : Type} [AddCommGroup FF] [Module O FF]
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9
namespace PChain
theorem _root_.solution {lenO : ℕ∞} {m : ℕ} {c : ℝ} {A B : Submodule O FF} {ng nl : ℕ}
    (h : PChain lenO m c A B ng nl) : B ≤ A := by
  obtain ⟨k, Fl, gen, h0, hk, -, -, -, hs⟩ := h
  have key : ∀ i, i ≤ k → Fl i ≤ Fl 0 := by
    intro i
    induction i with
    | zero => intro _; exact le_rfl
    | succ j ih => intro hj; exact ((hs j (by omega)).1).trans (ih (by omega))
  rw [← hk, ← h0]
  exact key k le_rfl
end PChain
end Formalism.MainNotions.RamifiedCoefficientChains.S9
