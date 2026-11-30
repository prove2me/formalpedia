-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.PChain.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:18:49.197113+00:00
-- url     : https://prove2.me/submissions/11a4a28f-6a2a-438f-9eef-b13838bd9a83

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
theorem _root_.solution {lenO : ℕ∞} {m : ℕ} {c : ℝ} {A B : Submodule O FF} {ng nl ng' nl' : ℕ}
    (h : PChain lenO m c A B ng nl) (h1 : ng ≤ ng') (h2 : nl ≤ nl') : PChain lenO m c A B ng' nl' := by
  obtain ⟨k, Fl, gen, h0, hk, hsub, hg, hl, hs⟩ := h
  exact ⟨k, Fl, gen, h0, hk, hsub, hg.trans h1, hl.trans h2, hs⟩
end PChain
end Formalism.MainNotions.RamifiedCoefficientChains.S9
