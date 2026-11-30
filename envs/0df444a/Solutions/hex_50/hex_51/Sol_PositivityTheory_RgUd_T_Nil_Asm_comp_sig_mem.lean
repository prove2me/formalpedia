-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Nil.Asm.comp_sig_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:26:47.929556+00:00
-- url     : https://prove2.me/submissions/8132916b-ce66-4c38-9751-5fca175c2de2

import Definitions.hex_fa.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_NilpotentHypotheses_PiZLin
import Definitions.hex_6c.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_NilpotentHypotheses_ContinuousLin
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Asm
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {k}
variable [CharZero k]
namespace PositivityTheory.RgUd.T.Nil.Asm
theorem _root_.solution {n : ℕ} (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (hZ : CR Z) (t : kˣ) {f : Sp k n → ℂ}
    (hf : f ∈ locallyConstantCompactSupport (Sp k n) ℂ ℂ) : f ∘ sig Z t ∈ locallyConstantCompactSupport (Sp k n) ℂ ℂ := by
  obtain ⟨h1, h2⟩ := (show f ∈ locallyConstantCompactSupport (Sp k n) ℂ ℂ ↔
    IsLocallyConstant f ∧ HasCompactSupport f from Iff.rfl).1 hf
  exact (show f ∘ sig Z t ∈ locallyConstantCompactSupport (Sp k n) ℂ ℂ ↔
    IsLocallyConstant (f ∘ sig Z t) ∧ HasCompactSupport (f ∘ sig Z t) from Iff.rfl).2
    ⟨h1.comp_continuous (continuous_sig Z hZ t), h2.comp_homeomorph (sigH Z hZ t)⟩
end PositivityTheory.RgUd.T.Nil.Asm
