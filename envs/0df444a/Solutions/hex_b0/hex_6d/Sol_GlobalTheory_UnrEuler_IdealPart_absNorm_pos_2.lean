-- Prove2me | solution 2 for GlobalTheory.UnrEuler.IdealPart.absNorm_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:37:06.3525+00:00
-- url     : https://prove2.me/submissions/9133d6ae-fb35-494f-bba1-994338109b3c

import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_9c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateGroupPointsInjectiveMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors
open Formalism.L2.Host (aboveF)
open GlobalTheory GlobalTheory.UnrEuler GlobalTheory.UnrEuler.IdealPart
namespace GlobalTheory.UnrEuler.IdealPart
theorem _root_.solution {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) :
    (0 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) := by
  have : Ideal.absNorm w.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
  exact_mod_cast Nat.pos_of_ne_zero this
end GlobalTheory.UnrEuler.IdealPart
