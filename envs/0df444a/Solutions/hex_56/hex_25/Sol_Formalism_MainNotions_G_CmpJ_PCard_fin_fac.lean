-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.PCard.fin_fac
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T04:15:34.176486+00:00
-- url     : https://prove2.me/submissions/20b9ad31-69e2-42b8-a728-2857e887bf81

import Definitions.hex_f5.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison
import Definitions.hex_e6.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PCard
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms NumberField Module
theorem solution {R ι : Type} [CommRing R] [DecidableEq ι] {φ : ι → Type} [∀ b, AddCommGroup (φ b)] [∀ b, Module R (φ b)]
    [Module.Finite R (∀ b, φ b)] (b : ι) : Module.Finite R (φ b) := by
  exact Module.Finite.of_surjective (LinearMap.proj (R := R) (φ := φ) b)
    (fun x => ⟨Pi.single b x, by simp⟩)
