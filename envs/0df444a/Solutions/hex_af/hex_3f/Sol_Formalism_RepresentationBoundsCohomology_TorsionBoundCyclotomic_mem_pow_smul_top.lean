-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.mem_pow_smul_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:00:40.316005+00:00
-- url     : https://prove2.me/submissions/a0c60c90-d1c9-4933-9db2-70fdda982e5a

import Definitions.hex_36.hex_d0.Def_Formalism_WachLatticeTwists_HodgeTateChains_Statement
import Definitions.hex_ea.hex_af.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_Complete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution {R : Type} [CommRing R] {Xm : Type} [AddCommGroup Xm] [Module R Xm] (ϖ : R)
    (n : ℕ) (x : Xm) :
    x ∈ ((Ideal.span {ϖ}) ^ n • (⊤ : Submodule R Xm)) ↔ ∃ y, x = ϖ ^ n • y := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨b, _, rfl⟩; exact ⟨b, rfl⟩
  · rintro ⟨y, rfl⟩; exact ⟨y, trivial, rfl⟩
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
