-- Prove2me | solution 1 for LateralTheory.E.t_E6Cut.exists_compl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:30:58.772574+00:00
-- url     : https://prove2.me/submissions/77713b74-cceb-4df7-9b4c-a5aa2b2e2cde

import Definitions.hex_7d.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterESix
import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.t_E6Cut
namespace LateralTheory.E.t_E6Cut
theorem _root_.solution {B : Type} [CommRing B] (I : Ideal B) : ∃ U, IsCompl' I U :=
  ⟨⟨(PrimeSpectrum.zeroLocus (I : Set B))ᶜ, (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩, fun _ => Iff.rfl⟩
end LateralTheory.E.t_E6Cut
