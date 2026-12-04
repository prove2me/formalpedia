-- Prove2me | solution 1 for CompanionTheory.D.Upq.DoubleCosetLemmas.IntM.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:49:06.672509+00:00
-- url     : https://prove2.me/submissions/91ba9095-3cba-477b-a769-5a5d53df8fb2

import Definitions.hex_92.hex_ca.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocSets
import Definitions.hex_1a.hex_10.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocLaw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.LFun GlobalTheory.CompanionTheory.Ipf.Val MeasureTheory
open GlobalTheory.CompanionTheory.QL (bAA bAD bDA bDD chi0 pEl instMeasMat)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {r d c : ℕ}
  {δ : (Cv v)ˣ →* ℂˣ}
namespace CompanionTheory.D.Upq.DoubleCosetLemmas
namespace IntM
theorem _root_.solution {a b : Type} {x y : Matrix a b (Cv v)} (hx : IntM x) (hy : IntM y) :
    IntM (x + y) := fun i j => Valuation.map_add_le _ (hx i j) (hy i j)
end IntM
end CompanionTheory.D.Upq.DoubleCosetLemmas
