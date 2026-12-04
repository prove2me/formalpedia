-- Prove2me | solution 1 for CompanionTheory.D.Upq.DoubleCosetLemmas.Pack.borel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:18.324713+00:00
-- url     : https://prove2.me/submissions/eed34a57-5b21-4951-9575-f63a433e6f97

import Definitions.hex_c7.hex_1b.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocBox
import Definitions.hex_bb.hex_35.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocCount
import Definitions.hex_03.hex_df.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_ExtendedCharacterUnit
import Definitions.hex_92.hex_ca.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocSets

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
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
variable [MeasurableSpace (Cv v)] [BorelSpace (Cv v)] {μ : Measure (Cv v)}
namespace CompanionTheory.D.Upq.DoubleCosetLemmas
namespace Pack
theorem _root_.solution (h : Pack μ) (a b : ℕ) : BorelSpace (Matrix (Fin a) (Fin b) (Cv v)) := by
  haveI := h.sc
  exact inferInstanceAs (BorelSpace (Fin a → Fin b → Cv v))
end Pack
end CompanionTheory.D.Upq.DoubleCosetLemmas
