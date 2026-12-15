-- Prove2me | solution 1 for Noncomputability.Sofic.sofic_hardness
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-14T08:06:16.659896+00:00
-- url     : https://prove2.me/submissions/09176f8f-b84d-42d9-abd7-a5d678b8cebc

import Definitions.hex_be.hex_df.Def_NCSubgroupTest
import Definitions.hex_e3.hex_6b.Def_NCTSof05
import Definitions.hex_04.hex_9f.Def_NCTSof20
import Definitions.hex_74.hex_d9.Def_NCTCompose02
import Definitions.hex_a3.hex_f6.Def_NCTBatch172
import Definitions.hex_dc.hex_dd.Def_NCTBatch160
import Definitions.hex_8b.hex_90.Def_NCTBatch248
import Definitions.hex_71.hex_68.Def_NCTBatch249
import Mathlib.Computability.Halting

namespace SectionIIIAudit
open SubgroupTestValue Nat.Partrec MIPRE.Tailored.Sofic

theorem source_of_tailored (hred : TailoredGameValue.TailoredHaltingReduction) :
    ∃ T : Code → SubgroupTestData, Computable T ∧
      ∀ c, (c.eval 0).Dom ↔ (T c).valSof = 1 := by
  obtain ⟨g, hg, gap⟩ := hred
  refine ⟨fun c => assocTest (g c), primrec_assocTest.to_comp.comp hg, fun c => ?_⟩
  constructor
  · exact fun h => mainTheoremII.complete _ ((gap c).1 h)
  · intro h
    by_contra hn
    have sound := mainTheoremII.sound _ ((gap c).2 hn)
    have hk : (0 : ℝ) < gapK (g c).ansLen := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (mainTheoremII.one_le (g c).ansLen)
    have hp : (0 : ℝ) < 1 / (2 * (gapK (g c).ansLen : ℝ)) := by positivity
    exact (ne_of_lt (sound.trans_lt (sub_lt_self _ hp))) h

end SectionIIIAudit

open MIPRE.Tailored SubgroupTestValue Nat.Partrec

theorem solution :
    ∃ T : Code → SubgroupTestData, Computable T ∧
      ∀ c, (c.eval 0).Dom ↔ (T c).valSof = 1 := by
  have compression := TailoredGapCompression.ofTailoredPipeline
    Intro.Inhabit.tailoredIntrospection AnsRed.Typed.tailoredAnswerReduction (tailoredRepetition 7)
  exact SectionIIIAudit.source_of_tailored (tailored_halting_reduction_of compression)
