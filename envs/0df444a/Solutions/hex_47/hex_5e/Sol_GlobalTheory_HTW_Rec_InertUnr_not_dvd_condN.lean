-- Prove2me | solution 1 for GlobalTheory.HTW.Rec.InertUnr.not_dvd_condN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:24:21.347141+00:00
-- url     : https://prove2.me/submissions/2c440268-d9ce-4f88-901b-f8f7d30f25a0

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_39.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotDvdCondN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HTW GlobalTheory.HTW.Rec
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N
namespace GlobalTheory.HTW.Rec
namespace InertUnr
theorem _root_.solution {D : D7} {p : ℕ} (h : InertUnr D p) (hp : p.Prime) : ¬ p ∣ D.host.condN := by
  intro hd
  rcases (Nat.Prime.dvd_mul hp).1 hd with h1 | h1
  · rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
    · exact h.1 (Nat.mem_primeFactors.2 ⟨hp, h2, D.host.QS_pos.ne'⟩)
    · exact h.2.1 ((Nat.prime_dvd_prime_iff_eq hp D.host.hyp.1).1 h2)
  · exact h.2.2.1 ((Nat.prime_dvd_prime_iff_eq hp D.host.hyp.2.1).1 h1)
end InertUnr
end GlobalTheory.HTW.Rec
