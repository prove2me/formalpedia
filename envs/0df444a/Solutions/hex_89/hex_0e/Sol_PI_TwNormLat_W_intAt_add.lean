-- Prove2me | solution 1 for PI.TwNormLat.W.intAt_add
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T02:20:39.82299+00:00
-- url     : https://prove2.me/submissions/07927925-94ec-439b-bf56-9427ab5b4bbb

import Definitions.hex_aa.hex_1b.Def_Formalism_PeriodIntegrals_TwNormLat
import Definitions.hex_33.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TwistedNormLattice_UniformContinuityGaloisGroup
import Theorems.hex_c2.hex_e1.Thm_P2M_PI_TwNormLat_W_mul_notMem__ff4d1c9ef9d9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open PI PI.TwNormLat PI.TwNormLat.W
variable {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))
namespace PI.TwNormLat.W
theorem _root_.solution {a b : E} (ha : IntAt P a) (hb : IntAt P b) : IntAt P (a + b) := by
  obtain ⟨r, s, hs, h⟩ := ha
  obtain ⟨r', s', hs', h'⟩ := hb
  refine ⟨r * s' + s * r', s * s', PI.TwNormLat.W.mul_notMem' P hs hs', ?_⟩
  simp only [map_add, map_mul]
  rw [← h, ← h']
  ring
end PI.TwNormLat.W
