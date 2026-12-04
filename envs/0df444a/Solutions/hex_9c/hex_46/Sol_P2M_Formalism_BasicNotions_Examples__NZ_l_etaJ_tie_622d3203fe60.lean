-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_l_etaJ_tie_622d3203fe60
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:00:03.060186+00:00
-- url     : https://prove2.me/submissions/183f4bf7-4400-4bce-9663-6fb1210568f5

import Definitions.hex_2c.hex_2c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleNewtypesIdempotentZero
import Definitions.hex_f8.hex_c8.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
variable {R : Ranks} (H : Host R)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (what₂ : Rows.Data R) (h : NHyp H what₂)
    (lab : ∀ k, what₂.FT → Fin R.f → Polynomial (ZMod (H.g k)))
    (hlab : ∀ k σ v, (lab k σ v).Monic ∧ (lab k σ v).natDegree = R.r) (hη : ∀ j w, what₂.etaJ j w = 0) :
    ∀ j w, 1 ≤ j → j ≤ R.m → what₂.etaJ j w = ∑ i ∈ (ndL H what₂ h lab hlab).locs j w, (ndL H what₂ h lab hlab).etaLoc i := by
  intro j w _ _
  rw [hη]
  rfl
end Formalism.BasicNotions.Examples₂.NZ
