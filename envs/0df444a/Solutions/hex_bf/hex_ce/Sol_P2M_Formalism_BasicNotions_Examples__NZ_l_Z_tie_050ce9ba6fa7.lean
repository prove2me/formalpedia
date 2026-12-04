-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_l_Z_tie_050ce9ba6fa7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:46:58.249295+00:00
-- url     : https://prove2.me/submissions/5dfaf9b7-20d6-453c-835d-e079b119c54b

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
    (hlab : ∀ k σ v, (lab k σ v).Monic ∧ (lab k σ v).natDegree = R.r) :
    ∀ i x, x ∈ (ndL H what₂ h lab hlab).Z i ↔ x ∈ Formalism.MainNotions.N.ZN (ndL H what₂ h lab hlab) (nautL H what₂ h lab hlab) i :=
  fun i => i.elim
end Formalism.BasicNotions.Examples₂.NZ
