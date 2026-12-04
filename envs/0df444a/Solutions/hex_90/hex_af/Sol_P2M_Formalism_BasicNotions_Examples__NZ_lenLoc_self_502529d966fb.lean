-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_lenLoc_self_502529d966fb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:31:28.416662+00:00
-- url     : https://prove2.me/submissions/5621522a-b4aa-4404-b0e8-14b950f6d05c

import Definitions.hex_8d.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowW
import Definitions.hex_bd.hex_3d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColG
import Definitions.hex_48.hex_a6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowX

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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable (D : D7)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution {V : Type} [AddCommGroup V] [Module (𝓞 D.what₂.LL) V] (w : HeightOneSpectrum (𝓞 D.what₂.LL))
    (A : Submodule (𝓞 D.what₂.LL) V) : DV.lenLoc w A A = 0 := by
  unfold DV.lenLoc
  have : Subsingleton (↥A ⧸ A.comap A.subtype) := by
    rw [Submodule.comap_subtype_self]
    exact not_nontrivial_iff_subsingleton.mp fun hnt => Submodule.Quotient.nontrivial_iff.mp hnt rfl
  rw [Module.length_eq_zero]
end Formalism.BasicNotions.Examples₂.NZ
