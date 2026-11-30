-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_thetaFamily_admissible_one_2314c3033d0d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:18:22.237586+00:00
-- url     : https://prove2.me/submissions/e87a2b69-c29a-4f99-b27f-fcc181e26d4f

import Definitions.hex_db.hex_69.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ThetaFullColIsom
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_15.hex_e6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ThetaFamilyAdmissibleThree
import Theorems.hex_63.hex_73.Thm_P2M_Formalism_BasicNotions_Examples__NZ_v0_ne_66ea0cf39782
import Theorems.hex_51.hex_b8.Thm_P2M_Formalism_BasicNotions_Examples__NZ_thG_pos_f477f3df9771
import Theorems.hex_2e.hex_e4.Thm_P2M_Formalism_BasicNotions_Examples__NZ_rankX_pos_6c05590291ad
import Theorems.hex_f5.hex_1d.Thm_P2M_Formalism_BasicNotions_Examples__NZ_stableG_076520788d39
import Theorems.hex_06.hex_54.Thm_P2M_Formalism_BasicNotions_Examples__NZ_muOf_isMu_10cdd78d0eae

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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.Inhab NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance] Classical.propDecidable
variable (D : D7)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution : Formalism.MainNotions.CayleySignature.RallisSiegelWeilFormula D (thetaG D) := fun P _ => by
  refine ⟨muOf D P, fun _ => Submodule.span ℂ {v0 D}, muOf_isMu D P, fun j _ => ⟨⟨stableG D _ _, ?_, ?_⟩,
    le_top, le_top⟩, fun j hj φ hφ => ?_⟩
  · exact (nonzero_span_atom (v0 D) (v0_ne D)).1
  · intro π' hle _
    rcases eq_or_lt_of_le hle with h | h
    · exact Or.inr h
    · exact Or.inl ((nonzero_span_atom (v0 D) (v0_ne D)).2 π' h)
  · refine ⟨1, fun _ => LinearMap.id, fun _ => ⟨φ, trivial⟩, fun _ => ⟨trivial, trivial, hφ⟩, ?_⟩
    rw [Fin.sum_univ_one]
    exact (thG_pos D (rankX_pos D P.t (j + 1) hj) LinearMap.id ⟨φ, trivial⟩).symm
end Formalism.BasicNotions.Examples₂.NZ
