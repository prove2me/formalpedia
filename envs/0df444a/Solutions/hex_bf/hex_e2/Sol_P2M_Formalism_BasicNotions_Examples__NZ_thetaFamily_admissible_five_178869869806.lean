-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_thetaFamily_admissible_five_178869869806
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:11:41.172159+00:00
-- url     : https://prove2.me/submissions/579d1cfb-86df-4e6c-bb08-c1b8a8dbdcd9

import Definitions.hex_db.hex_69.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ThetaFullColIsom
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_15.hex_e6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ThetaFamilyAdmissibleThree
import Theorems.hex_8b.hex_5a.Thm_P2M_Formalism_BasicNotions_Examples__NZ_thG_Z_26b637528b7d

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
theorem _root_.solution : Formalism.MainNotions.CayleySignature.RealThetaLiftDiscreteSeries D (thetaG D) := fun P _ μ _ =>
  ⟨fun _ _ _ _ _ _ _ => trivial, fun j _ i hi _ Φ F _ => by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact thG_Z D Φ F⟩
end Formalism.BasicNotions.Examples₂.NZ
