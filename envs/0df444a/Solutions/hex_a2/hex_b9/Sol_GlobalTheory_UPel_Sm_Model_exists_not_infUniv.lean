-- Prove2me | solution 1 for GlobalTheory.UPel.Sm.Model.exists_not_infUniv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:51:17.351477+00:00
-- url     : https://prove2.me/submissions/677e2013-7670-4673-9e57-77b77731ef13

import Mathlib
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_f2.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsObjMap
import Definitions.hex_da.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ObjMapCompAlt
import Definitions.hex_b1.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LbIsoPullCompOfEq
import Definitions.hex_bd.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KottwitzDimSignatureOneOne
import Theorems.hex_d4.hex_c1.Thm_GlobalTheory_UPel_Sm_Model_not_infUniv_const
import Theorems.hex_b3.hex_ed.Thm_GlobalTheory_UPel_Pull_exists_objMap
import Theorems.hex_35.hex_f4.Thm_GlobalTheory_UPel_exists_datum_good_obj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.Sm GlobalTheory.UPel.Sm.Model
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {D : Datum F} {p N : ℕ}
namespace GlobalTheory.UPel.Sm.Model
theorem _root_.solution : ∃ (D : Datum HostModel.E21) (p : ℕ), Good HostModel.E21 p 5 ∧
    ∃ (s : Sp (DualNumber ℂ) ⟶ Sp (D.OEp p)) (u : Obj D p 5 s), ¬ InfUniv u := by
  obtain ⟨D, p, -, -, hg, o, -⟩ := exists_datum_good_obj
  obtain ⟨u, ⟨m⟩⟩ := Pull.exists_objMap _ D p 5 _ _ _ o (spMap (algebraMap ℂ (DualNumber ℂ)))
  exact ⟨D, p, hg, _, u, not_infUniv_const o u m⟩
end GlobalTheory.UPel.Sm.Model
