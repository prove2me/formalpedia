-- Prove2me | solution 1 for GlobalTheory.EtC.GlueDisc.lift_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:58:45.239996+00:00
-- url     : https://prove2.me/submissions/8d8bf4b3-862c-4e49-b8e1-1f6ab3b89f9d

import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_01.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivV
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_2f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotDComp
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_c8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryIso
import Theorems.hex_a0.hex_45.Thm_GlobalTheory_EtC_GlueDisc_prod_ext
import Theorems.hex_20.hex_1e.Thm_GlobalTheory_EtC_GlueDisc_mk_fst
import Theorems.hex_b1.hex_cc.Thm_GlobalTheory_EtC_GlueDisc_mk_snd
import Theorems.hex_86.hex_12.Thm_GlobalTheory_EtC_GlueDisc_map_res
import Theorems.hex_22.hex_52.Thm_GlobalTheory_EtC_GlueDisc_map_prodMap_fst
import Theorems.hex_11.hex_cc.Thm_GlobalTheory_EtC_GlueDisc_map_prodMap_snd
import Theorems.hex_59.hex_14.Thm_GlobalTheory_EtC_CupSpec_map_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.CupSpec
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.GlueDisc
variable {F : PSh} {B : Spc}
namespace GlobalTheory.EtC.GlueDisc
theorem _root_.solution {k : ℕ} {V W : Scheme.{0}} (g : W ⟶ V) (z : Sx (disc.obj F ⨯ B) k V) :
    Sx.res g (lift z) = Sx.map (prod.map (sch.map g) (𝟙 B)) (lift (Sx.res g z)) := by
  apply prod_ext
  · rw [map_prodMap_fst, map_res, lift, lift, mk_fst, mk_fst]
    change g ≫ 𝟙 V = 𝟙 W ≫ g
    rw [Category.comp_id, Category.id_comp]
  · rw [map_prodMap_snd, map_res, lift, lift, mk_snd, mk_snd, map_res]
    rfl
end GlobalTheory.EtC.GlueDisc
