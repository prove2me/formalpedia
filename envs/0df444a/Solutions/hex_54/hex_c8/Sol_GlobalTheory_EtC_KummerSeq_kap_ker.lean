-- Prove2me | solution 1 for GlobalTheory.EtC.KummerSeq.kap_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T22:08:04.689481+00:00
-- url     : https://prove2.me/submissions/51fad4da-7e4c-44d7-a011-c62733d21021

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlue
import Definitions.hex_43.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleToSheafifyLocallyBijectiveAndLift
import Definitions.hex_bf.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveRootPowUnitSubProdProperties
import Definitions.hex_83.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigEtaleModuleSheafMonoEpiIffSectionsStatement
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
import Definitions.hex_d1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSectionsLocallyGeneratedStatement
import Definitions.hex_72.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerSequenceEtaleTateTwist
import Theorems.hex_fa.hex_50.Thm_GlobalTheory_EtC_KummerSeq_sec_res_comp
import Theorems.hex_72.hex_ff.Thm_GlobalTheory_EtC_KummerSeq_unitSec_res
import Theorems.hex_03.hex_b7.Thm_GlobalTheory_EtC_KummerSeq_unitSec_pow
import Theorems.hex_11.hex_c2.Thm_GlobalTheory_EtC_KummerSeq_sec_map_smul
import Theorems.hex_79.hex_b6.Thm_GlobalTheory_EtC_KummerSeq_glue_inj
import Theorems.hex_d3.hex_d8.Thm_P2M_GlobalTheory_EtC_KummerSeq_loc_mono__7a2a5ed666b3
import Theorems.hex_db.hex_46.Thm_P2M_GlobalTheory_EtC_KummerSeq_loc_trans__bdc2b69a87d9
import Theorems.hex_f8.hex_90.Thm_GlobalTheory_EtC_KummerSeq_isUnit_res
import Theorems.hex_90.hex_15.Thm_GlobalTheory_EtC_KummerSeq_lift_root
import Theorems.hex_84.hex_4a.Thm_GlobalTheory_EtC_KummerSeq_kap_mono
import Theorems.hex_a2.hex_ef.Thm_GlobalTheory_EtC_toSheafify_loc_bij_lift
import Theorems.hex_50.hex_55.Thm_GlobalTheory_T_bigEtaleModuleSheaf_mono_epi_iff_sections


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.KummerSeq
variable {q : ℕ} [NeZero q]
namespace GlobalTheory.EtC.KummerSeq
theorem _root_.solution (U : Scheme.{0}) (hq : IsUnit (q : Γ(U, ⊤))) (b : Sec Gm U) (hb : Sec.map ((q : ℤ) • 𝟙 Gm) b = 0) :
    ∃ a, Sec.map (kap q) a = b := by
  have hinj := ((GlobalTheory.T.bigEtaleModuleSheaf_mono_epi_iff_sections ℤ (kap q)).1).1 kap_mono
  refine glue_inj (kap q) hinj U b ?_
  refine loc_trans' (loc_mono' ((toSheafify_loc_bij_lift ℤ (Scheme.Γ ⋙ unitsF)).1 U b) ?_)
  rintro V g ⟨(x : ULift.{1} (Additive (Γ(V, ⊤))ˣ)), hx⟩
  have hx' : unitSec (Additive.toMul x.down) = Sec.res (F := Gm) g b := hx
  have hqx : unitSec ((Additive.toMul x.down) ^ q) = 0 := by
    rw [unitSec_pow, hx']
    have : q • Sec.res (F := Gm) g b = Sec.res g (Sec.map ((q : ℤ) • 𝟙 Gm) b) := by
      rw [sec_map_smul]
      show _ = (Gm.obj.map g.op).hom (((q : ℕ) : ℤ) • b)
      rw [map_zsmul, natCast_zsmul]
    rw [this, hb]
    exact map_zero _
  refine loc_trans' (loc_mono' ((toSheafify_loc_bij_lift ℤ (Scheme.Γ ⋙ unitsF)).2.1 V _ hqx) ?_)
  intro W k hk
  have h2 : (Units.map k.appTop.hom.toMonoidHom (Additive.toMul x.down)) ^ q = 1 := by
    rw [← map_pow]
    exact congrArg (fun y => Additive.toMul (ULift.down y)) hk
  refine loc_mono' (lift_root W _ (isUnit_res (k ≫ g) hq) h2) ?_
  rintro W' k' ⟨a, ha⟩
  refine ⟨a, ?_⟩
  rw [ha, ← unitSec_res, ← unitSec_res]
  show _ = Sec.res ((k' ≫ k) ≫ g) b
  rw [sec_res_comp, sec_res_comp, ← hx']
end GlobalTheory.EtC.KummerSeq
