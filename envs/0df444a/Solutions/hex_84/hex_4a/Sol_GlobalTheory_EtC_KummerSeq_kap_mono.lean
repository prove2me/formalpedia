-- Prove2me | solution 1 for GlobalTheory.EtC.KummerSeq.kap_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T22:06:05.176231+00:00
-- url     : https://prove2.me/submissions/11e46d2f-c1c8-476f-a886-615ea7e76242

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
import Theorems.hex_a0.hex_f0.Thm_GlobalTheory_EtC_KummerSeq_kap_gen
import Theorems.hex_fa.hex_50.Thm_GlobalTheory_EtC_KummerSeq_sec_res_comp
import Theorems.hex_ca.hex_4c.Thm_GlobalTheory_EtC_KummerSeq_sec_map_res
import Theorems.hex_03.hex_b7.Thm_GlobalTheory_EtC_KummerSeq_unitSec_pow
import Theorems.hex_1e.hex_a0.Thm_GlobalTheory_EtC_KummerSeq_smul_twGen_eq_zero
import Theorems.hex_d3.hex_d8.Thm_P2M_GlobalTheory_EtC_KummerSeq_loc_mono__7a2a5ed666b3
import Theorems.hex_db.hex_46.Thm_P2M_GlobalTheory_EtC_KummerSeq_loc_trans__bdc2b69a87d9
import Theorems.hex_ea.hex_59.Thm_GlobalTheory_EtC_KummerSeq_kap_nsmul
import Theorems.hex_ce.hex_70.Thm_GlobalTheory_EtC_loc_calculus
import Theorems.hex_a2.hex_ef.Thm_GlobalTheory_EtC_toSheafify_loc_bij_lift
import Theorems.hex_50.hex_55.Thm_GlobalTheory_T_bigEtaleModuleSheaf_mono_epi_iff_sections
import Theorems.hex_1e.hex_a5.Thm_GlobalTheory_T_tateTwist_sections_locally_generated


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
theorem _root_.solution : Mono (kap q) := by
  refine ((GlobalTheory.T.bigEtaleModuleSheaf_mono_epi_iff_sections ℤ (kap q)).2.1).2 ?_
  intro U a ha
  refine loc_trans' (loc_mono' ((GlobalTheory.T.tateTwist_sections_locally_generated q 1).1 U a) ?_)
  rintro V g (h0 | ⟨ζ, c, hc⟩)
  · refine loc_calculus.1 V _ (fun W k => ?_)
    show Sec.res (k ≫ g) a = 0
    rw [sec_res_comp]
    have e : Sec.res (F := Rt q) g a = 0 := h0
    rw [e]
    exact map_zero _
  · have e : Sec.res (F := Rt q) g a = c • gen ζ := hc
    have h1 : Sec.map (kap q) (Sec.res g a) = 0 := by rw [sec_map_res, ha]; exact map_zero _
    rw [e, kap_nsmul, kap_gen, ← unitSec_pow] at h1
    refine loc_mono' ((toSheafify_loc_bij_lift ℤ (Scheme.Γ ⋙ unitsF)).2.1 V _ h1) ?_
    intro W k hk
    have h2 : Units.map k.appTop.hom.toMonoidHom (pu ζ ^ c) = 1 := congrArg (fun y => Additive.toMul (ULift.down y)) hk
    have hz : (ζ.map k.appTop.hom).1 ^ c = 1 := by
      have h3 := congrArg Units.val h2
      rw [map_pow] at h3
      exact h3
    show Sec.res (k ≫ g) a = 0
    rw [sec_res_comp, e]
    show ((Rt q).obj.map k.op).hom (c • gen ζ) = 0
    rw [map_nsmul]
    have e2 : Sec.res (F := Rt q) k (gen ζ) = gen (ζ.map k.appTop.hom) := (GlobalTheory.T.tateTwist_sections_locally_generated q 1).2.2.2.1 W V k ζ
    exact (congrArg (c • ·) e2).trans (smul_twGen_eq_zero W _ c hz)
end GlobalTheory.EtC.KummerSeq
