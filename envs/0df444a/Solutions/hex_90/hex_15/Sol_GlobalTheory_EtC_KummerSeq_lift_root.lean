-- Prove2me | solution 1 for GlobalTheory.EtC.KummerSeq.lift_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T22:06:07.556754+00:00
-- url     : https://prove2.me/submissions/af131ad8-a8a4-42d9-ab20-4644cf5b59c4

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
import Theorems.hex_03.hex_b7.Thm_GlobalTheory_EtC_KummerSeq_unitSec_pow
import Theorems.hex_d6.hex_d2.Thm_GlobalTheory_EtC_KummerSeq_appTop_comp
import Theorems.hex_d3.hex_d8.Thm_P2M_GlobalTheory_EtC_KummerSeq_loc_mono__7a2a5ed666b3
import Theorems.hex_db.hex_46.Thm_P2M_GlobalTheory_EtC_KummerSeq_loc_trans__bdc2b69a87d9
import Theorems.hex_ea.hex_59.Thm_GlobalTheory_EtC_KummerSeq_kap_nsmul
import Theorems.hex_23.hex_42.Thm_GlobalTheory_EtC_PrimLoc_appTop_comp
import Theorems.hex_bb.hex_df.Thm_GlobalTheory_T_etaleLocal_primitiveRoot_and_roots_of_unity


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
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.KummerSeq
variable {q : ℕ} [NeZero q]
namespace GlobalTheory.EtC.KummerSeq
theorem _root_.solution (V : Scheme.{0}) (x : (Γ(V, ⊤))ˣ) (hq : IsUnit (q : Γ(V, ⊤))) (hx : x ^ q = 1) :
    Loc V fun W k => ∃ a : Sec (Rt q) W, Sec.map (kap q) a = unitSec (Units.map k.appTop.hom.toMonoidHom x) := by
  refine loc_trans' (loc_mono' ((GlobalTheory.T.etaleLocal_primitiveRoot_and_roots_of_unity q V).1 hq) ?_)
  rintro W k ⟨ζ⟩
  have hx' : ((Units.map k.appTop.hom.toMonoidHom x : (Γ(W, ⊤))ˣ) : Γ(W, ⊤)) ^ q = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hx, map_one, Units.val_one]
  refine loc_mono' ((GlobalTheory.T.etaleLocal_primitiveRoot_and_roots_of_unity q W).2.2.1 ζ _ hx') ?_
  rintro W' k' ⟨c, hc⟩
  refine ⟨c • gen (ζ.map k'.appTop.hom), ?_⟩
  rw [kap_nsmul, kap_gen, ← unitSec_pow]
  congr 1
  ext
  show k'.appTop.hom ζ.1 ^ c = (k' ≫ k).appTop.hom x.1
  rw [appTop_comp]
  exact hc.symm
end GlobalTheory.EtC.KummerSeq
