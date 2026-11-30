-- Prove2me | solution 1 for GlobalTheory.EtC.KummerSeq.kap_roots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T22:02:35.871134+00:00
-- url     : https://prove2.me/submissions/0669456b-e452-43c2-ad12-7218a2f355b4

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
import Theorems.hex_d3.hex_d8.Thm_P2M_GlobalTheory_EtC_KummerSeq_loc_mono__7a2a5ed666b3
import Theorems.hex_db.hex_46.Thm_P2M_GlobalTheory_EtC_KummerSeq_loc_trans__bdc2b69a87d9
import Theorems.hex_f8.hex_90.Thm_GlobalTheory_EtC_KummerSeq_isUnit_res
import Theorems.hex_a2.hex_ef.Thm_GlobalTheory_EtC_toSheafify_loc_bij_lift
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
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.KummerSeq
variable {q : ℕ} [NeZero q]
namespace GlobalTheory.EtC.KummerSeq
theorem _root_.solution (U : Scheme.{0}) (hq : IsUnit (q : Γ(U, ⊤))) (b : Sec Gm U) :
    Loc U fun V g => ∃ c : Sec Gm V, Sec.map ((q : ℤ) • 𝟙 Gm) c = Sec.res g b := by
  refine loc_trans' (loc_mono' ((toSheafify_loc_bij_lift ℤ (Scheme.Γ ⋙ unitsF)).1 U b) ?_)
  rintro V g ⟨(x : ULift.{1} (Additive (Γ(V, ⊤))ˣ)), hx⟩
  have hx' : unitSec (Additive.toMul x.down) = Sec.res (F := Gm) g b := hx
  refine loc_mono' ((GlobalTheory.T.etaleLocal_primitiveRoot_and_roots_of_unity q V).2.2.2 (isUnit_res g hq) (Additive.toMul x.down)) ?_
  rintro W k ⟨v, hv⟩
  refine ⟨unitSec v, ?_⟩
  rw [sec_map_smul]
  show ((q : ℕ) : ℤ) • unitSec v = Sec.res (k ≫ g) b
  rw [natCast_zsmul, ← unitSec_pow, hv, ← unitSec_res, sec_res_comp, ← hx']
end GlobalTheory.EtC.KummerSeq
