-- Prove2me | solution 1 for GlobalTheory.EtC.KummerSeq.glue_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:01:07.182401+00:00
-- url     : https://prove2.me/submissions/37d9c874-2fc0-46c0-8822-8867ba737f72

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
import Theorems.hex_ca.hex_4c.Thm_GlobalTheory_EtC_KummerSeq_sec_map_res
import Theorems.hex_f3.hex_a2.Thm_GlobalTheory_EtC_sec_ext_glue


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
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.KummerSeq
variable {q : ℕ} [NeZero q]
namespace GlobalTheory.EtC.KummerSeq
theorem _root_.solution {R : Type} [CommRing R] {F G : Shv R} (φ : F ⟶ G) (hinj : ∀ U, Function.Injective (Sec.map φ (U := U)))
    (U : Scheme.{0}) (b : Sec G U) (h : Loc U fun V g => ∃ a : Sec F V, Sec.map φ a = Sec.res g b) :
    ∃ a, Sec.map φ a = b := by
  obtain ⟨S, hS, hP⟩ := h
  choose s hs using hP
  obtain ⟨a, ha⟩ := (sec_ext_glue R F U).2 S hS s (by
    intro V W g k hg
    apply hinj
    rw [sec_map_res, hs, hs, sec_res_comp])
  refine ⟨a, (sec_ext_glue R G U).1 _ _ ⟨S, hS, fun V g hg => ?_⟩⟩
  show Sec.res g (Sec.map φ a) = Sec.res g b
  rw [← sec_map_res, ha V g hg, hs]
end GlobalTheory.EtC.KummerSeq
