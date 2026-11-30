-- Prove2me | solution 1 for GlobalTheory.EtC.ScalarExt.agree_on_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T23:54:23.859468+00:00
-- url     : https://prove2.me/submissions/bc085cc4-ca3c-4443-abb1-c900f990d50c

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_62.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendChainMapAlongQuasiIsoKInjectiveStatement
import Definitions.hex_53.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SheafComplexSemilinearMapCompBijectiveStatement
import Definitions.hex_e6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackPushforwardFunctorialStatement
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_d1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSectionsLocallyGeneratedStatement
import Definitions.hex_74.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSheafIsLocallyFlatStatement
import Definitions.hex_06.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZmodSemilinear
import Definitions.hex_fa.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiIsoExtendScalarsZmodOfFlatResolutionStatement
import Definitions.hex_7a.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiMapEqOfFlatTateTwistResolution
import Theorems.hex_c3.hex_7d.Thm_GlobalTheory_EtC_ScalarExt_sec_map_res
import Theorems.hex_80.hex_ef.Thm_GlobalTheory_EtC_ScalarExt_loc_mono
import Theorems.hex_36.hex_52.Thm_GlobalTheory_EtC_PrimLoc_loc_mono
import Theorems.hex_b4.hex_ec.Thm_GlobalTheory_EtC_Stair_loc_mono
import Theorems.hex_49.hex_c6.Thm_GlobalTheory_EtC_loc_mono
import Theorems.hex_82.hex_74.Thm_GlobalTheory_T_etaleSheafSections_ext_and_glue
import Theorems.hex_1e.hex_a5.Thm_GlobalTheory_T_tateTwist_sections_locally_generated
import Theorems.hex_83.hex_16.Thm_GlobalTheory_TwSec_loc_mono
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ScalarExt
namespace GlobalTheory.EtC.ScalarExt
theorem _root_.solution {Q q : ℕ} [NeZero Q] (k : ℤ) {T : Cx (ZMod Q)} {J : Cx (ZMod q)} (ε : sgl (tw Q k) ⟶ T)
    (σ σ' : SemiMap T J)
    (he : ∀ (U : Scheme.{0}) (ζ : Prim Q Γ(U, ⊤)), σ.app U 0 (Sec.map (ε.f 0) (Sec.map (sglι (tw Q k)) (twGen k ζ))) =
      σ'.app U 0 (Sec.map (ε.f 0) (Sec.map (sglι (tw Q k)) (twGen k ζ))))
    (U : Scheme.{0}) (y : Sec (tw Q k) U) :
    σ.app U 0 (Sec.map (ε.f 0) (Sec.map (sglι (tw Q k)) y)) = σ'.app U 0 (Sec.map (ε.f 0) (Sec.map (sglι (tw Q k)) y)) := by
  refine ((GlobalTheory.T.etaleSheafSections_ext_and_glue (ZMod q) (J.X 0) U).1 _ _ (loc_mono ((GlobalTheory.T.tateTwist_sections_locally_generated Q k).1 U y) fun V g hg => ?_))
  rw [σ.nat, σ'.nat, sec_map_res, sec_map_res]
  rcases hg with h0 | ⟨ζ, c, hc⟩
  · rw [h0]; simp
  · have hm : ∀ {A B : Shv (ZMod Q)} (φ : A ⟶ B) (x : Sec A V), Sec.map φ (c • x) = c • Sec.map φ x :=
      fun φ x => map_nsmul (φ.hom.app (op V)).hom c x
    rw [hc, hm, hm, map_nsmul, map_nsmul, he]
end GlobalTheory.EtC.ScalarExt
