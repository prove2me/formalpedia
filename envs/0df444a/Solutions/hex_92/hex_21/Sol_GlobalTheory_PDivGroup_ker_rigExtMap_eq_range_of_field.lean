-- Prove2me | solution 1 for GlobalTheory.PDivGroup.ker_rigExtMap_eq_range_of_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T10:48:34.213255+00:00
-- url     : https://prove2.me/submissions/aee7a64f-78af-408e-bb36-101a3b07004f

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_39.hex_e4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniquePairsToTower_c0fcb6aee1943f7a
import Definitions.hex_61.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneRanksFieldCharP
import Theorems.hex_f8.hex_42.Thm_GlobalTheory_PDivGroup_baseChangeMap_prime_smul_id
import Theorems.hex_96.hex_ee.Thm_GlobalTheory_PDivGroup_rigExtMap_baseChangeMap_comp_liftSemi
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_8c.hex_8a.Thm_GlobalTheory_PDivGroup_ker_rigExtMap_eq_range
import Theorems.hex_af.hex_7d.Thm_GlobalTheory_PDivGroup_liftSemi_rig_bijective
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} [hp : Fact p.Prime]
variable (hW : Published.BarsottiTateDieudonne.WittModule) {K : Type} [Field K] (h : (p : K) = 0)
include hW h
namespace GlobalTheory.PDivGroup
theorem _root_.solution {G H : PDivGroup p K} {f : G ⟶ H} {g : H ⟶ G}
    (hf : f ≫ g = (p : ℤ_[p]) • 𝟙 G) (hg : g ≫ f = (p : ℤ_[p]) • 𝟙 H) :
    LinearMap.ker (rigExtMap f) = LinearMap.range (rigExtMap g) := by
  let L := AlgebraicClosure K
  haveI : CharP L p := (CharP.charP_iff_prime_eq_zero hp.out).2 (natCast_eq_zero_of_algebra h L)
  have hc : ∀ {A B : PDivGroup p K} {u : A ⟶ B} {v : B ⟶ A}, u ≫ v = (p : ℤ_[p]) • 𝟙 A →
      baseChangeMap L u ≫ baseChangeMap L v = (p : ℤ_[p]) • 𝟙 _ := fun e => by
    rw [← baseChangeMap_prime_smul_id, ← e]
    exact ((baseChangeFunctor p K L).map_comp _ _).symm
  have h1 := LinearMap.exact_iff.2 (ker_rigExtMap_eq_range (hW p L) (hc hf) (hc hg))
  let e := fun A : PDivGroup p K =>
    LinearEquiv.ofBijective _ (A.liftSemi_rig_bijective L h (.inl inferInstance))
  have h2 := (Function.Exact.iff_of_ladder_linearEquiv (e₁ := e G) (e₂ := e H) (e₃ := e G)
    (rigExtMap_baseChangeMap_comp_liftSemi L g) (rigExtMap_baseChangeMap_comp_liftSemi L f)).1 h1
  exact LinearMap.exact_iff.1 ((Module.FaithfullyFlat.lTensor_exact_iff_exact K L _ _).1 h2)
end GlobalTheory.PDivGroup
