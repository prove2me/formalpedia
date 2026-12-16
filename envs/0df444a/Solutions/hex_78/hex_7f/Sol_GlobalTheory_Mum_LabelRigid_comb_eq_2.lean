-- Prove2me | solution 2 for GlobalTheory.Mum.LabelRigid.comb_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:11:25.62348+00:00
-- url     : https://prove2.me/submissions/25bcaf0f-74ac-4b20-a951-ec9d9318dc39

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_d3.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniTrait
import Definitions.hex_a7.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabTors
import Definitions.hex_b4.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyLevelOfIsAlgClosed
import Definitions.hex_a9.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelStructureRationalThetaPointSubfield
import Definitions.hex_e3.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaPointDeterminesAndEndDeterminedTorsion
import Definitions.hex_d5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenRelNeZero
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEquivOfIsGrpPullback
import Definitions.hex_4b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionLabelingsEqOfThetaPointPairingsOrderN
import Theorems.hex_bd.hex_4f.Thm_GlobalTheory_Mum_LabelRigid_eq_of_pairing
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_06.hex_b2.Thm_GlobalTheory_Ex_LabelsAllLevels_rel_pow
import Theorems.hex_12.hex_16.Thm_GlobalTheory_Ex_NumD_Hom_rel_one
import Theorems.hex_68.hex_90.Thm_GlobalTheory_Ex_NumD_Iso_rel_one
import Theorems.hex_00.hex_0d.Thm_GlobalTheory_FormTorsion_rel_prod
import Theorems.hex_49.hex_b3.Thm_GlobalTheory_LabelsAgree_rel_pow
import Theorems.hex_89.hex_df.Thm_GlobalTheory_LevelOfPairing_prod_pow_eq_one
import Theorems.hex_65.hex_db.Thm_GlobalTheory_LevelOfPairing_rel_one
import Theorems.hex_53.hex_68.Thm_GlobalTheory_LevelOfPairing_rel_pow
import Theorems.hex_e9.hex_f8.Thm_GlobalTheory_LevelOfPairing_rel_prod
import Theorems.hex_19.hex_08.Thm_GlobalTheory_PerfectPairing_Val_exists
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_e4.hex_ed.Thm_GlobalTheory_RelationPowers_rel_pow
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_58.hex_24.Thm_GlobalTheory_ShFam_Amb_cm
import Theorems.hex_ec.hex_6e.Thm_GlobalTheory_SharpWeil_rel_prod
import Theorems.hex_9f.hex_c6.Thm_GlobalTheory_SympBasis_rel_prod
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_48.hex_b4.Thm_GlobalTheory_ZH_SecValue_ValM_exists
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_4b.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_Chart_rel_one
import Theorems.hex_8c.hex_88.Thm_ReciprocityTheory_ChartRestriction_G_Chart_rel_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.LabelRigid
open GlobalTheory.LevelOfPairing
variable {G U : Type} [Group G] [CommGroup U] {W : G → G → U → Prop} {M : ℕ}
namespace GlobalTheory.Mum.LabelRigid
theorem _root_.solution (cm : ∀ a b : G, Commute a b)
    (hu : ∀ x y : G, x ^ M = 1 → y ^ M = 1 → ∃! c, W x y c)
    (hm : ∀ x x' y c c', W x y c → W x' y c' → W (x * x') y (c * c'))
    (hn : ∀ x : G, x ^ M = 1 → (∀ y, y ^ M = 1 → W x y 1) → x = 1) {I : Type} {y₁ y₂ : I → G}
    (t₁ : ∀ p, y₁ p ^ M = 1) (t₂ : ∀ p, y₂ p ^ M = 1) (s₂ : ∀ y, y ^ M = 1 → ∃ p, y₂ p = y)
    (hw : ∀ p q c, W (y₁ p) (y₁ q) c → W (y₂ p) (y₂ q) c) {r : ℕ} (b : Fin r → I) (a : Fin r → ℕ) (p : I)
    (hp : y₁ p = (List.ofFn fun i => y₁ (b i) ^ a i).prod) : y₂ p = (List.ofFn fun i => y₂ (b i) ^ a i).prod := by
  refine eq_of_pairing cm hu hm hn (t₂ p) (prod_pow_eq_one cm _ (fun i => t₂ (b i)) a) fun y hy => ?_
  obtain ⟨q, rfl⟩ := s₂ y hy
  choose c hc using fun i => (hu _ _ (t₁ (b i)) (t₁ q)).exists
  have o₁ := rel_one hu hm (t₁ q)
  have o₂ := rel_one hu hm (t₂ q)
  refine ⟨∏ i, c i ^ a i, hw _ _ _ ?_, rel_prod hm o₂ _ _ fun i => rel_pow hm o₂ (hw _ _ _ (hc i)) _⟩
  rw [hp]
  exact rel_prod hm o₁ _ _ fun i => rel_pow hm o₁ (hc i) _
end GlobalTheory.Mum.LabelRigid
