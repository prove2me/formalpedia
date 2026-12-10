-- Prove2me | solution 1 for GlobalTheory.TorRef.valPick
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T06:08:26.7661+00:00
-- url     : https://prove2.me/submissions/06964146-7312-4ee1-a80d-6a23edc31b05

import Mathlib
import Definitions.hex_43.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomExtNormalSt
import Definitions.hex_4d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinOfIsPull
import Definitions.hex_b1.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SectionFramesMoveToCoverAndRingExtension
import Definitions.hex_cc.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenOfFrames
import Definitions.hex_f8.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BasisGenericExtendsSectionsStatement
import Definitions.hex_48.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BasisLevelZeroSectionsStatement
import Definitions.hex_c3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SectionBasisDomainRelationStatement
import Definitions.hex_47.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BasisLocalRingReductionStatement
import Definitions.hex_a7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FreeTraitHolds
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_f1.hex_f2.Thm_GlobalTheory_Forms_IsBalanced_right
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_47.hex_ac.Thm_GlobalTheory_OneBasis_ModelBasis_mem_maximalIdeal
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LN
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorRef
namespace GlobalTheory.TorRef
theorem _root_.solution : ∀ (W : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] (n : ℕ)
    (d : Fin n → FractionRing W),
    (∃ c : Fin n → W, ∀ i, algebraMap W (FractionRing W) (c i) = d i) ∨
    ∃ (a : W) (c : Fin n → W) (j : Fin n), a ∈ maximalIdeal W ∧ c j = 1 ∧
      ∀ i, algebraMap W (FractionRing W) (c i) = algebraMap W (FractionRing W) a * d i := by
  intro W _ _ _ n d
  let K := FractionRing W
  let v := ValuationRing.valuation W K
  have integ : ∀ x : K, v x ≤ 1 → ∃ a, algebraMap W K a = x := fun x hx =>
    (ValuationRing.mem_integer_iff W K x).1 hx
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Or.inl ⟨Fin.elim0, fun i => i.elim0⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => v (d i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  by_cases h : v (d j) ≤ 1
  · left
    choose c hc using fun i => integ (d i) ((hj i (Finset.mem_univ _)).trans h)
    exact ⟨c, hc⟩
  · right
    replace h := not_le.1 h
    have hd : d j ≠ 0 := fun e => by rw [e, map_zero] at h; exact absurd h (not_lt.2 zero_le_one)
    have hv : ∀ i, v (d i * (d j)⁻¹) ≤ 1 := fun i => by
      rw [map_mul, map_inv₀]
      exact (div_le_one₀ (lt_trans zero_lt_one h)).2 (hj i (Finset.mem_univ _))
    choose c hc using fun i => integ _ (hv i)
    obtain ⟨a, ha⟩ := integ (d j)⁻¹ (by
      rw [map_inv₀]; exact inv_le_one_of_one_le₀ h.le)
    refine ⟨a, c, j, ?_, IsFractionRing.injective W K (by rw [hc, map_one, mul_inv_cancel₀ hd]), fun i => ?_⟩
    · rw [mem_maximalIdeal, mem_nonunits_iff]
      rintro ⟨u, rfl⟩
      apply not_le.2 h
      have : d j = algebraMap W K (↑u⁻¹ : W) := by
        rw [← inv_inv (d j), ← ha, ← map_units_inv]
      rw [this]
      exact (ValuationRing.mem_integer_iff W K _).2 ⟨_, rfl⟩
    · rw [hc, ha, mul_comm]
end GlobalTheory.TorRef
