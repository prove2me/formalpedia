-- Prove2me | solution 1 for GlobalTheory.LKCount.OrbKProd.orbK_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:59:48.377274+00:00
-- url     : https://prove2.me/submissions/c8676809-0da4-4251-a443-20bc056be88b

import Mathlib
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_ef.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralProductGroup
import Definitions.hex_6c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InverseUnipotentVolumeConjDiagonalUnitsGLMul
import Definitions.hex_39.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolEqIdxRatio
import Theorems.hex_1c.hex_89.Thm_GlobalTheory_LKCount_OrbKProd_finsum_prod_mul
import Theorems.hex_88.hex_73.Thm_GlobalTheory_LKCount_OrbKProd_orbC_eq
import Theorems.hex_77.hex_d3.Thm_GlobalTheory_LKCount_OrbKProd_oTerm_inv
import Theorems.hex_45.hex_e4.Thm_GlobalTheory_LKCount_OrbKProd_oTerm_prod
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_48.hex_50.Thm_GlobalTheory_BCT_OrbProd_dcPair_bij
import Theorems.hex_a0.hex_dc.Thm_GlobalTheory_BCT_OrbProd_twCent_prod
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.LKCount GlobalTheory.LKCount.OrbKProd
open GlobalTheory.BCT GlobalTheory.BCT.OrbProd
namespace GlobalTheory.LKCount.OrbKProd
theorem _root_.solution : ∀ {G₁ G₂ : Type} [Group G₁] [Group G₂] [TopologicalSpace G₁] [TopologicalSpace G₂] [IsTopologicalGroup G₁] [IsTopologicalGroup G₂] [T2Space G₁] [T2Space G₂] (θ₁ : G₁ →* G₁) (θ₂ : G₂ →* G₂) (K₁ : Subgroup G₁) (K₂ : Subgroup G₂) (δ₁ : G₁) (δ₂ : G₂) (f₁ : G₁ → ℂ) (f₂ : G₂ → ℂ), Continuous θ₁ → Continuous θ₂ → IsCompact (K₁ : Set G₁) → IsOpen (K₁ : Set G₁) → IsCompact (K₂ : Set G₂) → IsOpen (K₂ : Set G₂) → (∀ k ∈ K₁, ∀ y, f₁ (k⁻¹ * y * θ₁ k) = f₁ y) → (∀ k ∈ K₂, ∀ y, f₂ (k⁻¹ * y * θ₂ k) = f₂ y) → (∀ t ∈ GlobalTheory.BCT.twCent θ₁ δ₁, vol (GlobalTheory.BCT.twCent θ₁ δ₁ ⊓ K₁) ((GlobalTheory.BCT.twCent θ₁ δ₁ ⊓ K₁).map (MulAut.conj t).toMonoidHom) = 1) → (∀ t ∈ GlobalTheory.BCT.twCent θ₂ δ₂, vol (GlobalTheory.BCT.twCent θ₂ δ₂ ⊓ K₂) ((GlobalTheory.BCT.twCent θ₂ δ₂ ⊓ K₂).map (MulAut.conj t).toMonoidHom) = 1) → orbK (θ₁.prodMap θ₂) (K₁.prod K₂) (δ₁, δ₂) (fun x => f₁ x.1 * f₂ x.2) = orbK θ₁ K₁ δ₁ f₁ * orbK θ₂ K₂ δ₂ f₂ := by
  intro G₁ G₂ _ _ _ _ _ _ _ _ θ₁ θ₂ K₁ K₂ δ₁ δ₂ f₁ f₂ _ _ hK₁c hK₁o hK₂c hK₂o hf₁ hf₂ hv₁ hv₂
  unfold orbK
  rw [orbC_eq, orbC_eq, orbC_eq, twCent_prod]
  have hz : ∀ z, oTerm (θ₁.prodMap θ₂) (K₁.prod K₂) ((twCent θ₁ δ₁).prod (twCent θ₂ δ₂) ⊓ K₁.prod K₂) (δ₁, δ₂)
      (fun y => f₁ y.1 * f₂ y.2)
      (Quotient.out (Equiv.ofBijective _ (dcPair_bij (twCent θ₁ δ₁) K₁ (twCent θ₂ δ₂) K₂) z)) =
      oTerm θ₁ K₁ (twCent θ₁ δ₁ ⊓ K₁) δ₁ f₁ (Quotient.out z.1) *
        oTerm θ₂ K₂ (twCent θ₂ δ₂ ⊓ K₂) δ₂ f₂ (Quotient.out z.2) := by
    intro z
    obtain ⟨a, b, ha, hb, e⟩ := DoubleCoset.mk_out_eq_mul ((twCent θ₁ δ₁).prod (twCent θ₂ δ₂)) (K₁.prod K₂)
      (Quotient.out z.1, Quotient.out z.2)
    rw [Subgroup.mem_prod] at ha hb
    have e2 : Quotient.out (Equiv.ofBijective _ (dcPair_bij (twCent θ₁ δ₁) K₁ (twCent θ₂ δ₂) K₂) z) =
        (a.1 * Quotient.out z.1 * b.1, a.2 * Quotient.out z.2 * b.2) := e
    rw [e2, oTerm_prod, oTerm_inv θ₁ K₁ δ₁ f₁ hK₁c hK₁o hf₁ hv₁ ha.1 hb.1,
      oTerm_inv θ₂ K₂ δ₂ f₂ hK₂c hK₂o hf₂ hv₂ ha.2 hb.2]
  have hq := finsum_comp_equiv (Equiv.ofBijective _ (dcPair_bij (twCent θ₁ δ₁) K₁ (twCent θ₂ δ₂) K₂))
    (f := fun q => oTerm (θ₁.prodMap θ₂) (K₁.prod K₂) ((twCent θ₁ δ₁).prod (twCent θ₂ δ₂) ⊓ K₁.prod K₂) (δ₁, δ₂)
      (fun y => f₁ y.1 * f₂ y.2) (Quotient.out q))
  rw [← hq, finsum_congr hz]
  exact finsum_prod_mul (fun q => oTerm θ₁ K₁ (twCent θ₁ δ₁ ⊓ K₁) δ₁ f₁ (Quotient.out q))
    (fun q => oTerm θ₂ K₂ (twCent θ₂ δ₂ ⊓ K₂) δ₂ f₂ (Quotient.out q))
end GlobalTheory.LKCount.OrbKProd
