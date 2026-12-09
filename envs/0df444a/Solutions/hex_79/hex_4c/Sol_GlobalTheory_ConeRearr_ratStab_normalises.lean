-- Prove2me | solution 1 for GlobalTheory.ConeRearr.ratStab_normalises
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T18:42:22.289479+00:00
-- url     : https://prove2.me/submissions/c6d39ceb-bba3-465c-ab05-499eeec5cdd2

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatStab
import Definitions.hex_73.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarFundamentalDomainParabolicIntegral
import Definitions.hex_85.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingIntegralCountable
import Definitions.hex_76.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSeriesMeasurable
import Definitions.hex_33.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentNormalizerRational
import Definitions.hex_03.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviNormalisesUnip
import Definitions.hex_d0.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFundamentalDomainEqConstantTerm
import Definitions.hex_1f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarInvAndAutOfLattice
import Definitions.hex_28.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulVecMulVecMulVec
import Definitions.hex_ba.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralOfLintegral
import Theorems.hex_24.hex_b6.Thm_GlobalTheory_ConeRearr_rat_eigen
import Theorems.hex_e0.hex_8d.Thm_GlobalTheory_ConeRearr_plane_x_ne
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_bd.hex_09.Thm_GlobalTheory_LFun_ConjParam_inv_mem
import Theorems.hex_c8.hex_b4.Thm_GlobalTheory_LeviNormal_levi_normalises_unip
import Theorems.hex_b5.hex_2a.Thm_GlobalTheory_Mem_VolExists_mat_mul
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_7f.hex_76.Thm_GlobalTheory_RatLeviPlane_exists_ratLevi
import Theorems.hex_56.hex_d7.Thm_GlobalTheory_StabNormal_mat_inv_mul
import Theorems.hex_0e.hex_ee.Thm_GlobalTheory_StabNormal_mat_mul
import Theorems.hex_1a.hex_3f.Thm_GlobalTheory_StabNormal_stab_normalises_unip
import Theorems.hex_2d.hex_fc.Thm_GlobalTheory_VolPairExists_mat_mul
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallUnf
noncomputable section
open GlobalTheory GlobalTheory.ConeRearr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.ConeRearr
theorem _root_.solution {B : Base F E} {n₁ : ℕ} {X : Spc F E n} {X₁ : Spc F E n₁} {H : Plane E n n₁} {r s i₀ i₁ : ℕ}
    (hB : B.IsGood σ) (hX : X.IsHerm σ B r s) (hH : H.IsAdapted σ B X X₁ i₀ i₁) :
    ∀ γ ∈ ratStab σ X.J H.x, ∀ u ∈ unip σ X H, γ * u * γ⁻¹ ∈ unip σ X H := by
  rintro γ ⟨hr, l, hl⟩ u hu
  obtain ⟨ξ, rfl⟩ := rat_eigen (plane_x_ne hH) hr hl
  obtain ⟨m, hmr, hm⟩ := GlobalTheory.RatLeviPlane.exists_ratLevi F E σ B n n₁ X X₁ H r s i₀ i₁ hB hX hH ξ
  have hq : m⁻¹ * γ ∈ ratU σ X.J ⊓ Subgroup.closure {g : UA σ X.J | mat g *ᵥ incV F H.x = incV F H.x} := by
    refine Subgroup.mem_inf.2 ⟨mul_mem (inv_mem hmr) hr, Subgroup.subset_closure ?_⟩
    show mat (m⁻¹ * γ) *ᵥ _ = _
    rw [GlobalTheory.StabNormal.mat_mul, ← Matrix.mulVec_mulVec, hl, ← hm.1, Matrix.mulVec_mulVec, GlobalTheory.StabNormal.mat_inv_mul,
      Matrix.one_mulVec]
  have h1 := (GlobalTheory.StabNormal.stab_normalises_unip F E σ B n n₁ X X₁ H r s i₀ i₁ hX hH _ m hm _ hq).1 u hu
  have h2 := (GlobalTheory.LeviNormal.levi_normalises_unip F E σ n n₁ X X₁ H _ m hm _ h1).1
  convert h2 using 1
  group
end GlobalTheory.ConeRearr
