-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThTot.Orb.exists_supp_clopen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T10:19:05.008322+00:00
-- url     : https://prove2.me/submissions/5373c90b-7a8d-4a0a-9151-a8e821e1fb28

import Mathlib
import Definitions.hex_c7.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTranslateSchwartzMajorant
import Definitions.hex_64.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceConjTransposeMulSelf
import Definitions.hex_3d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HypsSatisfiable
import Definitions.hex_a9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GaussianIsSchwartzFunction
import Definitions.hex_19.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsClopenCompactNbhdZero
import Definitions.hex_5a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2
import Definitions.hex_1b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LatHatOpenAndContinuous
import Definitions.hex_d0.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrbitMajorant
import Theorems.hex_f1.hex_7b.Thm_GlobalTheory_CompanionTheory_ThTot_Orb_mm_inv
import Theorems.hex_06.hex_7d.Thm_GlobalTheory_CompanionTheory_ThTot_Orb_topRing
import Theorems.hex_7b.hex_9f.Thm_GlobalTheory_CompanionTheory_ThTot_Orb_hom_sum
import Theorems.hex_5b.hex_85.Thm_GlobalTheory_CompanionTheory_ThTot_Orb_exists_clopen_superset
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_29.hex_d3.Thm_GlobalTheory_Eis_Conv_Bdd_comp
import Theorems.hex_0d.hex_42.Thm_GlobalTheory_Eis_Conv_Bdd_prod
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_d0.hex_e1.Thm_GlobalTheory_Member_continuous_finPart
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9f.hex_3e.Thm_GlobalTheory_SplitCentral_hmul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_83.hex_9c.Thm_GlobalTheory_WeilTieCompare_topRing
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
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
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn GlobalTheory.CompanionTheory.ThTot
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThTot GlobalTheory.CompanionTheory.ThTot.Orb
variable {D : D7}
namespace GlobalTheory.CompanionTheory.ThTot.Orb
theorem _root_.solution {n : ℕ} (g : (Fin (V1 D).rank → Fin n → Af D.host.F ⊗[D.host.F] D.host.E) → ℂ)
    (hg : HasCompactSupport g) (A₂ : Set (Mx D n n)) (hA₂ : IsCompact A₂) :
    ∃ U : Set (Fin (V1 D).rank → Fin n → Af D.host.F ⊗[D.host.F] D.host.E), IsClopen U ∧ IsCompact U ∧
      (0 : Fin (V1 D).rank → Fin n → Af D.host.F ⊗[D.host.F] D.host.E) ∈ U ∧
      ∀ (a : GL (Fin n) (AE D)), (a⁻¹).1 ∈ A₂ → ∀ y : Mx D (V1 D).rank n,
        g (fun i j => finPart D ((mm y a.1) i j)) ≠ 0 → (fun i j => finPart D (y i j)) ∈ U := by
  haveI := topRing (D := D)
  let fp : Mx D n n → (Fin n → Fin n → Af D.host.F ⊗[D.host.F] D.host.E) := fun b i j => finPart D (b i j)
  have hfp : Continuous fp := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact (GlobalTheory.Member.continuous_finPart D).comp ((continuous_apply j).comp (continuous_apply i))
  let mulF : (Fin (V1 D).rank → Fin n → Af D.host.F ⊗[D.host.F] D.host.E) ×
      (Fin n → Fin n → Af D.host.F ⊗[D.host.F] D.host.E) → (Fin (V1 D).rank → Fin n → Af D.host.F ⊗[D.host.F] D.host.E) :=
    fun p i j => ∑ k, p.1 i k * p.2 k j
  have hmul : Continuous mulF := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    refine continuous_finset_sum _ fun k _ => ?_
    fun_prop
  have hT : IsCompact (mulF '' (tsupport g ×ˢ (fp '' A₂))) :=
    (hg.isCompact.prod (hA₂.image hfp)).image hmul
  obtain ⟨U, hc, hk, h0, hsub⟩ := exists_clopen_superset _ hT
  refine ⟨U, hc, hk, h0, fun a ha y hy => hsub ?_⟩
  refine ⟨(_, fp (a⁻¹).1), ⟨subset_tsupport g hy, ⟨_, ha, rfl⟩⟩, ?_⟩
  funext i j
  have hy' : y = mm (mm y a.1) (a⁻¹).1 := (mm_inv y a).symm
  show ∑ k, finPart D ((mm y a.1) i k) * finPart D ((a⁻¹).1 k j) = finPart D (y i j)
  conv_rhs => rw [hy']
  have e : (mm (mm y a.1) (a⁻¹).1) i j = ∑ k, (mm y a.1) i k * (a⁻¹).1 k j := Matrix.mul_apply
  rw [e, hom_sum]
  exact Finset.sum_congr rfl fun k _ => (RingHom.map_mul _ _ _).symm
end GlobalTheory.CompanionTheory.ThTot.Orb
