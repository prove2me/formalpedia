-- Prove2me | solution 1 for GlobalTheory.SWLink.height
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T01:30:05.685508+00:00
-- url     : https://prove2.me/submissions/4a60941c-38d4-45eb-94f3-503e6cf49800

import Mathlib
import Definitions.hex_04.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnramBridgeHolds
import Definitions.hex_22.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPtAnti
import Definitions.hex_04.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactFundamentalSetStatement
import Definitions.hex_39.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchACompCoordEq
import Definitions.hex_80.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictsToQuadraticSignPowOfRestrictsToQuadrati
import Definitions.hex_8e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CosetSumAlongMulEquivSubgroups
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_b9.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittChangeBasisUnitaryIsoStatement
import Definitions.hex_3c.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelParabolicChartLeviBlockStatement
import Definitions.hex_bc.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCompactUnderWittChartStatement
import Definitions.hex_83.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryGroupConjHermitianAutomorphismsStatement
import Definitions.hex_c2.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxBasisAdaptedCoordinatesStatement
import Definitions.hex_d8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TamagawaMeasureMatrixAdelesStatement
import Definitions.hex_d2.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationSeesawSchwartzStatement
import Definitions.hex_6c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarAverageFundamentalDomainDescentStatement
import Definitions.hex_bf.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermNDNegGram
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_59.hex_ec.Thm_GlobalTheory_Doubling_IwasawaOf_hgtOf_mul
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_af.hex_81.Thm_GlobalTheory_Frames_NonzeroGenerates_exists_mul
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_a9.hex_dd.Thm_GlobalTheory_SectionRingIso_exists_mul
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_bc.hex_7c.Thm_GlobalTheory_StdUnn_Iwasawa_exists_mul
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_01.hex_26.Thm_GlobalTheory_ThetaAct_exists_mul
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_84.hex_61.Thm_GlobalTheory_WeilMul_exists_mul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.SWLit
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (UA incM ratU)
open GlobalTheory.WeilM (Darboux symp schA thetaSum UG)
open GlobalTheory.SiegelFormula (coord)
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SWLink
variable {D : D7} {n : ℕ} {V : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {χ : (AE D)ˣ →* Circle} {θ : InfFam D}
  {μ : Measure (Mx D V.rank n)} {ω : StdUnn.G D n →* Module.End ℂ (schwartzA θ V.rank n)}
  {J : Matrix (Fin n) (Fin n) D.host.E} {J₂ : Matrix (Fin (n + n)) (Fin (n + n)) D.host.E}
  {T : GL (Fin (n + n)) D.host.E} {κ : UD D J₂ ≃* StdUnn.G D n} {ι : UD D (-V.gram) ≃ₜ* GA D V} {d : ℕ}
  {ε : Module.Basis (Fin d) D.host.F D.host.E} {co : Dbx V J₂ d}
  {om : UD D (-V.gram) × UD D J₂ →* Module.End ℂ ((Fin V.rank × Fin n × Fin d → AF D.host.F) → ℂ)}
namespace GlobalTheory.SWLink
theorem _root_.solution {K : Subgroup (UD D J₂)} {H : StdUnn.G D n → ℝ≥0} (hH : StdUnn.IsHeight H)
    (hP : ∀ g : UD D J₂, g ∈ siegelOf finSumFinEquiv (uinc D J₂) ↔ κ g ∈ StdUnn.P D n)
    (ha : ∀ p : siegelOf finSumFinEquiv (uinc D J₂),
      StdUnn.blkA (StdUnn.mat (κ p)) = (leviOf finSumFinEquiv (uinc D J₂) p).1)
    (hK : ∀ g : UD D J₂, g ∈ K ↔ κ g ∈ StdUnn.K D n) :
    IwasawaOf finSumFinEquiv (uinc D J₂) (absA D) K ∧ ∀ g, hgtOf finSumFinEquiv (uinc D J₂) (absA D) K g = H (κ g) := by
  have h1 : ∀ (p : siegelOf finSumFinEquiv (uinc D J₂)), ∀ k ∈ K,
      H (κ (p * k)) = absA D (aOf finSumFinEquiv (uinc D J₂) p) := fun p k hk => by
    rw [map_mul]
    exact hH _ ((hP p).1 p.2) _ (ha p) _ ((hK k).1 hk)
  have h2 : IwasawaOf finSumFinEquiv (uinc D J₂) (absA D) K := by
    refine ⟨fun g => ?_, fun p hp => ?_⟩
    · obtain ⟨p, hp, k, hk, e⟩ := GlobalTheory.StdUnn.Iwasawa.exists_mul D n (κ g)
      refine ⟨⟨κ.symm p, (hP _).2 (by rwa [κ.apply_symm_apply])⟩, κ.symm k, (hK _).2 (by rwa [κ.apply_symm_apply]), ?_⟩
      rw [← map_mul, ← e, κ.symm_apply_apply]
    · have e1 := h1 p 1 (one_mem K)
      have e2 := h1 1 p hp
      rw [mul_one] at e1
      rw [OneMemClass.coe_one, one_mul, map_one, map_one] at e2
      exact e1.symm.trans e2
  refine ⟨h2, fun g => ?_⟩
  obtain ⟨p, k, hk, rfl⟩ := h2.1 g
  rw [h2.hgtOf_mul p hk, h1 p k hk]
end GlobalTheory.SWLink
