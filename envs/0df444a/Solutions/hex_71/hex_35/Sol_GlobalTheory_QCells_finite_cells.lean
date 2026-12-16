-- Prove2me | solution 1 for GlobalTheory.QCells.finite_cells
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:48:27.197243+00:00
-- url     : https://prove2.me/submissions/f4d14e9e-ccf1-48e0-9ff1-def6f9d8a1ef

import Mathlib
import Definitions.hex_f5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ValQOfValQr
import Definitions.hex_ee.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceDoubleStepFinitelyManyCellsUniformProoStatement
import Definitions.hex_f4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupClosedEmbeddingIntegralStatement
import Definitions.hex_ae.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodLocalGroupsNormalFramesSplitPlaceStatement
import Definitions.hex_c4.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalSchrodingerModelUniqTransportExistsStatement
import Definitions.hex_c8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisOFinsetSum
import Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitarySupportedSplitPlacesEqProdLocalParts
import Definitions.hex_ef.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryAdelicTrivialAtPlacesSubgroupAntitone
import Definitions.hex_61.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryFiniteAdelicGroupSplitFinitePlaceSet
import Definitions.hex_90.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLatticeStabilizerTwistAndLevelAway
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_1b.hex_38.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SingleMemIdAt
import Definitions.hex_a5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleThetaStepIntegrandFiniteDoubleCosets
import Theorems.hex_db.hex_a3.Thm_GlobalTheory_QCells_cells_prod
import Theorems.hex_5d.hex_f3.Thm_GlobalTheory_QCells_gl_mem_at
import Theorems.hex_cf.hex_d2.Thm_GlobalTheory_QCells_gl_mem_off
import Theorems.hex_50.hex_7a.Thm_GlobalTheory_QCells_gl_comm
import Theorems.hex_06.hex_b1.Thm_GlobalTheory_QCells_exists_prod
import Theorems.hex_aa.hex_5a.Thm_GlobalTheory_QCells_cells_first
import Theorems.hex_ed.hex_30.Thm_GlobalTheory_QCells_cells_second
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_eb.hex_a3.Thm_Formalism_FourierDecayAlt_P_RootChangeOfVariables_jac
import Theorems.hex_64.hex_ef.Thm_Formalism_FourierDecayAlt_P_Ux10_pint
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_ba.hex_e7.Thm_Formalism_L2_Col_KernelArgumentHypothesisScalar_prod
import Theorems.hex_f5.hex_cf.Thm_Formalism_L2_Th1_F_EndoZ_T_prod
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_54.hex_4c.Thm_GlobalTheory_FlatColLaw_xi_ne
import Theorems.hex_c1.hex_48.Thm_GlobalTheory_FlatRow_hz_ne
import Theorems.hex_fd.hex_1c.Thm_GlobalTheory_FlatRow_xi_ne
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_ae.hex_82.Thm_GlobalTheory_LocChar_xi_ne
import Theorems.hex_0d.hex_9c.Thm_GlobalTheory_LocMod_Witness_exists_prod
import Theorems.hex_45.hex_00.Thm_GlobalTheory_LocMod_Witness_hz_ne
import Theorems.hex_68.hex_a6.Thm_GlobalTheory_LocMod_Witness_xi_ne
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_33.hex_b9.Thm_GlobalTheory_T_periodLocalGroups_normalFrames_splitPlace
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_a0.hex_33.Thm_GlobalTheory_ThetaConj_ProdLin_Rel_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl ValuativeRel
open GlobalTheory.PosOne (toOne Covers TriPos)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ RFJ)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.QCells
open GlobalTheory.QVal GlobalTheory.FinPl
set_option maxHeartbeats 1000000
namespace GlobalTheory.QCells
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∀ (σ : ℕ) (S : Dbl2 ψ σ) (r : ℕ) (Q : Fin (r + 1) → QStep S), Function.Injective (fun i => (Q i).q.v) → ∀ c₁ c₂ f₁ f₂ φ f g h₁ h₂, Hyps Q c₁ c₂ f₁ f₂ φ f g h₁ h₂ → (∃ T : Finset (grpAt S.J.W (places fun i => Q i.succ) × GL ((Q 0).n₁ ⊕ Fin ((Q 0).c + 1 + 1)) (Q 0).k), ∀ x y, pint Q c₁ c₂ f₁ f₂ φ f g h₁ h₂ x y ≠ 0 → ∃ t ∈ T, ∃ r ∈ ((jacGrp S.J.d).subgroupOf (grpAt S.J.W (places fun i => Q i.succ))).prod (RFJ (Q 0).k (Q 0).n₁ ((Q 0).c + 1 + 1) (σ + 1)), ∃ κ ∈ (levJ fun i => Q i.succ).prod (Q 0).L₁.J, x = r * t * κ) ∧ ∀ x, ∃ T : Finset (grpAt S.B'.V (places fun i => Q i.succ) × GL ((Q 0).n₂ ⊕ Fin ((Q 0).c + 1)) (Q 0).k), ∀ y, pint Q c₁ c₂ f₁ f₂ φ f g h₁ h₂ x y ≠ 0 → ∃ t ∈ T, ∃ r ∈ ((besGrp S.B'.d S.B'.o).subgroupOf (grpAt S.B'.V (places fun i => Q i.succ))).prod (R (Q 0).k (Q 0).n₂ ((Q 0).c + 1) (σ + 1)), ∃ κ ∈ (levB fun i => Q i.succ).prod (Q 0).L₂.J, y = r * t * κ := by
  intro D ψ hψ σ S r Q hinj c₁ c₂ f₁ f₂ φ f g h₁ h₂ hH
  have hinj' : Function.Injective fun i : Fin r => (Q i.succ).q.v := fun i j h => Fin.succ_injective _ (hinj h)
  refine ⟨?_, fun x => ?_⟩
  · obtain ⟨T, hT⟩ := cells_prod _ (fun i => (Q i).gl₁) (fun i => grpOff S.J.W (· = (Q i).q.v))
      (gl_mem_off (fun i => (Q i).q) (fun i => (Q i).F.G₁) _ hinj fun i => (Q i).loc₁)
      (gl_comm (fun i => (Q i).q) (fun i => (Q i).F.G₁) _ fun i => (Q i).loc₁) (grpAt S.J.W (places fun i => Q i.succ))
      (fun i => gl_mem_at (fun i => (Q i).q) (fun i => (Q i).F.G₁) _ (fun i => (Q i).loc₁) i.succ ⟨i, rfl⟩)
      (exists_prod (fun i : Fin r => (Q i.succ).q) (fun i => (Q i.succ).F.G₁) _ hinj' fun i => (Q i.succ).loc₁)
      (jacGrp S.J.d) (fun i => (Q i).L₁.J) (RFJ (Q 0).k (Q 0).n₁ ((Q 0).c + 1 + 1) (σ + 1))
      (fun h => (((GlobalTheory.T.periodLocalGroups_normalFrames_splitPlace D (Q 0).k (Q 0).q (Q 0).n₁ ((Q 0).c + 1 + 1) (σ + 1)).1 S.J _ _ _ _ (Q 0).gl₁ (Nat.le_add_left 1 σ)
        (Q 0).F.s_ne (GlobalTheory.LocMod.Witness.hz_ne _ S.B) (Q 0).F.jac (Q 0).loc₁).1 h).1)
      (fun x => ∃ y, integrand Q c₁ c₂ f₁ f₂ φ f g h₁ h₂ x y ≠ 0) (cells_first hψ Q hinj hH)
    exact ⟨T, fun x y h => hT x ⟨_, h⟩⟩
  · exact cells_prod _ (fun i => (Q i).gl₂) (fun i => grpOff S.B'.V (· = (Q i).q.v))
      (gl_mem_off (fun i => (Q i).q) (fun i => (Q i).F.G₂) _ hinj fun i => (Q i).loc₂)
      (gl_comm (fun i => (Q i).q) (fun i => (Q i).F.G₂) _ fun i => (Q i).loc₂) (grpAt S.B'.V (places fun i => Q i.succ))
      (fun i => gl_mem_at (fun i => (Q i).q) (fun i => (Q i).F.G₂) _ (fun i => (Q i).loc₂) i.succ ⟨i, rfl⟩)
      (exists_prod (fun i : Fin r => (Q i.succ).q) (fun i => (Q i.succ).F.G₂) _ hinj' fun i => (Q i.succ).loc₂)
      (besGrp S.B'.d S.B'.o) (fun i => (Q i).L₂.J) (R (Q 0).k (Q 0).n₂ ((Q 0).c + 1) (σ + 1))
      (fun h => (((GlobalTheory.T.periodLocalGroups_normalFrames_splitPlace D (Q 0).k (Q 0).q (Q 0).n₂ ((Q 0).c + 1) σ).2 S.B' _ _ _ (Q 0).gl₂
        (mul_ne_zero (Q 0).F.s_ne (GlobalTheory.LocMod.Witness.xi_ne _)) (Q 0).F.bes' (Q 0).loc₂).1 h).1)
      (fun y => integrand Q c₁ c₂ f₁ f₂ φ f g h₁ h₂ (x.1.1 * (Q 0).gl₁ x.2) y ≠ 0) (cells_second hψ Q hinj hH _)
end GlobalTheory.QCells
