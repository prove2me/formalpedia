-- Prove2me | solution 1 for GlobalTheory.QRed.side_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:31:31.601977+00:00
-- url     : https://prove2.me/submissions/67cb6404-7659-4406-82d6-e7a7cc098ebf

import Mathlib
import Definitions.hex_f5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ValQOfValQr
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_f4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupClosedEmbeddingIntegralStatement
import Definitions.hex_ae.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodLocalGroupsNormalFramesSplitPlaceStatement
import Definitions.hex_cb.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalInvariantIntegralsSymmetricHaarSubgroupsStatement
import Definitions.hex_e6.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacuaStatement
import Definitions.hex_af.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralQuotientEqIntegralFactorQuotient
import Definitions.hex_a8.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCompactOpenLatticeStabilizerAtPlaces
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_e8.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_T2SpaceCmHostAdeles
import Definitions.hex_2c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentAnisotropicProjectionEqOne
import Definitions.hex_04.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodGroupsReduceSplitPlaceFamilySucc
import Theorems.hex_00.hex_f0.Thm_GlobalTheory_QRed_side_abs
import Theorems.hex_55.hex_c8.Thm_GlobalTheory_QRed_off_of_not
import Theorems.hex_3b.hex_e8.Thm_GlobalTheory_QRed_IsLocGrp_exists_equiv
import Theorems.hex_6d.hex_ee.Thm_GlobalTheory_QRed_IsLocSub_closed
import Theorems.hex_f9.hex_0b.Thm_GlobalTheory_QRed_IsLocSub_mul_mem_iff
import Theorems.hex_a5.hex_db.Thm_GlobalTheory_QRed_exists_haar_sub
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_ba.hex_e7.Thm_Formalism_L2_Col_KernelArgumentHypothesisScalar_prod
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_4d.hex_06.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_hs1
import Theorems.hex_4e.hex_7d.Thm_Formalism_L2_Th1_E_Power_closed
import Theorems.hex_f5.hex_cf.Thm_Formalism_L2_Th1_F_EndoZ_T_prod
import Theorems.hex_55.hex_1b.Thm_Formalism_LogVandermondeBounds_product_first_zeroth_parts_exists_equiv
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_1b.hex_1b.Thm_GlobalTheory_FinPl_KOpen_isClosed_grpAt
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_31.hex_3e.Thm_GlobalTheory_Mem_AdelicGroupTop_adelic_unitary_topology
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_f7.hex_3f.Thm_GlobalTheory_Mem_CovolTransport_exists_equiv
import Theorems.hex_ee.hex_5d.Thm_GlobalTheory_Mem_InfGroup_exists_equiv
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_b7.hex_d6.Thm_GlobalTheory_SplitFlip_haarVol_self
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_95.hex_e6.Thm_GlobalTheory_ThetaAct_exists_equiv
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_a0.hex_33.Thm_GlobalTheory_ThetaConj_ProdLin_Rel_prod
import Theorems.hex_08.hex_4d.Thm_GlobalTheory_WeilTieCompare_exists_equiv
import Theorems.hex_e6.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_c1
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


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
open GlobalTheory.QVal GlobalTheory.FinPl
noncomputable section
open GlobalTheory GlobalTheory.QRed
variable {D : D7}
variable {k Y : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [Fintype Y] [DecidableEq Y]
variable {V : HSp D} {w : Pl D} {gl : GL Y k →* GA D V}
variable [MeasurableSpace k] [BorelSpace k]
variable {R : Subgroup (GA D V)} {R₀ : Subgroup (GL Y k)}
namespace GlobalTheory.QRed
theorem _root_.solution (h : IsLocGrp V w gl) (hR : IsLocSub w gl R R₀) {P P' : Pl D → Prop} (hP : ∀ v, P v ↔ w = v ∨ P' v)
    (hw : ¬ P' w) (U U' : GA D V → Prop) (hU : ∀ x ∈ grpAt V P', ∀ g, U (x * gl g) ↔ U' x ∧ g ∈ KO k Y)
    (μ : Measure (grpAt V P)) (ρ : Measure (R.subgroupOf (grpAt V P))) (hμ : μ.IsHaarMeasure) (hρ : ρ.IsHaarMeasure)
    (h1 : μ {x | U x.1} = 1) (h2 : ρ {x | U x.1.1} = 1) :
    ∃ (μ' : Measure (grpAt V P')) (ρ' : Measure (R.subgroupOf (grpAt V P'))) (m : Measure (GL Y k)) (s : Measure R₀)
      (p : Measure ((R.subgroupOf (grpAt V P')).prod R₀)) (e : (grpAt V P' × GL Y k) ≃ grpAt V P),
      μ'.IsHaarMeasure ∧ ρ'.IsHaarMeasure ∧ μ' {x | U' x.1} = 1 ∧ ρ' {x | U' x.1.1} = 1 ∧ m.IsHaarMeasure ∧ m (KO k Y) = 1 ∧
      s.IsHaarMeasure ∧ s {x | x.1 ∈ KO k Y} = 1 ∧ s.IsInvInvariant ∧ p.map (Subgroup.prodEquiv _ _) = ρ'.prod s ∧
      (∀ x, (e x : GA D V) = x.1.1 * gl x.2) ∧
      ∀ (f : grpAt V P → ℂ) (z : ℂ), IsQuotIntL1 p (μ'.prod m) (fun x => f (e x)) z → IsQuotIntL1 ρ μ f z := by
  obtain ⟨i1, i2, i3, i4, i5, -⟩ := GlobalTheory.Mem.AdelicGroupTop.adelic_unitary_topology D V
  haveI := (GlobalTheory.FinPl.KOpen.isClosed_grpAt V P').locallyCompactSpace
  haveI : BorelSpace (GL Y k) := GlobalTheory.SplitFlip.borel_GL
  have c1 : IsClosed ((R.subgroupOf (grpAt V P') : Subgroup _) : Set (grpAt V P')) := hR.1.preimage continuous_subtype_val
  haveI := c1.locallyCompactSpace
  haveI := (hR.closed h).locallyCompactSpace
  obtain ⟨e, he⟩ := h.exists_equiv hP hw
  have hm : ∀ a b, e (a, b) ∈ R.subgroupOf (grpAt V P) ↔ a ∈ R.subgroupOf (grpAt V P') ∧ b ∈ R₀ := fun a b => by
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, he]
    exact hR.mul_mem_iff h (off_of_not hw a.2) b
  obtain ⟨s, hs, hs1⟩ := exists_haar_sub (hR.closed h)
  have hm1 : GlobalTheory.SplitFlip.haarVol (KO k Y) (KO k Y) = 1 := GlobalTheory.SplitFlip.haarVol_self GlobalTheory.SplitFlip.isOpen_KO le_rfl
  have hU' : ∀ a b, U (e (a, b)).1 ↔ U' a.1 ∧ b ∈ KO k Y := fun a b => by rw [he]; exact hU a.1 a.2 b
  obtain ⟨μ', ρ', p, a1, a2, a3, a4, a5, a6⟩ := side_abs e c1 (hR.closed h) hm (UA := {x | U' x.1}) (UB := KO k Y)
    (UP := {x | U x.1}) hU' μ ρ _ s hμ hρ GlobalTheory.SplitFlip.isHaarMeasure_haarVol_KO hs h1 h2 hm1 hs1
  exact ⟨μ', ρ', _, s, p, e.toEquiv, a1, a2, a3, a4, GlobalTheory.SplitFlip.isHaarMeasure_haarVol_KO, hm1, hs, hs1, hR.2.2.2 s hs hs1, a5, he, a6⟩
end GlobalTheory.QRed
