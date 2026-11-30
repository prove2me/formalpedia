-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT.lead_F_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:49:50.428103+00:00
-- url     : https://prove2.me/submissions/979445f8-5ff9-4393-af66-0860e540a5d3

import Mathlib
import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_4c.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_QpEqUnit
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Definitions.hex_70.hex_82.Def_Formalism_SharpRestriction_LevelLetterCocycles_CardBasisEq
import Definitions.hex_10.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerMemDeltaInvariants
import Definitions.hex_51.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqZeroOfPowDvd
import Definitions.hex_3a.hex_72.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmaDN0OfAdmits
import Definitions.hex_66.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_EvaluationAtUniformizerPower
import Theorems.hex_17.hex_39.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_BT_isBas_letter
import Theorems.hex_28.hex_83.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_DT_evaluation_at_uniformizer_power
import Theorems.hex_06.hex_45.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_DT_levA_Yp
import Theorems.hex_6d.hex_9b.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_DT_cv_lead
import Theorems.hex_84.hex_7b.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_DT_coeff_X_pow_mul_lt
import Theorems.hex_bb.hex_d6.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_Sh_DT_levN_smul__d9bcff92975a
import Theorems.hex_ac.hex_5d.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_DT_levN_sum_smul
import Theorems.hex_be.hex_75.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_DT_lev_Q_pow
import Theorems.hex_88.hex_d0.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_DT_lead_F
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_92.hex_fa.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_NinQ_levN_letE
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_df.hex_2d.Thm_Formalism_MainNotions_UnusedSlot80_LevR_levN_letE
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_9e.hex_ec.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_NinQ__D_smulA_0a30ff465791
import Theorems.hex_66.hex_ea.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatPW__A_pow_letE_6113d445d68d
import Theorems.hex_23.hex_98.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
import Theorems.hex_5f.hex_a6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_sub
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_toDV
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Classical PowerSeries
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.Sh Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.MainNotions.CrystallineLiftingInputs (DL pullJ)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT
theorem _root_.solution (hR : BT.Ring9 W) (hA : Formalism.MainNotions.LiftingTheory.CaseA W) (T : LocLat G Qp LL O) (i : ZMod n) (ζ : LL)
    (hζ : IsPrimitiveRoot ζ PD.p)
    (hA1 : ∀ (x : ↥(W.N T)) (k : ℕ) (hk : W.Q ^ k • W.φD T x ∈ W.N T) (j : ℤ),
      W.levN T i ζ ⟨_, hk⟩ j ∈ Formalism.MainNotions.DeltaInvariantLattices.ιDi W T i ∧ (j < k → W.levN T i ζ ⟨_, hk⟩ j = 0))
    (hA2 : Submodule.span LL {w | ∃ (x : ↥(W.N T)) (k : ℕ) (hk : W.Q ^ k • W.φD T x ∈ W.N T),
      w = W.levN T i ζ ⟨_, hk⟩ k} = Formalism.MainNotions.DeltaInvariantLattices.ιDi W T i)
    {R : ℕ} (b : Fin R → W.DD T) (hb : ∀ m, b m ∈ W.NΔ T)
    (huniq : ∀ x ∈ W.N T, ∃! a : Fin R → LetA O n, x = ∑ j, a j • b j)
    (hΔ : ∀ x ∈ W.NΔ T, ∃ a : Fin R → LetA O n, (∀ j, a j ∈ W.AΔ) ∧ x = ∑ j, a j • b j)
    {r : ℕ} (e' : Fin r → W.DD T) (he' : IsBas W T (i - 1) e') (M : ℕ)
    (hmem : ∀ k, Formalism.MainNotions.LiftingTheory.qp W ^ M • W.φD T (e' k) ∈ W.N T) :
    Formalism.MainNotions.DeltaInvariantLattices.ιDi W T i ≤ Submodule.span LL (Set.range fun k => W.levN T i ζ ⟨_, hmem k⟩ M) := by
  have hs : W.s = 1 := hA.2.1
  obtain ⟨uq, huq, hlq⟩ := levA_Yp W hR hA i ζ hζ
  have hlqp : W.lev i ζ (Formalism.MainNotions.LiftingTheory.qp W) = uq * X := by
    rw [← hlq, levA, AlgHom.comp_apply, evaluation_at_uniformizer_power]
  have huq0 : constantCoeff uq ≠ 0 := fun h0 => (PowerSeries.isUnit_iff_constantCoeff.1 huq).ne_zero h0
  have hb' := BT.isBas_letter W hR T b hb huniq hΔ (i - 1)
  rw [← hA2, Submodule.span_le]
  rintro w ⟨x, k', hk, rfl⟩
  set Sp := Submodule.span LL (Set.range fun k => W.levN T i ζ ⟨_, hmem k⟩ M) with hSp

  obtain ⟨a, ha, -⟩ := huniq x x.2
  choose Gm hGm using fun j => (he'.2 _ (hb'.1 j).1 (hb'.1 j).2).exists
  set β : Fin r → LetA O n := fun k => ∑ j, a j * at0 W (Gm j k) with hβ
  have c1 : (letE (i - 1) : LetA O n) • (x : W.DD T) = ∑ k, β k • e' k := by
    conv_lhs => rw [ha]
    rw [Finset.smul_sum]
    simp_rw [smul_comm (letE (i - 1) : LetA O n), hGm, Finset.smul_sum, smul_smul, hβ, Finset.sum_smul]
    rw [Finset.sum_comm]
  have hφl : W.φA (letE (i - 1) : LetA O n) = letE i := by
    have := Formalism.MainNotions.UnusedSlot80.SatPW.φA_pow_letE W (i - 1) 1
    rw [pow_one, show i - 1 + ((1 : ℕ) : ZMod n) = i by push_cast; ring] at this
    exact this
  have c2 : (letE i : LetA O n) • (W.Q ^ k' • W.φD T x) =
      ∑ k, (W.Q ^ k' * W.φA (β k)) • W.φD T (e' k) := by
    rw [smul_comm, ← hφl, ← Formalism.MainNotions.RamifiedCoefficientChains.S9.NinQ.φD_smulA W T, c1, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Formalism.MainNotions.RamifiedCoefficientChains.S9.NinQ.φD_smulA W T, smul_smul]
  have hYi : (letE i : LetA O n) • (W.Q ^ k' • W.φD T x) ∈ W.N T := (W.N T).smul_mem _ hk
  have hlevY : W.levN T i ζ ⟨_, hYi⟩ = W.levN T i ζ ⟨_, hk⟩ :=
    Formalism.MainNotions.RamifiedCoefficientChains.S9.NinQ.levN_letE W T i ζ ⟨_, hk⟩ hYi
  have c3 : Formalism.MainNotions.LiftingTheory.qp W ^ M • (⟨_, hYi⟩ : ↥(W.N T)) =
      ∑ k, (W.Q ^ k' * W.φA (β k)) • (⟨_, hmem k⟩ : ↥(W.N T)) := by
    apply Subtype.ext
    simp only [SetLike.val_smul, Submodule.coe_sum]
    rw [c2, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_comm]
  have c4 := congrArg (fun z => W.levN T i ζ z ((k' : ℤ) + M)) c3
  rw [levN_smul', hlevY, levN_sum_smul] at c4
  have hv := fun j => hA1 x k' hk j
  rw [cv_lead _ _ (k' : ℤ) (fun j hj => (hv j).2 hj) M (fun j hj => by
    rw [map_pow, hlqp, mul_pow, mul_comm]; exact coeff_X_pow_mul_lt M j hj _)] at c4
  have hcoef : coeff M (W.lev i ζ (Formalism.MainNotions.LiftingTheory.qp W ^ M)) = constantCoeff uq ^ M := by
    rw [map_pow, hlqp, mul_pow, mul_comm, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow]
  rw [hcoef] at c4
  beta_reduce at c4
  have hrhs : ∑ k, cv (W.lev i ζ (W.Q ^ k' * W.φA (β k))) (W.levN T i ζ ⟨_, hmem k⟩) ((k' : ℤ) + M) ∈ Sp := by
    refine Submodule.sum_mem _ fun k _ => ?_
    obtain ⟨u', hu'⟩ := lev_Q_pow W hs i ζ hζ k'
    rw [add_comm, cv_lead _ _ (M : ℤ) (fun j hj => (lead_F W hR hA T i ζ hζ hA1 e' (fun k => (he'.1 k).1)
      M hmem k j).1 hj) k' (fun j hj => by rw [map_mul, hu', mul_assoc]; exact coeff_X_pow_mul_lt k' j hj _)]
    exact Sp.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩)
  rw [← c4] at hrhs
  have hne : constantCoeff uq ^ M ≠ 0 := pow_ne_zero _ huq0
  have := Sp.smul_mem (constantCoeff uq ^ M)⁻¹ hrhs
  rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
  exact this
end Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT
