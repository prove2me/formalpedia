-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LevM.dg_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:37:48.436208+00:00
-- url     : https://prove2.me/submissions/e85f4689-987d-44e6-93fe-8af81fa1a8a8

import Definitions.hex_91.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelOneUniformizerCoeffVanish
import Definitions.hex_59.hex_f1.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfLevelZeroParts
import Definitions.hex_67.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelSeriesFirstFactorOrderOne
import Theorems.hex_28.hex_b5.Thm_Formalism_MainNotions_UnusedSlot80_LevM_LB_delta
import Theorems.hex_22.hex_05.Thm_Formalism_MainNotions_UnusedSlot80_LevM_Dg_of_mul
import Theorems.hex_03.hex_fd.Thm_Formalism_MainNotions_UnusedSlot80_LevM_LB_sum
import Theorems.hex_b1.hex_43.Thm_Formalism_MainNotions_UnusedSlot80_LevM_smulS_sum_delta
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
import Theorems.hex_8e.hex_24.Thm_Formalism_CL_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_41.hex_54.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_LB_smulS
import Theorems.hex_d2.hex_ac.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PStep_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevM
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Pv.LocalLengthBound.Ser TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} {W : LocWach PD LL O v n}
variable {levB : ∀ T : LocLat G Qp LL O, ZMod n → LL → ↥(W.N T) →+ (ℤ → T.V ⊗[Qp] B)}
variable [IsDomain O]
variable {V : Type} [AddCommGroup V] [Module LL V]
namespace Formalism.MainNotions.UnusedSlot80.LevM
theorem _root_.solution {Fil : ℤ → Submodule LL V} (hF : Antitone Fil) {d I : ℕ} (G : Fin d → PowerSeries LL)
    (vv : Fin d → V) (cc : Fin I → Fin d → LL) (Nser : Fin I → PowerSeries LL) (α : Fin I → ℤ) (D0 : ℕ)
    (uD : PowerSeries LL) (huD : PowerSeries.constantCoeff uD ≠ 0) (lam0 : LL) (hlam0 : lam0 ≠ 0) (s : ℤ)
    (hid : ∀ j, PowerSeries.C lam0 * (PowerSeries.X ^ D0 * uD) * G j =
      ∑ i, PowerSeries.C (cc i j) * Nser i)
    (E : Fin I → ℕ) (hE : ∀ i, (E i : ℤ) = s + D0 + α i)
    (hdvd : ∀ i, (PowerSeries.X : PowerSeries LL) ^ E i ∣ Nser i)
    (hfil : ∀ i, ∑ j, cc i j • vv j ∈ Fil (-α i)) :
    Dg Fil s (fun k => ∑ j, smulS (G j) (fun k : ℤ => if k = 0 then vv j else 0) k) := by
  have hLB : LB 0 (fun k => ∑ j, smulS (G j) (fun k : ℤ => if k = 0 then vv j else 0) k) :=
    LB_sum _ _ (fun j => LB_smulS (LB_delta (vv j)) (G j))
  refine Dg_of_mul hF hLB D0 uD huD s ?_
  intro r
  rw [smulS_sum_delta]
  have key : lam0 • ∑ j, (if 0 ≤ r then PowerSeries.coeff r.toNat (PowerSeries.X ^ D0 * uD * G j) else 0) • vv j =
      ∑ i, (if 0 ≤ r then PowerSeries.coeff r.toNat (Nser i) else 0) • ∑ j, cc i j • vv j := by
    by_cases h0 : 0 ≤ r
    · simp only [if_pos h0, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := congrArg (PowerSeries.coeff r.toNat) (hid j)
      rw [mul_assoc, PowerSeries.coeff_C_mul, map_sum] at this
      simp only [PowerSeries.coeff_C_mul] at this
      rw [← Finset.sum_smul, this]
      congr 1
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · simp [if_neg h0]
  have hmem : lam0 • ∑ j, (if 0 ≤ r then PowerSeries.coeff r.toNat (PowerSeries.X ^ D0 * uD * G j) else 0) • vv j ∈
      Fil (s + D0 - r) := by
    rw [key]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases h0 : 0 ≤ r
    · rw [if_pos h0]
      by_cases hr : r < E i
      · rw [PowerSeries.X_pow_dvd_iff.1 (hdvd i) r.toNat (by omega), zero_smul]; exact (Fil _).zero_mem
      · exact (Fil _).smul_mem _ (hF (show s + D0 - r ≤ -α i by have := hE i; omega) (hfil i))
    · rw [if_neg h0, zero_smul]; exact (Fil _).zero_mem
  have := (Fil (s + D0 - r)).smul_mem lam0⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ hlam0, one_smul] at this
end Formalism.MainNotions.UnusedSlot80.LevM
