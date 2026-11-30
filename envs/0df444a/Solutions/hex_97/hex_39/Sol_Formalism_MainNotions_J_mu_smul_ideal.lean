-- Prove2me | solution 1 for Formalism.MainNotions.J.mu_smul_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:12:58.247668+00:00
-- url     : https://prove2.me/submissions/050f8049-6e18-4aa2-a944-e4f648bbcb97

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Theorems.hex_d2.hex_f1.Thm_Formalism_MainNotions_J_rkK_pos
import Theorems.hex_ec.hex_ae.Thm_Formalism_F_covolPos
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_61.hex_64.Thm_Formalism_HN_DualPolygon_twist_index
import Theorems.hex_0a.hex_87.Thm_Formalism_HN_DualPolygon_twist_span_smul
import Theorems.hex_37.hex_fe.Thm_Formalism_HN_PlaceLattice_realize_injective
import Theorems.hex_e0.hex_66.Thm_Formalism_HN_place_lattice_structure
import Theorems.hex_88.hex_83.Thm_Formalism_HN_shiftInv_zl_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_af.Thm_Formalism_RankSupermodularCovolume_covol_eq_relIndex_mul_covol
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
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
open Module NumberField IsDedekindDomain Pointwise
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.HN
variable {K V ι : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]
  [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [Fintype ι] [DecidableEq ι]
namespace Formalism.MainNotions.J
theorem _root_.solution (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ)
    (hX : ∀ v, IsUnit (X v).det) (M : Submodule (𝓞 K) V) (hM : M.FG) (hM0 : M ≠ ⊥)
    (𝔟 : Ideal (𝓞 K)) (h𝔟 : 𝔟 ≠ ⊥) :
    muDef b X (𝔟 • M) = muDef b X M - 2 * Real.log (Ideal.absNorm 𝔟 : ℝ) / (finrank ℚ K : ℝ) := by
  have : FiniteDimensional K V := Module.Finite.of_basis b
  set ρ := Formalism.HermitianLatticesTheory.realize b X with hρ
  have hfg : (𝔟 • M).FG := Submodule.FG.smul (IsNoetherian.noetherian 𝔟) hM
  obtain ⟨hlatM, hrkM, -⟩ := place_lattice_structure K V ι b X hX M hM
  obtain ⟨hlatB, hrkB, -⟩ := place_lattice_structure K V ι b X hX (𝔟 • M) hfg
  have hrkK : rkK (𝔟 • M) = rkK M := by
    unfold rkK; rw [DualPolygon.twist_span_smul M 𝔟 h𝔟]
  have : DiscreteTopology (zl ρ M) := hlatM.2
  have hle : zl ρ (𝔟 • M) ≤ zl ρ M := shiftInv_zl_mono ρ Submodule.smul_le_right
  have hrkeq : Formalism.F.rk (zl ρ (𝔟 • M)) = Formalism.F.rk (zl ρ M) := by
    have h1 : Formalism.HN.rk ρ (𝔟 • M) = Formalism.HN.rk ρ M := by rw [hrkM, hrkB, hrkK]
    exact h1
  have hcov := Formalism.RankSupermodularCovolume.covol_eq_relIndex_mul_covol (zl ρ (𝔟 • M)) (zl ρ M) hle hrkeq
  have hinj := Formalism.HN.PlaceLattice.realize_injective b X hX
  have hidx : (zl ρ (𝔟 • M)).toAddSubgroup.relIndex (zl ρ M).toAddSubgroup =
      (𝔟 • M).toAddSubgroup.relIndex M.toAddSubgroup := by
    simp only [zl, AddSubgroup.toIntSubmodule_toAddSubgroup]
    exact AddSubgroup.relIndex_map_map_of_injective _ _ hinj
  have htw := DualPolygon.twist_index M hM 𝔟 h𝔟
  have hcM := Formalism.F.covolPos _ (zl ρ M) hlatM.2
  have hr : 0 < rkK M := rkK_pos b M hM0
  have hn : 0 < finrank ℚ K := Module.finrank_pos
  have hN : 0 < Ideal.absNorm 𝔟 := Nat.pos_of_ne_zero (fun h => h𝔟 (Ideal.absNorm_eq_zero_iff.1 h))
  have hrk' : Formalism.F.rk (zl ρ M) = finrank ℚ K * rkK M := hrkM
  have hsl : Formalism.HN.slope ρ (𝔟 • M) = Formalism.HN.slope ρ M - Real.log (Ideal.absNorm 𝔟 : ℝ) / (finrank ℚ K : ℝ) := by
    unfold Formalism.HN.slope Formalism.F.slope Formalism.F.deg
    rw [hrkeq, hcov, hidx, htw, hrk']
    have hN' : (0 : ℝ) < (Ideal.absNorm 𝔟 : ℝ) := by exact_mod_cast hN
    have hr' : (0 : ℝ) < (rkK M : ℝ) := by exact_mod_cast hr
    have hn' : (0 : ℝ) < (finrank ℚ K : ℝ) := by exact_mod_cast hn
    change -Real.log (((Ideal.absNorm 𝔟 ^ rkK M : ℕ) : ℝ) * _) / _ = _
    push_cast
    rw [Real.log_mul (pow_pos hN' _).ne' hcM.ne', Real.log_pow]
    field_simp
    ring
  unfold muDef
  rw [← hρ, hsl]
  ring
end Formalism.MainNotions.J
