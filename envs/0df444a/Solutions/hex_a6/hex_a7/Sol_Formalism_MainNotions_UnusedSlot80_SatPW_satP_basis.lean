-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.SatPW.satP_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:40:15.738845+00:00
-- url     : https://prove2.me/submissions/f5846f82-469b-4547-9651-46f386d7c237

import Definitions.hex_10.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsLetOfWin
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Theorems.hex_2c.hex_b1.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatPW__D_pow_smulA_9f0a2c21df9e
import Theorems.hex_91.hex_a9.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatPW_letE_mem_A__2af2124665f3
import Theorems.hex_66.hex_ea.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatPW__A_pow_letE_6113d445d68d
import Theorems.hex_4e.hex_31.Thm_Formalism_MainNotions_UnusedSlot80_SatPW_Pp_coords
import Theorems.hex_50.hex_f9.Thm_Formalism_MainNotions_UnusedSlot80_SatPW_coeff_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0c.hex_87.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_mul
import Theorems.hex_b6.hex_8e.Thm_Formalism_MainNotions_UnusedSlot80_SatW_dvd_of_UPi
import Theorems.hex_21.hex_b0.Thm_Formalism_MainNotions_UnusedSlot80_SatW_isUnit_EE_of_UPi
import Theorems.hex_ae.hex_fa.Thm_Formalism_MainNotions_UnusedSlot80_SatW_p_pow_cancel
import Theorems.hex_64.hex_a1.Thm_Formalism_MainNotions_UnusedSlot80_SatW_smul_cancel
import Theorems.hex_78.hex_7d.Thm_Formalism_MainNotions_WachCoordinates_Br_letE_mul_self
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_7f.hex_b7.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers_smul_mem_N__d009a2eea2f9
import Theorems.hex_8a.hex_97.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatW_mem_A__of_p_pow_667f548a2de6
import Theorems.hex_4e.hex_73.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatW_smul_mem_N__dcd61c9ecbaa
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
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.SatPW
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.PhiPowers Formalism.MainNotions.UnusedSlot80.SatW
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.SatPW
theorem _root_.solution (hO : ∀ c : O, ((PD.p : ℕ) : O) * c = 0 → c = 0) (T : LocLat G Qp LL O)
    {r : ℕ} (b : Fin r → W.DD T) (hb : ∀ j, b j ∈ W.NΔ T)
    (hΔ : ∀ x ∈ W.NΔ T, ∃ a : Fin r → LetA O n, (∀ j, a j ∈ W.AΔ) ∧ x = ∑ j, a j • b j)
    (c : ZMod n) (e : ℕ) (hli : LinearIndependent W.EE (fun j => ((W.φD T) ^ e) (b j)))
    {f f' : LetA O n} (hf : UPi PD.p f) (hf' : UPi PD.p f') (x : W.DD T)
    (hx : Formalism.MainNotions.ArcLiftingSetup.InFP W T c e 1 (f' • x)) (k : ℕ) (z : W.DD T)
    (hz : z ∈ Formalism.MainNotions.ArcLiftingSetup.Pp W T c e) (hk : ((PD.p : ℕ) : LetA O n) ^ k • x = f • z) :
    Formalism.MainNotions.ArcLiftingSetup.InFP W T c e f x := by
  set β : Fin r → W.DD T := fun j => ((W.φD T) ^ e) ((letE c : LetA O n) • b j) with hβ
  set E : LetA O n := letE (c + (e : ZMod n)) with hE
  have hEβ : ∀ j, E • β j = β j := fun j => by
    simp only [hβ, hE, φD_pow_smulA, φA_pow_letE, smul_smul, letE_mul_self]
  obtain ⟨y, hyP, hy⟩ := hx
  rw [one_smul] at hy
  obtain ⟨a, haΔ, rfl⟩ := Pp_coords W T b hΔ c e y hyP
  obtain ⟨cc, hcΔ, rfl⟩ := Pp_coords W T b hΔ c e z hz
  set P : LetA O n := ((PD.p : ℕ) : LetA O n) ^ k with hP
  have h1 : ∑ j, (P * a j) • β j = ∑ j, (f' * f * cc j) • β j := by
    have : P • (f' • x) = f' • (f • ∑ j, cc j • β j) := by
      rw [smul_comm, hk]
    rw [hy, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum] at this
    simp only [smul_smul] at this
    rw [this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc]
  have hcoef := fun j => coeff_eq W T b c e hli _ _ h1 j
  have hdiv : ∀ j, ∃ c'' : LetA O n, cc j * E = P * c'' := fun j =>
    dvd_of_UPi hO (hf'.mul hf) k (cc j * E) (a j * E) (by rw [← mul_assoc, hcoef j]; ring)
  choose c'' hc'' using hdiv
  have hEΔ : E ∈ W.AΔ := letE_mem_AΔ W _
  have hc''Δ : ∀ j, c'' j ∈ W.AΔ := fun j =>
    mem_AΔ_of_p_pow W hO k (by rw [← hP, ← hc'' j]; exact W.AΔ.mul_mem (hcΔ j) hEΔ)
  have ha' : ∀ j, a j * E = f' * f * c'' j := fun j => by
    apply p_pow_cancel hO k
    rw [← hP, ← mul_assoc, hcoef j, mul_assoc, hc'' j]
    ring
  refine ⟨∑ j, c'' j • β j, ?_, ?_⟩
  · refine AddSubgroup.sum_mem _ fun j _ => AddSubgroup.subset_closure ?_
    refine ⟨c'' j, hc''Δ j, (letE c : LetA O n) • b j, ⟨PhiPowers.smul_mem_NΔ W T (letE_mem_AΔ W c) (hb j),
      ⟨b j, (hb j).1, by rw [LinearMap.smul_apply, LinearMap.id_apply]⟩⟩, rfl⟩
  · apply smul_cancel W T (isUnit_EE_of_UPi W hf')
    rw [hy, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : a j • β j = (a j * E) • β j := by rw [mul_smul, hEβ]
    change a j • β j = f' • (f • (c'' j • β j))
    rw [e1, ha' j, smul_smul, smul_smul]
end Formalism.MainNotions.UnusedSlot80.SatPW
