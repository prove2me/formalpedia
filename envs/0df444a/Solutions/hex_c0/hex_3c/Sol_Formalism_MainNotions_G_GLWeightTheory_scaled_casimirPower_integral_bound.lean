-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.scaled_casimirPower_integral_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:55:30.291037+00:00
-- url     : https://prove2.me/submissions/cfc930f7-8609-44bb-9a9b-073d9442dc1f

import Definitions.hex_64.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DegreeZeroWeightsBounded
import Definitions.hex_5f.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CasimirPowerScaledInsertDividedPower
import Theorems.hex_fc.hex_20.Thm_Formalism_MainNotions_G_GLWeightTheory_casimirPowerW_empty
import Theorems.hex_13.hex_de.Thm_Formalism_MainNotions_G_GLWeightTheory_casimirPowerScaled_insert_dividedPower
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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


section
noncomputable section
open Finset
namespace Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
section Alg
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
end Alg
section Alg2
variable {n : ℕ} {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
end Alg2
section Lattice
variable {p : ℕ} {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]
private theorem isUnit_natCast_of_not_dvd_root_weights (S : UniformizedDVR p O) (hp : p.Prime) (u : ℕ) (hu : ¬ p ∣ u) :
    IsUnit (u : O) := by
  by_contra hnu
  have hum : (u : O) ∈ IsLocalRing.maximalIdeal O := (IsLocalRing.mem_maximalIdeal _).mpr hnu
  have hcop : IsCoprime (u : ℤ) (p : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hu))
  obtain ⟨x, z, hxz⟩ := hcop
  have h1 : ((x * u + z * p : ℤ) : O) = 1 := by rw [hxz]; simp
  push_cast at h1
  have h2 : (1 : O) ∈ IsLocalRing.maximalIdeal O := by
    rw [← h1]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hum) (Ideal.mul_mem_left _ _ S.p_mem)
  exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).mpr h2)
private theorem charZero_KK_of_uniformizedDVR (S : UniformizedDVR p O) (hp : p.Prime) : CharZero (KK O) := by
  refine charZero_of_inj_zero fun N hN => ?_
  by_contra hN0
  have hN' : (N : O) = 0 := by
    apply IsFractionRing.injective O (KK O)
    rw [map_natCast, map_zero, hN]
  have hCu : p ^ N.factorization p * (N / p ^ N.factorization p) = N := by
    first
      | exact Nat.ordProj_mul_ordCompl_eq_self N p
      | exact Nat.ord_proj_mul_ord_compl_eq_self N p
  have hu : ¬ p ∣ (N / p ^ N.factorization p) := by
    first
      | exact Nat.not_dvd_ordCompl hp hN0
      | exact Nat.not_dvd_ord_compl hp hN0
  rw [← hCu, Nat.cast_mul, Nat.cast_pow] at hN'
  rcases mul_eq_zero.mp hN' with h | h
  · exact S.p_ne (pow_eq_zero_iff'.mp h).1
  · exact (isUnit_natCast_of_not_dvd_root_weights S hp _ hu).ne_zero h
private theorem exists_integral_p_pow_div_choose_of_log_le (S : UniformizedDVR p O) (hp : p.Prime) (N k d : ℕ)
    (hN : Nat.log p N ≤ d) (hk : k ≤ N) :
    ∃ o : O, algebraMap O (KK O) o = ((p : KK O) ^ d) * (1 / ((N.choose k : ℕ) : KK O)) := by
  have hC0 : N.choose k ≠ 0 := (Nat.choose_pos hk).ne'
  have hCu : p ^ (N.choose k).factorization p * (N.choose k / p ^ (N.choose k).factorization p) =
      N.choose k := by
    first
      | exact Nat.ordProj_mul_ordCompl_eq_self (N.choose k) p
      | exact Nat.ord_proj_mul_ord_compl_eq_self (N.choose k) p
  have hu : ¬ p ∣ (N.choose k / p ^ (N.choose k).factorization p) := by
    first
      | exact Nat.not_dvd_ordCompl hp hC0
      | exact Nat.not_dvd_ord_compl hp hC0
  have ha : (N.choose k).factorization p ≤ d := Nat.factorization_choose_le_log.trans hN
  generalize (N.choose k).factorization p = a at hCu hu ha
  generalize N.choose k / p ^ a = u at hCu hu
  have huO : IsUnit (u : O) := isUnit_natCast_of_not_dvd_root_weights S hp u hu
  have hp0 : (p : KK O) ≠ 0 := by
    rw [← map_natCast (algebraMap O (KK O))]
    exact (map_ne_zero_iff _ (IsFractionRing.injective O (KK O))).mpr S.p_ne
  have hu0 : ((u : ℕ) : KK O) ≠ 0 := by
    rw [← map_natCast (algebraMap O (KK O))]
    exact (huO.map _).ne_zero
  have hinv : algebraMap O (KK O) ((huO.unit⁻¹ : Oˣ) : O) = ((u : ℕ) : KK O)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_natCast (algebraMap O (KK O)), ← map_mul, huO.val_inv_mul, map_one]
  refine ⟨(p : O) ^ (d - a) * ((huO.unit⁻¹ : Oˣ) : O), ?_⟩
  rw [map_mul, map_pow, map_natCast, hinv, ← hCu]
  push_cast
  conv_rhs => rw [← Nat.sub_add_cancel ha, pow_add]
  field_simp
  try ring
end Lattice
end Formalism.MainNotions.G.GLWeightTheory
end
end

set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {p : ℕ} {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (S : UniformizedDVR p O) (hp : p.Prime) {E : GLOps n (KK O) V} (hE : IsGLRep E)
    {M : Submodule O V} (hM : UZStable (O := O) E M) (c : Fin n) (L : ℕ) (s : Finset (Fin n)) :
    (∀ j ∈ s, j ≠ c) → ∀ q b : ℕ, q + b ≤ L + n - 1 → ∀ y ∈ M,
      ((p : O) ^ (s.card * deF p n L)) • casimirPowerScaled E c s b q y ∈ M := by
  haveI := charZero_KK_of_uniformizedDVR S hp
  induction s using Finset.induction_on with
  | empty =>
    intro _ q b _ y hy
    simp only [Finset.card_empty, zero_mul, pow_zero, one_smul]
    unfold casimirPowerScaled
    rw [casimirPowerW_empty]
    split_ifs with hq
    · subst hq
      have hb0 : (b.factorial : KK O) ≠ 0 := by exact_mod_cast (Nat.factorial_pos b).ne'
      simpa [hb0] using hy
    · simp
  | @insert i s his ih =>
    intro hs q b hqb y hy
    have hic : i ≠ c := hs i (Finset.mem_insert_self i s)
    have hs' : ∀ j ∈ s, j ≠ c := fun j hj => hs j (Finset.mem_insert_of_mem hj)
    rw [casimirPowerScaled_insert_dividedPower hE c i s his hic hs' b q y, Finset.smul_sum]
    refine Submodule.sum_mem _ fun k hk => ?_
    have hkq : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hy' : divPowE E i c k y ∈ M := hM _ (Or.inl ⟨i, c, k, hic, rfl⟩) y hy
    have hz : ((p : O) ^ (s.card * deF p n L)) • casimirPowerScaled E c s b (q - k) (divPowE E i c k y) ∈ M :=
      ih hs' (q - k) b (by omega) _ hy'
    have hz' := hM _ (Or.inl ⟨c, i, k, Ne.symm hic, rfl⟩) _ hz
    obtain ⟨o, ho⟩ := exists_integral_p_pow_div_choose_of_log_le S hp (q + b) k (deF p n L)
      (by unfold deF; exact Nat.log_mono_right hqb) (by omega)
    have heq : ((p : O) ^ ((insert i s).card * deF p n L)) • ((1 / (((q + b).choose k : ℕ) : KK O)) •
        divPowE E c i k (casimirPowerScaled E c s b (q - k) (divPowE E i c k y))) =
        o • divPowE E c i k (((p : O) ^ (s.card * deF p n L)) •
          casimirPowerScaled E c s b (q - k) (divPowE E i c k y)) := by
      first
        | rw [Finset.card_insert_of_notMem his]
        | rw [Finset.card_insert_of_not_mem his]
      simp only [← algebraMap_smul (R := O) (KK O), map_smul, smul_smul]
      congr 1
      rw [ho]
      simp only [map_pow, map_natCast]
      ring
    rw [heq]
    exact M.smul_mem o hz'
end Formalism.MainNotions.G.GLWeightTheory
