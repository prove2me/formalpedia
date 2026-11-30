-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.projector_factor_lattice_scaled_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:27:28.913553+00:00
-- url     : https://prove2.me/submissions/1b8063ee-12ba-44aa-8c11-de22194957c0

import Definitions.hex_7b.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DvrFractionFieldCharZeroPrime
import Definitions.hex_e1.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExtremalProjectorLatticeScaledMem
import Theorems.hex_6a.hex_e9.Thm_Formalism_MainNotions_G_GLWeightTheory_divided_power_shifts_weight
import Theorems.hex_ab.hex_d3.Thm_Formalism_MainNotions_G_GLWeightTheory_rootWeight_swap_neg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_0b.hex_15.Thm_Formalism_MainNotions_G_GLWeightTheory_dvr_fraction_field_charZero_prime
import Theorems.hex_cd.hex_9d.Thm_Formalism_MainNotions_G_GLWeightTheory_exists_mul_natCast_eq_prime_pow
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
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {p : ℕ} {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (S : UniformizedDVR p O) (hp : p.Prime) {E : GLOps n (KK O) V} (hs : OperatorsShiftWeightsByRoots E)
    {M : Submodule O V} (hM : UZStable (O := O) E M) (L : ℕ)
    (hL : ∀ (k : ℕ) (a b : Fin n), a ≠ b → weightSp E 0 ≠ ⊥ → weightSp E ((k : ℤ) • rootW a b) ≠ ⊥ → k ≤ L)
    (a b : Fin n) (hab : a < b) (T : ℕ) (y : V) (hy : y ∈ M) (hy0 : y ∈ weightSp E 0) :
    ((p : O) ^ (deF p n L)) • ppFac E 0 a b T y ∈ M ∧ ppFac E 0 a b T y ∈ weightSp E 0 := by
  have hcz := dvr_fraction_field_charZero_prime S hp
  have hz : ∀ k, divPowE E b a k (divPowE E a b k y) ∈ weightSp E 0 := by
    intro k
    have h1 := divided_power_shifts_weight hs a b 0 k y hy0
    have h2 := divided_power_shifts_weight hs b a _ k _ h1
    convert h2 using 2
    rw [rootWeight_swap_neg a b]
    simp
  have hzM : ∀ k, divPowE E b a k (divPowE E a b k y) ∈ M := fun k =>
    hM _ (Or.inl ⟨b, a, k, hab.ne', rfl⟩) _ (hM _ (Or.inl ⟨a, b, k, hab.ne, rfl⟩) _ hy)
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = ((0 : Fin n → ℤ) a - (0 : Fin n → ℤ) b + ((b : ℤ) - (a : ℤ))).toNat := ⟨_, rfl⟩
  have htn : t + 1 ≤ n := by
    have h1 : (a : ℕ) < (b : ℕ) := hab
    have h2 := b.isLt
    simp only [Pi.zero_apply] at ht
    omega
  have hexp : ppFac E 0 a b T y = ∑ k ∈ range (T + 1),
      ((-1 : KK O) ^ k / ((Nat.choose (t + k) k : ℕ) : KK O)) • divPowE E b a k (divPowE E a b k y) := by
    rw [ht]
    simp [ppFac, LinearMap.sum_apply]
  constructor
  · rw [hexp, Finset.smul_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    by_cases h0 : divPowE E a b k y = 0
    · rw [h0]; simp
    · have hy1 : y ≠ 0 := by
        rintro rfl
        exact h0 (map_zero _)
      have hk : k ≤ L := by
        refine hL k a b hab.ne ((Submodule.ne_bot_iff _).2 ⟨y, hy0, hy1⟩)
          ((Submodule.ne_bot_iff _).2 ⟨_, ?_, h0⟩)
        have := divided_power_shifts_weight hs a b 0 k y hy0
        rwa [zero_add] at this
      have hlog : (Nat.choose (t + k) k).factorization p ≤ deF p n L :=
        (Nat.factorization_choose_le_log).trans (Nat.log_mono_right (by omega))
      obtain ⟨o, ho⟩ := exists_mul_natCast_eq_prime_pow S hp (Nat.choose_pos (Nat.le_add_left k t)).ne' hlog
      have hC : ((Nat.choose (t + k) k : ℕ) : KK O) ≠ 0 :=
        Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_left k t)).ne'
      have hK : algebraMap O (KK O) ((p : O) ^ deF p n L) *
          ((-1 : KK O) ^ k / ((Nat.choose (t + k) k : ℕ) : KK O)) = algebraMap O (KK O) ((-1) ^ k * o) := by
        rw [← ho]
        simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
        field_simp
      rw [← algebraMap_smul (KK O) ((p : O) ^ deF p n L), smul_smul, hK, algebraMap_smul]
      exact M.smul_mem _ (hzM k)
  · rw [hexp]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hz k)
end Formalism.MainNotions.G.GLWeightTheory
