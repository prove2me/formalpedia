-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.root_string_through_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:18:13.467331+00:00
-- url     : https://prove2.me/submissions/4081b37e-205c-4fa6-933e-9764831141d4

import Definitions.hex_64.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DegreeZeroWeightsBounded
import Definitions.hex_52.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightDifferenceLeEllOfRep
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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


section
noncomputable section
open Finset
namespace Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
private theorem mem_weightSp_iff (E : GLOps n K V) (μ : Fin n → ℤ) (x : V) :
    x ∈ weightSp E μ ↔ ∀ c, E c c x = (μ c : K) • x := by
  simp only [weightSp, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
private theorem E_apply_mem_weightSp_add_rootW_of_ne {E : GLOps n K V} (hE : IsGLRep E) {a b : Fin n} (hab : a ≠ b)
    {μ : Fin n → ℤ} {x : V} (hx : x ∈ weightSp E μ) : E a b x ∈ weightSp E (μ + rootW a b) := by
  rw [mem_weightSp_iff] at hx ⊢
  intro c
  have hc := LinearMap.congr_fun (hE.1 c c a b) x
  simp only [LinearMap.sub_apply, Module.End.mul_apply, hx c, map_smul] at hc
  rw [sub_eq_iff_eq_add] at hc
  by_cases h1 : c = a
  · have h2 : ¬ b = c := fun h => hab (h1.symm.trans h.symm)
    rw [if_pos h1, if_neg h2, h1] at hc
    rw [h1] at *
    simp only [LinearMap.zero_apply, sub_zero] at hc
    rw [hc]
    simp only [rootW, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_apply, hab, if_false,
      sub_zero, Int.cast_add, Int.cast_one, add_smul, one_smul]
    abel
  · by_cases h2 : b = c
    · rw [if_neg h1, if_pos h2] at hc
      subst h2
      simp only [LinearMap.zero_apply, zero_sub] at hc
      rw [hc]
      simp only [rootW, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_apply,
        Ne.symm hab, if_false, zero_sub, Int.cast_add, Int.cast_neg, Int.cast_one, add_smul,
        neg_smul, one_smul]
      abel
    · rw [if_neg h1, if_neg h2] at hc
      simp only [LinearMap.zero_apply, sub_zero, zero_add] at hc
      rw [hc]
      have h2' : c ≠ b := fun h => h2 h.symm
      simp only [rootW, Pi.add_apply, Pi.sub_apply, Pi.single_apply, h1, h2', if_false, sub_zero,
        add_zero]
private theorem E_pow_apply_mem_weightSp_ne_zero_of_highest [CharZero K] {E : GLOps n K V} (hE : IsGLRep E) {a b : Fin n}
    (hab : a ≠ b) {μ : Fin n → ℤ} {v : V} (hv : v ∈ weightSp E μ) (hv0 : v ≠ 0)
    (htop : E a b v = 0) (N : ℕ) (hN : (N : ℤ) = μ a - μ b) :
    (E b a ^ N) v ∈ weightSp E (μ + (N : ℤ) • rootW b a) ∧ (E b a ^ N) v ≠ 0 := by
  have hNK : (N : K) = (μ a : K) - (μ b : K) := by exact_mod_cast hN
  have hlow : ∀ k : ℕ, (E b a ^ k) v ∈ weightSp E (μ + (k : ℤ) • rootW b a) := by
    intro k
    induction k with
    | zero => simpa using hv
    | succ k ih =>
      have h := E_apply_mem_weightSp_add_rootW_of_ne hE (Ne.symm hab) ih
      have e : μ + ((k + 1 : ℕ) : ℤ) • rootW b a = μ + (k : ℤ) • rootW b a + rootW b a := by
        push_cast
        rw [add_smul, one_smul, add_assoc]
      rw [pow_succ', Module.End.mul_apply, e]
      exact h
  have hcomm : ∀ w : V, E a b (E b a w) = E b a (E a b w) + (E a a w - E b b w) := by
    intro w
    have h := LinearMap.congr_fun (hE.1 a b b a) w
    simp only [LinearMap.sub_apply, Module.End.mul_apply] at h
    exact sub_eq_iff_eq_add'.1 h
  have hdiag : ∀ k : ℕ, E a a ((E b a ^ k) v) - E b b ((E b a ^ k) v) =
      ((N : K) - 2 * k) • (E b a ^ k) v := by
    intro k
    have h := (mem_weightSp_iff E _ _).1 (hlow k)
    rw [h a, h b, ← sub_smul]
    congr 1
    simp only [rootW, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_apply,
      hab, Ne.symm hab, if_false, smul_eq_mul]
    push_cast
    rw [hNK]
    ring
  have hQ : ∀ k : ℕ, E a b ((E b a ^ (k + 1)) v) = (((k : K) + 1) * ((N : K) - k)) • (E b a ^ k) v := by
    intro k
    induction k with
    | zero =>
      have h0 := hdiag 0
      simp only [pow_zero, Module.End.one_apply, Nat.cast_zero, mul_zero, sub_zero] at h0
      simp only [zero_add, pow_one, pow_zero, Module.End.one_apply, Nat.cast_zero, sub_zero, one_mul]
      rw [hcomm, htop, map_zero, zero_add, h0]
    | succ k ih =>
      have fold : E b a ((E b a ^ k) v) = (E b a ^ (k + 1)) v := by
        rw [pow_succ', Module.End.mul_apply]
      rw [pow_succ' (E b a) (k + 1), Module.End.mul_apply, hcomm, ih, map_smul, fold, hdiag (k + 1),
        ← add_smul]
      congr 1
      push_cast
      ring
  have hne : ∀ k : ℕ, k ≤ N → (E b a ^ k) v ≠ 0 := by
    intro k
    induction k with
    | zero => intro _; simpa using hv0
    | succ k ih =>
      intro hk h
      apply ih (by omega)
      have hq := hQ k
      rw [h, map_zero] at hq
      have hc : ((k : K) + 1) * ((N : K) - k) ≠ 0 := by
        apply mul_ne_zero
        · exact_mod_cast Nat.succ_ne_zero k
        · exact sub_ne_zero.2 (by exact_mod_cast (show N ≠ k by omega))
      exact (smul_eq_zero.1 hq.symm).resolve_left hc
  exact ⟨hlow N, hne N le_rfl⟩
private theorem finite_set_of_nonzero_weightSp [CharZero K] [FiniteDimensional K V] (E : GLOps n K V) :
    {μ : Fin n → ℤ | weightSp E μ ≠ ⊥}.Finite := by
  have hfin : ∀ c : Fin n, {z : ℤ | (E c c).HasEigenvalue (z : K)}.Finite := fun c =>
    (Module.End.finite_hasEigenvalue (E c c)).preimage Int.cast_injective.injOn
  refine (Set.Finite.pi (t := fun c => {z : ℤ | (E c c).HasEigenvalue (z : K)}) hfin).subset ?_
  intro μ hμ
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
  rw [mem_weightSp_iff] at hx
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_ofPred_eq, true_implies]
  intro c
  exact Module.End.hasEigenvalue_of_hasEigenvector
    (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 (hx c), hx0⟩)
end Formalism.MainNotions.G.GLWeightTheory
end
end

set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution [CharZero K] [FiniteDimensional K V] {E : GLOps n K V} (hE : IsGLRep E) (ν : Fin n → ℤ)
    (hν : weightSp E ν ≠ ⊥) (a b : Fin n) (hab : a ≠ b) (hpos : 0 < ν a - ν b) :
    ∃ t N : ℕ, (N : ℤ) = ν a - ν b + 2 * t ∧ weightSp E (ν + (t : ℤ) • rootW a b) ≠ ⊥ ∧
      weightSp E (ν + (t : ℤ) • rootW a b + (N : ℤ) • rootW b a) ≠ ⊥ := by
  classical
  have hinj : Function.Injective (fun t : ℕ => ν + (t : ℤ) • rootW a b) := by
    intro t1 t2 h
    have h' := congr_fun h a
    simp [rootW, hab] at h'
    exact_mod_cast h'
  obtain ⟨T, hTdef⟩ : ∃ T : Set ℕ, T = {t : ℕ | weightSp E (ν + (t : ℤ) • rootW a b) ≠ ⊥} := ⟨_, rfl⟩
  have hT : T.Finite := by
    rw [hTdef]
    exact (finite_set_of_nonzero_weightSp E).preimage hinj.injOn
  have h0 : (0 : ℕ) ∈ T := by
    rw [hTdef]
    simpa using hν
  have ht : sSup T ∈ T := Nat.sSup_mem ⟨0, h0⟩ hT.bddAbove
  have ht1 : sSup T + 1 ∉ T := fun h => by
    have := le_csSup hT.bddAbove h
    omega
  have ht' : weightSp E (ν + ((sSup T : ℕ) : ℤ) • rootW a b) ≠ ⊥ := (Set.ext_iff.1 hTdef _).1 ht
  have ht1' : ¬ weightSp E (ν + ((sSup T + 1 : ℕ) : ℤ) • rootW a b) ≠ ⊥ :=
    fun h => ht1 ((Set.ext_iff.1 hTdef _).2 h)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ht'
  have htop : E a b v = 0 := by
    have h1 := E_apply_mem_weightSp_add_rootW_of_ne hE hab hv
    have e : ν + ((sSup T : ℕ) : ℤ) • rootW a b + rootW a b =
        ν + ((sSup T + 1 : ℕ) : ℤ) • rootW a b := by
      push_cast
      rw [add_smul, one_smul, add_assoc]
    rw [e] at h1
    have hbot : weightSp E (ν + ((sSup T + 1 : ℕ) : ℤ) • rootW a b) = ⊥ := by
      by_contra hne
      exact ht1' hne
    rw [hbot, Submodule.mem_bot] at h1
    exact h1
  have hμa : (ν + ((sSup T : ℕ) : ℤ) • rootW a b) a = ν a + sSup T := by
    simp [rootW, hab]
  have hμb : (ν + ((sSup T : ℕ) : ℤ) • rootW a b) b = ν b - sSup T := by
    simp [rootW, Ne.symm hab]
    ring
  have hnn : 0 ≤ ν a - ν b + 2 * ((sSup T : ℕ) : ℤ) := by omega
  refine ⟨sSup T, (ν a - ν b + 2 * ((sSup T : ℕ) : ℤ)).toNat, Int.toNat_of_nonneg hnn, ht', ?_⟩
  obtain ⟨hmem, hne⟩ := E_pow_apply_mem_weightSp_ne_zero_of_highest hE hab hv hv0 htop _
    (by rw [Int.toNat_of_nonneg hnn, hμa, hμb]; ring)
  intro hbot
  rw [hbot, Submodule.mem_bot] at hmem
  exact hne hmem
end Formalism.MainNotions.G.GLWeightTheory
