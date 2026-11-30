-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.casimir_polynomial_isolates_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:34:05.101272+00:00
-- url     : https://prove2.me/submissions/2ccab5cf-265c-4980-a663-595d2d6a5b56

import Definitions.hex_4e.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicComponentLeLowerWeights
import Definitions.hex_a5.hex_8d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CrAevalStable
import Definitions.hex_a5.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CasimirIsotypicNoHigherWeight
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open Finset Polynomial
namespace Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
private lemma casimir_commute_E (E : GLOps n K V) (hR : SatisfiesGLRelations E) (c d : Fin n) :
    cr_C E * E c d = E c d * cr_C E := by
  have key : ∀ a b, E a b * E b a * E c d - E c d * (E a b * E b a)
      = E a b * ((if a = c then E b d else 0) - if d = b then E c a else 0)
        + ((if b = c then E a d else 0) - if d = a then E c b else 0) * E b a := by
    intro a b
    rw [← hR b a c d, ← hR a b c d]
    noncomm_ring
  have S1 : ∑ a, ∑ b, E a b * (if a = c then E b d else 0) = ∑ b, E c b * E b d := by
    rw [Finset.sum_eq_single c]
    · simp
    · intro a _ ha
      simp [ha]
    · simp
  have S2 : ∑ a, ∑ b, E a b * (if d = b then E c a else 0) = ∑ a, E a d * E c a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp
  have S3 : ∑ a, ∑ b, (if b = c then E a d else 0) * E b a = ∑ a, E a d * E c a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp
  have S4 : ∑ a, ∑ b, (if d = a then E c b else 0) * E b a = ∑ b, E c b * E b d := by
    rw [Finset.sum_eq_single d]
    · simp
    · intro a _ ha
      simp [Ne.symm ha]
    · simp
  have hexp : cr_C E * E c d - E c d * cr_C E
      = ∑ a, ∑ b, (E a b * E b a * E c d - E c d * (E a b * E b a)) := by
    simp only [cr_C, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [← sub_eq_zero, hexp]
  simp only [key, mul_sub, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [S1, S2, S3, S4]
  abel
private lemma casimir_apply_eq_smul_of_isHWV (E : GLOps n K V) (hR : SatisfiesGLRelations E) (ν : Fin n → ℤ) (v : V) (hv : IsHWV E ν v) :
    cr_C E v = (cr_c ν : K) • v := by
  have hw : ∀ a, E a a v = (ν a : K) • v := by
    intro a
    have h0 := hv.2.1
    rw [weightSp, Submodule.mem_iInf] at h0
    have h := LinearMap.mem_ker.mp (h0 a)
    simpa [sub_eq_zero] using h
  have hterm : ∀ a b, E a b (E b a v)
      = (if a = b then (ν a : K) ^ 2 else if a < b then (ν a : K) - ν b else 0) • v := by
    intro a b
    rcases lt_trichotomy a b with h | rfl | h
    · have hc := congrArg (fun f : Module.End K V => f v) (hR a b b a)
      rw [if_neg h.ne, if_pos h, sub_smul]
      simpa [hv.2.2 a b h, hw] using hc
    · simp [hw, sq, mul_smul]
    · rw [if_neg (ne_of_gt h), if_neg (not_lt.mpr h.le), hv.2.2 b a h, map_zero, zero_smul]
  have hs : (∑ a, ∑ b, (if a = b then (ν a : K) ^ 2 else if a < b then (ν a : K) - ν b else 0))
      = (cr_c ν : K) := by
    have split : ∀ a b, (if a = b then (ν a : K) ^ 2 else if a < b then (ν a : K) - ν b else 0)
        = (if a = b then (ν a : K) ^ 2 else 0) + (if a < b then (ν a : K) - ν b else 0) := by
      intro a b
      by_cases h : a = b
      · subst h
        simp
      · simp [h]
    simp only [cr_c, cr_h]
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_congr rfl fun b _ => split a b, Finset.sum_add_distrib]
    simp
  rw [← hs, Finset.sum_smul]
  unfold cr_C
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [LinearMap.sum_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← hterm]
  rfl
private lemma casimir_commute_of_mem_Umon (E : GLOps n K V) (hR : SatisfiesGLRelations E) (u : Module.End K V) (hu : u ∈ Umon E) :
    cr_C E * u = u * cr_C E := by
  have h : Umon E ≤ Submonoid.centralizer {cr_C E} := by
    unfold Umon
    rw [Submonoid.closure_le]
    rintro _ ⟨⟨c, d⟩, rfl⟩
    rw [SetLike.mem_coe, Submonoid.mem_centralizer_iff]
    rintro g rfl
    exact casimir_commute_E E hR c d
  exact Submonoid.mem_centralizer_iff.mp (h hu) _ rfl
private lemma aeval_apply_eq_eval_smul_of_eigenvector (f : Module.End K V) (c : K) (t : V) (ht : f t = c • t) (p : K[X]) :
    aeval f p t = p.eval c • t := by
  refine Polynomial.induction_on p ?_ ?_ ?_
  · intro a
    simp
  · intro p q hp hq
    simp only [map_add, LinearMap.add_apply, hp, hq, Polynomial.eval_add, add_smul]
  · intro k a h
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_X]
    change (aeval f (Polynomial.C a * X ^ k)) (f t) = _
    rw [ht, map_smul, h, smul_smul, mul_comm]
private lemma casimir_apply_eq_smul_of_mem_isotypicPartIn (E : GLOps n K V) (hR : SatisfiesGLRelations E) (W : Submodule K V) (ν : Fin n → ℤ) (x : V)
    (hx : x ∈ isotypicPartIn E W ν) : cr_C E x = (cr_c ν : K) • x := by
  have hle : isotypicPartIn E W ν ≤ LinearMap.ker (cr_C E - (cr_c ν : K) • (1 : Module.End K V)) := by
    unfold isotypicPartIn
    rw [Submodule.span_le]
    rintro _ ⟨u, hu, v, _, hH, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    have h1 : cr_C E (u v) = u (cr_C E v) := by
      change (cr_C E * u) v = (u * cr_C E) v
      rw [casimir_commute_of_mem_Umon E hR u hu]
    simp [h1, casimir_apply_eq_smul_of_isHWV E hR ν v hH]
  have h := LinearMap.mem_ker.mp (hle hx)
  simpa [sub_eq_zero] using h
private lemma casimir_apply_eq_smul_of_mem_iSup_isotypic (E : GLOps n K V) (hR : SatisfiesGLRelations E) (Wx : (Fin n → ℤ) → Submodule K V) (c0 : ℤ) (z : V)
    (hz : z ∈ ⨆ ν ∈ {ν : Fin n → ℤ | cr_c ν = c0}, isotypicPartIn E (Wx ν) ν) : cr_C E z = (c0 : K) • z := by
  have hle : (⨆ ν ∈ {ν : Fin n → ℤ | cr_c ν = c0}, isotypicPartIn E (Wx ν) ν)
      ≤ LinearMap.ker (cr_C E - (c0 : K) • (1 : Module.End K V)) := by
    refine iSup₂_le fun ν hν => ?_
    intro x hx
    rw [LinearMap.mem_ker]
    have h := casimir_apply_eq_smul_of_mem_isotypicPartIn E hR (Wx ν) ν x hx
    rw [Set.mem_setOf_eq] at hν
    rw [hν] at h
    simp [h]
  have h := LinearMap.mem_ker.mp (hle hz)
  simpa [sub_eq_zero] using h
end Formalism.MainNotions.G.GLWeightTheory
end
end

set_option autoImplicit false
noncomputable section
open Finset Polynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution [CharZero K] (E : GLOps n K V) (hR : SatisfiesGLRelations E) (Wx : (Fin n → ℤ) → Submodule K V) (z : V)
    (hz : z ∈ ⨆ ν, isotypicPartIn E (Wx ν) ν) (c0 : ℤ) : ∃ r : K[X], r.eval (c0 : K) = 1 ∧
      aeval (cr_C E) r z ∈ ⨆ ν ∈ {ν : Fin n → ℤ | cr_c ν = c0}, isotypicPartIn E (Wx ν) ν := by
  have hK2 : ∀ t ∈ (⨆ ν ∈ {ν : Fin n → ℤ | cr_c ν = c0}, isotypicPartIn E (Wx ν) ν), ∀ p : K[X],
      aeval (cr_C E) p t = p.eval (c0 : K) • t := fun t ht p =>
    aeval_apply_eq_eval_smul_of_eigenvector _ _ t (casimir_apply_eq_smul_of_mem_iSup_isotypic E hR Wx c0 t ht) p
  refine Submodule.iSup_induction (x := z) (fun ν => isotypicPartIn E (Wx ν) ν) hz ?_ ?_ ?_
  · intro ν x hx
    have hxC := casimir_apply_eq_smul_of_mem_isotypicPartIn E hR (Wx ν) ν x hx
    by_cases hc : cr_c ν = c0
    · refine ⟨1, by simp, ?_⟩
      have hm : x ∈ ⨆ ν ∈ {ν : Fin n → ℤ | cr_c ν = c0}, isotypicPartIn E (Wx ν) ν :=
        Submodule.mem_iSup_of_mem ν (Submodule.mem_iSup_of_mem hc hx)
      simpa using hm
    · have hne : (c0 : K) - (cr_c ν : K) ≠ 0 := by
        rw [sub_ne_zero]
        exact fun h => hc (Int.cast_injective h).symm
      refine ⟨Polynomial.C ((c0 : K) - cr_c ν)⁻¹ * (X - Polynomial.C (cr_c ν : K)), ?_, ?_⟩
      · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        exact inv_mul_cancel₀ hne
      · rw [aeval_apply_eq_eval_smul_of_eigenvector _ _ x hxC]
        simp
  · exact ⟨1, by simp, by simp⟩
  · intro x y hx hy
    obtain ⟨r1, e1, m1⟩ := hx
    obtain ⟨r2, e2, m2⟩ := hy
    refine ⟨r1 * r2, by simp [e1, e2], ?_⟩
    rw [LinearMap.map_add]
    refine add_mem ?_ ?_
    · rw [mul_comm, map_mul]
      change aeval (cr_C E) r2 (aeval (cr_C E) r1 x) ∈ _
      rw [hK2 _ m1]
      exact Submodule.smul_mem _ _ m1
    · rw [map_mul]
      change aeval (cr_C E) r1 (aeval (cr_C E) r2 y) ∈ _
      rw [hK2 _ m2]
      exact Submodule.smul_mem _ _ m2
end Formalism.MainNotions.G.GLWeightTheory
