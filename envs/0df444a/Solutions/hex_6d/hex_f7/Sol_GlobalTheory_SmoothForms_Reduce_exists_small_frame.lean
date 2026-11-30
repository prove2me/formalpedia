-- Prove2me | solution 1 for GlobalTheory.SmoothForms.Reduce.exists_small_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:16:36.147111+00:00
-- url     : https://prove2.me/submissions/eebe5a8f-9b18-427e-918e-e4067750b455

import Mathlib
import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_2d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FinitePartPreservesFormDetNormOne
import Definitions.hex_65.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RationalPointsAdelicUnitaryEqUnitary
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_2c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryReductionPolynomialHeightBound
import Theorems.hex_49.hex_1e.Thm_P2M_GlobalTheory_SmoothForms_Reduce_house_zero__d14c95c28e93
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_7b.hex_d5.Thm_GlobalTheory_SmoothForms_house_star
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms Matrix NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
open GlobalTheory GlobalTheory.SmoothForms GlobalTheory.SmoothForms.Reduce
namespace GlobalTheory.SmoothForms.Reduce
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E], OrthoSmall E → ∀ (n : ℕ) (G : Matrix (Fin n) (Fin n) E) (N₀ N : ℤ), (∀ a b, star (G a b) = G b a) → G.det ≠ 0 → N₀ ≠ 0 → N ≠ 0 → ∃ (S : Set E) (C : ℝ) (k : ℕ), S.Finite ∧ (0 : E) ∉ S ∧ ∀ (Λ : Submodule (NumberField.RingOfIntegers E) (Fin n → E)) (d : ℕ), 0 < d → Λ.FG → (∀ x ∈ Λ, ∀ y ∈ Λ, IsIntegral ℤ ((N₀ : E) * ∑ a, ∑ b, x a * G a b * star (y b))) → (∀ y : Fin n → E, (∀ x ∈ Λ, IsIntegral ℤ ((N₀ : E) * ∑ a, ∑ b, y a * G a b * star (x b))) → (N : E) • y ∈ Λ) → (∀ i, (Pi.single i (d : E) : Fin n → E) ∈ Λ) → ∃ (P : Matrix (Fin n) (Fin n) E) (δ : Fin n → E), (∀ j, (fun i => P i j) ∈ Λ) ∧ (∀ i, δ i ∈ S) ∧ Pᵀ * G * P.map star = Matrix.diagonal δ ∧ ∀ i j, NumberField.house (P i j) ≤ C * (d : ℝ) ^ k := by
  intro E _ _ _ hO n G N₀ N hG hdet hN₀ hN
  have hN₀' : (N₀ : E) ≠ 0 := by exact_mod_cast hN₀
  obtain ⟨S, k, hS, hS0, H⟩ := hO n N hN
  let h : (Fin n → E) →ₗ[E] (Fin n → E) →ₗ⋆[E] E :=
    LinearMap.mk₂'ₛₗ _ _ (fun x y => (N₀ : E) * ∑ a, ∑ b, x a * G a b * star (y b))
      (fun x y z => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add])
      (fun c x y => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring)
      (fun x y z => by simp only [Pi.add_apply, star_add, Finset.sum_add_distrib, mul_add])
      (fun c x y => by
        simp only [Pi.smul_apply, smul_eq_mul, starRingEnd_apply, star_mul', Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring)
  have hh : ∀ x y, h x y = (N₀ : E) * ∑ a, ∑ b, x a * G a b * star (y b) := fun _ _ => rfl
  set K : ℝ := house (N₀ : E) * ∑ a, ∑ b, house (G a b) with hK
  have hK0 : 0 ≤ K := mul_nonneg (house_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => house_nonneg _)
  have hle : ∀ (x : Fin n → E) i, house (x i) ≤ ∑ j, house (x j) := fun x i =>
    Finset.single_le_sum (f := fun j => house (x j)) (fun _ _ => house_nonneg _) (Finset.mem_univ i)
  have hs0 : ∀ x : Fin n → E, 0 ≤ ∑ j, house (x j) := fun x => Finset.sum_nonneg fun _ _ => house_nonneg _
  refine ⟨(fun z => (N₀ : E)⁻¹ * z) '' S, (2 * (1 + K)) ^ k, k, hS.image _, ?_, ?_⟩
  · rintro ⟨z, hz, h0⟩
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact inv_ne_zero hN₀' h1
    · exact hS0 (h1 ▸ hz)
  intro Λ d hd hfg hint hdual hsing
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsz : Sized h (Λ.restrictScalars ℤ) N (fun x => (1 + K) * ∑ j, house (x j)) (2 * (1 + K) * d) :=
    { symm := fun x y => by
        simp only [hh, star_mul', star_sum, star_star, star_intCast, hG]
        rw [Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      nondeg := fun y hy => by
        refine Matrix.eq_zero_of_vecMul_eq_zero hdet (funext fun j => ?_)
        have := (mul_eq_zero.1 ((hh _ _).symm.trans (hy (Pi.single j 1)))).resolve_left hN₀'
        simpa [Pi.single_apply, apply_ite, Matrix.vecMul, dotProduct] using this
      fg := hfg.restrictScalars
      stable := fun a ha x hx => Λ.smul_mem (⟨a, ha⟩ : 𝓞 E) hx
      int := hint
      dual := hdual
      two_le := by nlinarith
      nonneg := fun x => mul_nonneg (by linarith) (hs0 x)
      add_le := fun x y => by
        rw [← mul_add, ← Finset.sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => house_add_le _ _) (by linarith)
      smul_le := fun a x => by
        rw [mul_left_comm, Finset.mul_sum _ _ (house a)]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => house_mul_le _ _) (by linarith)
      form_le := fun x y => by
        have h1 : house (∑ a, ∑ b, x a * G a b * star (y b)) ≤
            (∑ a, ∑ b, house (G a b)) * ((∑ j, house (x j)) * ∑ j, house (y j)) := by
          rw [Finset.sum_mul]
          refine (house_sum_le_sum_house _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          rw [Finset.sum_mul]
          refine (house_sum_le_sum_house _ _).trans (Finset.sum_le_sum fun b _ => ?_)
          refine (house_mul_le _ _).trans ?_
          rw [house_star]
          calc house (x a * G a b) * house (y b) ≤ (house (x a) * house (G a b)) * house (y b) :=
                mul_le_mul_of_nonneg_right (house_mul_le _ _) (house_nonneg _)
            _ = house (G a b) * (house (x a) * house (y b)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (hle x a) (hle y b) (house_nonneg _) (hs0 x))
                (house_nonneg _)
        have h2 := mul_nonneg (hs0 x) (hs0 y)
        calc house (h x y) ≤ house (N₀ : E) * house (∑ a, ∑ b, x a * G a b * star (y b)) := house_mul_le _ _
          _ ≤ K * ((∑ j, house (x j)) * ∑ j, house (y j)) := by
            rw [hK, mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (house_nonneg _)
          _ ≤ ((1 + K) * (1 + K)) * ((∑ j, house (x j)) * ∑ j, house (y j)) :=
            mul_le_mul_of_nonneg_right (by nlinarith) h2
          _ = _ := by ring
      span := by
        rw [eq_top_iff, ← (Pi.basisFun E (Fin n)).span_eq, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        have h1 : ∑ j, house ((Pi.single i (d : E) : Fin n → E) j) = d := by
          rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, house_zero']) (by simp),
            Pi.single_eq_same]
          simpa using house_intCast (K := E) d
        have h2 : (Pi.basisFun E (Fin n)) i = (d : E)⁻¹ • (Pi.single i (d : E) : Fin n → E) := by
          have : (d : E) ≠ 0 := by exact_mod_cast hd.ne'
          rw [← Pi.single_smul', smul_eq_mul, inv_mul_cancel₀ this, Pi.basisFun_apply]
        rw [h2]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨hsing i, ?_⟩)
        rw [h1]; nlinarith }
  obtain ⟨v, h1, h2, h3⟩ := H _ h _ _ _ (by simp) hsz
  refine ⟨Matrix.of fun i j => v j i, fun i => (N₀ : E)⁻¹ * h (v i) (v i), h1, fun i => ⟨_, (h3 i).1, rfl⟩, ?_, ?_⟩
  · ext i j
    have e : ((Matrix.of fun i j => v j i)ᵀ * G * (Matrix.of fun i j => v j i).map star) i j =
        (N₀ : E)⁻¹ * h (v i) (v j) := by
      rw [hh, inv_mul_cancel_left₀ hN₀', Finset.sum_comm]
      simp [Matrix.mul_apply, Finset.sum_mul]
    rw [e, Matrix.diagonal_apply]
    split_ifs with hij
    · rw [hij]
    · rw [h2 i j hij, mul_zero]
  · intro i j
    rw [← mul_pow]
    have := hle (v j) i
    have h4 := hs0 (v j)
    refine le_trans ?_ (h3 j).2
    change house (v j i) ≤ _
    nlinarith
end GlobalTheory.SmoothForms.Reduce
