-- Prove2me | solution 1 for GlobalTheory.UnitaryTriSplit.factor_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:56:27.12731+00:00
-- url     : https://prove2.me/submissions/9c55eee5-63ff-4e7b-81b5-e07bcbccbcee

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_d6.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicPlaceDecomposition
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_da.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeStableAlmostAllPlacesLeftStatement
import Definitions.hex_7c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeStableAlmostAllPlacesRightStatement
import Definitions.hex_37.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLocalFactorFinitePlace
import Theorems.hex_35.hex_ee.Thm_GlobalTheory_UnitaryTriSplit_evI_eq
import Theorems.hex_10.hex_97.Thm_GlobalTheory_UnitaryTriSplit_evFin_idemInf
import Theorems.hex_e3.hex_8f.Thm_GlobalTheory_UnitaryTriSplit_fstA_idemInf
import Theorems.hex_08.hex_b8.Thm_GlobalTheory_UnitaryTriSplit_fstA_idemSet
import Theorems.hex_ff.hex_92.Thm_GlobalTheory_UnitaryTriSplit_evFin_idemSet_mem
import Theorems.hex_5a.hex_fc.Thm_GlobalTheory_UnitaryTriSplit_evFin_idemSet_not_mem
import Theorems.hex_df.hex_46.Thm_GlobalTheory_UnitaryTriSplit_idemSet_mul_self
import Theorems.hex_90.hex_b4.Thm_GlobalTheory_UnitaryTriSplit_mul_idemSet_of
import Theorems.hex_c4.hex_41.Thm_GlobalTheory_UnitaryTriSplit_idemInf_mul_idemSet
import Theorems.hex_e1.hex_30.Thm_GlobalTheory_UnitaryTriSplit_idemInf_mul_self
import Theorems.hex_4d.hex_a4.Thm_GlobalTheory_UnitaryTriSplit_mul_idemInf_of_evI
import Theorems.hex_a0.hex_6a.Thm_GlobalTheory_UnitaryTriSplit_mixM_one_left
import Theorems.hex_ea.hex_94.Thm_GlobalTheory_UnitaryTriSplit_mixM_sub_one
import Theorems.hex_aa.hex_93.Thm_GlobalTheory_UnitaryTriSplit_mixM_mul_orth
import Theorems.hex_9c.hex_a1.Thm_GlobalTheory_UnitaryTriSplit_mixM_mul_of_smul
import Theorems.hex_30.hex_a2.Thm_GlobalTheory_UnitaryTriSplit_mul_mixM_of_smul
import Theorems.hex_f5.hex_db.Thm_GlobalTheory_UnitaryTriSplit_mat_mixU
import Theorems.hex_6a.hex_6e.Thm_GlobalTheory_UnitaryTriSplit_mat_inv_mixU
import Theorems.hex_a6.hex_59.Thm_GlobalTheory_UnitaryTriSplit_mat_mul
import Theorems.hex_5d.hex_1f.Thm_GlobalTheory_UnitaryTriSplit_mat_inv_mul
import Theorems.hex_a0.hex_3f.Thm_GlobalTheory_UnitaryTriSplit_mat_injective
import Theorems.hex_1a.hex_4c.Thm_GlobalTheory_UnitaryTriSplit_finite_bad
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_9e.hex_67.Thm_GlobalTheory_CompactDualExists_mat_injective
import Theorems.hex_3d.hex_4f.Thm_GlobalTheory_LatVac_latAtV_at_stable
import Theorems.hex_b5.hex_2a.Thm_GlobalTheory_Mem_VolExists_mat_mul
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_e4.hex_09.Thm_GlobalTheory_VolPairExists_mat_injective
import Theorems.hex_2d.hex_fc.Thm_GlobalTheory_VolPairExists_mat_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.UnitaryTriSplit
open Matrix GlobalTheory.UnitaryPlaceSplit
namespace GlobalTheory.UnitaryTriSplit
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ (v : Pl F) (g : UA σ G.V'.J) (h : UA σ G.W.J), (∀ u : AF F, At (evFin F v) u → u • (mat g - 1) = 0) →
    (∀ u : AF F, At (evFin F v) u → u • (mat h - 1) = 0) →
    ∀ (φ : ∀ w : Pl F, (Fin a' × Fin (a + a') → Fv F w) → ℂ), (∀ᶠ w in Filter.cofinite, φ w = G.M'.vac w) →
    ∃ (S : Finset (Pl F)) (g₁ g₂ g₃ : UA σ G.V'.J) (h₁ h₂ h₃ : UA σ G.W.J), v ∉ S ∧
      g = g₁ * g₂ * g₃ ∧ h = h₁ * h₂ * h₃ ∧ At (evI F) (mat g₁ - 1) ∧ At (evI F) (mat h₁ - 1) ∧
      (∀ u : AF F, (∀ w ∈ S, evFin F w u = 0) → u • (mat g₂ - 1) = 0) ∧
      (∀ u : AF F, (∀ w ∈ S, evFin F w u = 0) → u • (mat h₂ - 1) = 0) ∧
      (∀ u : AF F, At (evI F) u → u • (mat g₃ - 1) = 0) ∧ (∀ u : AF F, At (evI F) u → u • (mat h₃ - 1) = 0) ∧
      (∀ w, (w = v ∨ w ∈ S) → ∀ u : AF F, At (evFin F w) u → u • (mat g₃ - 1) = 0) ∧
      (∀ w, (w = v ∨ w ∈ S) → ∀ u : AF F, At (evFin F w) u → u • (mat h₃ - 1) = 0) ∧
      (∀ w, w ≠ v → w ∉ S → ∀ γ, (mat g₃ * γ * Matrix.transpose (mat h₃) ∈ latAtV G.V' G.W w ↔ γ ∈ latAtV G.V' G.W w)) ∧
      (∀ w, w ≠ v → w ∉ S → φ w = G.M'.vac w) := by
  intro F E _ _ _ _ _ σ B a a' G X om om' hT v g h hg hh φ hφ
  classical
  have hX := hT.geo.hV'.lat
  have hY := hT.geo.hW.lat
  have hfin := ((Filter.eventually_cofinite.1 hφ).union (finite_bad G.V' G.W hX hY (mat g) (mat h))).union
    (finite_bad G.V' G.W hX hY (mat g⁻¹) (mat h⁻¹))
  obtain ⟨S, hSdef⟩ : ∃ S : Finset (Pl F), S = hfin.toFinset.erase v := ⟨_, rfl⟩
  have hout : ∀ w, w ≠ v → w ∉ S → w ∉ hfin.toFinset := fun w hwv hwS hm =>
    hwS (hSdef ▸ Finset.mem_erase.2 ⟨hwv, hm⟩)
  obtain ⟨e₁, e₂, h11, h22, h12, hI1, hS2, hfst1, hfst2, hevS, hevN⟩ : ∃ e₁ e₂ : AF F, e₁ * e₁ = e₁ ∧ e₂ * e₂ = e₂ ∧
      e₁ * e₂ = 0 ∧ (∀ u, evI F u = 0 → u * e₁ = 0) ∧ (∀ u : AF F, (∀ w ∈ S, evFin F w u = 0) → u * e₂ = 0) ∧
      fstA F e₁ = 1 ∧ fstA F e₂ = 0 ∧ (∀ w ∈ S, evFin F w (e₁ + e₂) = 1) ∧ (∀ w ∉ S, evFin F w (e₁ + e₂) = 0) :=
    ⟨idemInf F, idemSet S, idemInf_mul_self, idemSet_mul_self S, idemInf_mul_idemSet S, fun u hu => mul_idemInf_of_evI hu,
      fun u hu => mul_idemSet_of hu, fstA_idemInf, fstA_idemSet S,
      fun w hw => by rw [map_add, evFin_idemInf, evFin_idemSet_mem hw, zero_add],
      fun w hw => by rw [map_add, evFin_idemInf, evFin_idemSet_not_mem hw, zero_add]⟩
  obtain ⟨e, he⟩ : ∃ e, e₁ + e₂ = e := ⟨_, rfl⟩
  have hee : e * e = e := by
    rw [← he, add_mul, mul_add, mul_add, h11, h22, h12, mul_comm e₂ e₁, h12, zero_add, add_zero]
  have h33 : (1 - e) * (1 - e) = 1 - e := by rw [sub_mul, one_mul, mul_sub, mul_one, hee, sub_self, sub_zero]
  have he3 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, hee, sub_self]
  have hevI : evI F (1 - e) = 0 := by
    rw [evI_eq, map_sub, map_one, ← he, map_add, hfst1, hfst2, add_zero, sub_self, map_zero]
  rw [he] at hevS hevN
  have hevS' : ∀ w ∈ S, evFin F w (1 - e) = 0 := fun w hw => by rw [map_sub, map_one, hevS w hw, sub_self]
  refine ⟨S, mixU e₁ h11 g, mixU e₂ h22 g, mixU (1 - e) h33 g, mixU e₁ h11 h, mixU e₂ h22 h, mixU (1 - e) h33 h,
    by rw [hSdef]; exact Finset.notMem_erase v _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine mat_injective ?_
    rw [mat_mul, mat_mul, mat_mixU, mat_mixU, mat_mixU, mixM_mul_orth h12, he, mixM_mul_orth he3, add_sub_cancel,
      mixM_one_left]
  · refine mat_injective ?_
    rw [mat_mul, mat_mul, mat_mixU, mat_mixU, mat_mixU, mixM_mul_orth h12, he, mixM_mul_orth he3, add_sub_cancel,
      mixM_one_left]
  · intro u hu
    rw [mat_mixU, mixM_sub_one, smul_smul, hI1 u hu, zero_smul]
  · intro u hu
    rw [mat_mixU, mixM_sub_one, smul_smul, hI1 u hu, zero_smul]
  · intro u hu
    rw [mat_mixU, mixM_sub_one, smul_smul, hS2 u hu, zero_smul]
  · intro u hu
    rw [mat_mixU, mixM_sub_one, smul_smul, hS2 u hu, zero_smul]
  · intro u hu
    have h0 : (1 - e) • u = 0 := hu (1 - e) hevI
    rw [mat_mixU, mixM_sub_one, smul_smul, mul_comm, ← smul_eq_mul, h0, zero_smul]
  · intro u hu
    have h0 : (1 - e) • u = 0 := hu (1 - e) hevI
    rw [mat_mixU, mixM_sub_one, smul_smul, mul_comm, ← smul_eq_mul, h0, zero_smul]
  · rintro w (rfl | hw) u hu
    · rw [mat_mixU, mixM_sub_one, smul_smul]
      refine hg _ fun u' hu' => ?_
      rw [smul_eq_mul, ← mul_assoc, ← smul_eq_mul u' u, hu u' hu', zero_mul]
    · have h0 : (1 - e) • u = 0 := hu (1 - e) (hevS' w hw)
      rw [mat_mixU, mixM_sub_one, smul_smul, mul_comm, ← smul_eq_mul, h0, zero_smul]
  · rintro w (rfl | hw) u hu
    · rw [mat_mixU, mixM_sub_one, smul_smul]
      refine hh _ fun u' hu' => ?_
      rw [smul_eq_mul, ← mul_assoc, ← smul_eq_mul u' u, hu u' hu', zero_mul]
    · have h0 : (1 - e) • u = 0 := hu (1 - e) (hevS' w hw)
      rw [mat_mixU, mixM_sub_one, smul_smul, mul_comm, ← smul_eq_mul, h0, zero_smul]
  · intro w hwv hwS γ
    have hw' := hout w hwv hwS
    rw [Set.Finite.mem_toFinset] at hw'
    have good1 : ∀ γ ∈ latAtV G.V' G.W w, mat g * γ * (mat h)ᵀ ∈ latAtV G.V' G.W w := by
      by_contra hc; exact hw' (Or.inl (Or.inr hc))
    have good2 : ∀ γ ∈ latAtV G.V' G.W w, mat g⁻¹ * γ * (mat h⁻¹)ᵀ ∈ latAtV G.V' G.W w := by
      by_contra hc; exact hw' (Or.inr hc)
    have hsm : ∀ γ ∈ latAtV G.V' G.W w, e • γ = 0 := fun γ hγ =>
      (GlobalTheory.LatVac.latAtV_at_stable G.V' G.W w).1 γ hγ e (hevN w hwS)
    constructor
    · intro hδ
      have hδe := hsm _ hδ
      have key : γ = mat (mixU (1 - e) h33 g)⁻¹ * (mat (mixU (1 - e) h33 g) * γ * (mat (mixU (1 - e) h33 h))ᵀ) *
          (mat (mixU (1 - e) h33 h)⁻¹)ᵀ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mat_inv_mul, Matrix.one_mul, Matrix.mul_assoc,
          ← Matrix.transpose_mul, mat_inv_mul, Matrix.transpose_one, Matrix.mul_one]
      rw [key, mat_inv_mixU, mat_inv_mixU, mixM_mul_of_smul e _ hδe,
        mul_mixM_of_smul e _ (by rw [← Matrix.mul_smul, hδe, Matrix.mul_zero])]
      exact good2 _ hδ
    · intro hγ
      rw [mat_mixU, mat_mixU, mixM_mul_of_smul e _ (hsm γ hγ),
        mul_mixM_of_smul e _ (by rw [← Matrix.mul_smul, hsm γ hγ, Matrix.mul_zero])]
      exact good1 γ hγ
  · intro w hwv hwS
    have hw' := hout w hwv hwS
    rw [Set.Finite.mem_toFinset] at hw'
    by_contra hc
    exact hw' (Or.inl (Or.inl hc))
end GlobalTheory.UnitaryTriSplit
