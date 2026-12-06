-- Prove2me | solution 1 for GlobalTheory.FieldSize.exists_rich_small_of_rayField
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:25:53.863331+00:00
-- url     : https://prove2.me/submissions/5e73e6a0-7722-412b-a725-71e443b7dd27

import Mathlib
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_5b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRichSmall
import Definitions.hex_69.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeWeberRay
import Definitions.hex_28.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeberSetSubsetRayFieldStatement
import Definitions.hex_32.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsRayIntermediateField
import Theorems.hex_e8.hex_8a.Thm_Formalism_BasicNotions_factEmb
import Theorems.hex_61.hex_7d.Thm_Formalism_HC_HostAx_hostE_isGalois
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_06.hex_18.Thm_GlobalTheory_FieldSize_SmallField_exists_chain
import Theorems.hex_bc.hex_3d.Thm_GlobalTheory_FieldSize_SmallField_exists_roots
import Theorems.hex_57.hex_22.Thm_GlobalTheory_FieldSize_SmallField_exists_weber_of_rayField
import Theorems.hex_c3.hex_66.Thm_GlobalTheory_FieldSize_SmallField_log_mul_pred_le
import Theorems.hex_86.hex_73.Thm_GlobalTheory_FieldSize_SmallField_odd_level
import Theorems.hex_fd.hex_06.Thm_GlobalTheory_FieldSize_SmallField_sz_mono
import Theorems.hex_7e.hex_6e.Thm_GlobalTheory_FieldSize_finiteDimensional_of_sz
import Theorems.hex_a9.hex_3f.Thm_GlobalTheory_FieldSize_sz_fieldRange_embedding
import Theorems.hex_2a.hex_4d.Thm_GlobalTheory_Mem_BaseExt_conjugate_emb_apply
import Theorems.hex_78.hex_57.Thm_GlobalTheory_Mem_BaseExt_prod_typeExp
import Theorems.hex_2f.hex_20.Thm_GlobalTheory_Mem_BaseExt_typeExp_add
import Theorems.hex_bf.hex_81.Thm_GlobalTheory_T_exists_capitulation_field_size
import Theorems.hex_13.hex_26.Thm_GlobalTheory_T_exists_field_ideals_principal
import Theorems.hex_62.hex_78.Thm_GlobalTheory_T_exists_imag_quadratic_host
import Theorems.hex_6f.hex_9b.Thm_GlobalTheory_T_field_size_monotone
import Theorems.hex_11.hex_38.Thm_GlobalTheory_T_field_size_sup_add
import Theorems.hex_1d.hex_72.Thm_GlobalTheory_T_host_xi_order_bounds
import Theorems.hex_b3.hex_2f.Thm_GlobalTheory_log_classNumber_le_log_abs_discr_div
import Theorems.hex_94.hex_cb.Thm_GlobalTheory_sum_sizes_le_ring_polynomial
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.Mem
open Formalism.BasicNotions NumberField IsDedekindDomain
attribute [local instance] Pre.wordFin
namespace Pre
variable (B : Pre)
end Pre
end GlobalTheory.Mem
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory.Mem GlobalTheory.FinalJoin GlobalTheory.FinalJoin2 GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory GlobalTheory.FieldSize
open SmallField GlobalTheory.Mem.BaseExt
theorem solution : GlobalTheory.NT.RayField → ∀ P : Pre, ∃ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F ∧
    Rich P F ∧ ∀ L : ℝ, HostSz P.host L → Sz F (poR P.R L) (poR P.R L) := by
  intro hW P
  have hcm : IsCMField P.host.E := P.host.isCMField_hostE
  have hgal : IsGalois ℚ P.host.E := P.host.hostE_isGalois
  obtain ⟨K, _, _, hK2, -, hKd, hKE, hlat, hdeg⟩ := GlobalTheory.T.exists_imag_quadratic_host P.R P.host
  have hg0 := (P.host.g_prime 0).pos
  have hg1 := (P.host.g_prime 1).pos
  have hp := (P.level_prime _ P.host.pde_level.1).pos
  have hp' := (P.level_prime _ P.host.pde_level.2).pos
  have hE := sz_fieldRange_embedding P.host.E P.host.φ₀
  set lE : ℝ := Real.log |((discr P.host.E : ℤ) : ℝ)| / Module.finrank ℚ P.host.E with hlE
  set lh : ℝ := Real.log (classNumber P.host.E) with hlh
  have hlE0 : 0 ≤ lE := by
    refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
    exact_mod_cast Int.one_le_abs (discr_ne_zero P.host.E)
  have hdeg0 : 0 ≤ Real.log (Module.finrank ℚ P.host.E) := Real.log_natCast_nonneg _
  have hdK : Real.log |(discr K : ℝ)| ≤ 2 * lE := by
    obtain ⟨_, -, h⟩ := GlobalTheory.T.field_size_monotone.2 _ _ _ _ hKE hE
    have h' : Real.log |(discr K : ℝ)| / Module.finrank ℚ K ≤ lE := h
    rw [hK2] at h'
    push_cast at h'
    linarith
  have hE' := sz_mono hE (le_add_of_nonneg_right hlE0) (le_add_of_nonneg_left hdeg0)
  obtain ⟨W, hWs, hWc⟩ := exists_weber_of_rayField hW K hK2 hKd (P.host.g 0 * P.host.g 1 * P.host.pde)
    (odd_level P P.host.pde_level.1).1 (odd_level P P.host.pde_level.1).2
  obtain ⟨W', hWs', hWc'⟩ := exists_weber_of_rayField hW K hK2 hKd (P.host.g 0 * P.host.g 1 * P.host.pde')
    (odd_level P P.host.pde_level.2).1 (odd_level P P.host.pde_level.2).2
  have h0 := GlobalTheory.T.field_size_sup_add _ _ _ _ _ _ (GlobalTheory.T.field_size_sup_add _ _ _ _ _ _ hE' hWs) hWs'
  obtain ⟨F₁, l1, s1, r1⟩ := exists_roots [P.restRowsFiniteGroupCard, P.host.g 0 * (P.host.g 0 - 1), P.host.g 1 * (P.host.g 1 - 1),
    3 ^ 4, 5 ^ 4, P.host.pde, P.host.pde',
      classNumber P.host.E, xiOrd P.host (P.host.g 0 * P.host.g 1 * P.host.pde),
      xiOrd P.host (P.host.g 0 * P.host.g 1 * P.host.pde')] _ _ h0
  have hφ : ∀ x, P.host.φ₀ x ∈ F₁ := fun x =>
    l1 ((le_sup_left : _ ≤ _ ⊔ W') ((le_sup_left : _ ≤ _ ⊔ W) ⟨x, rfl⟩))
  obtain ⟨F₂, l2, s2, c2⟩ := GlobalTheory.T.exists_field_ideals_principal P.host.E P.host.φ₀ F₁ _ _ s1 hφ
  have hτ : ∀ (τ : P.host.E →+* ℂ) x, τ x ∈ F₂ := fun τ x => by
    obtain ⟨g, rfl⟩ := (factEmb P.R P.host).1.2 τ
    exact l2 (hφ (P.host.sigmaOf g x))
  obtain ⟨F, l3, s3, c3⟩ := exists_chain (fun j K => ∀ 𝔞 : Ideal (𝓞 P.host.E), 𝔞 ≠ ⊥ → ∃ β : K, β ≠ 0 ∧
      Submodule.span (𝓞 K) {β} = ∏ τ : P.host.E →+* ℂ, Submodule.span (𝓞 K)
        {x : K | ∃ a ∈ 𝔞, (x : ℂ) = τ (a : P.host.E)} ^ typeExp P.host (P.R.sigW j).1 (P.R.sigW j).2 τ ∧
      ∀ σ : K →+* ℂ, ‖σ β‖ ^ 2 = (Ideal.absNorm 𝔞 : ℝ) ^ ((P.R.sigW j).1 + (P.R.sigW j).2)) lh F₂ _ s2
    (fun j G b hG hs => by
      obtain ⟨G', g1, g2, g3⟩ := GlobalTheory.T.exists_capitulation_field_size P.host.E _ _ (typeExp_add P.host (P.R.sigW j).1 (P.R.sigW j).2) G b b hs
        fun τ x => hG (hτ τ x)
      exact ⟨G', g1, g2, fun K hK h => g3 K h⟩) P.R.m
  have hfd := finiteDimensional_of_sz s3
  have l : F₁ ≤ F := l2.trans l3
  refine ⟨F, hfd, ⟨fun x => l (hφ x), fun N hN => l (r1 N hN), c2 F l3, ?_, ?_⟩, ?_⟩
  · intro j j1 j2 𝔞 h𝔞
    obtain ⟨β, hβ, hsp, hn⟩ := c3 F hfd le_rfl j j1 j2 𝔞 h𝔞
    refine ⟨β, hβ, ?_, hn⟩
    rw [hsp, prod_typeExp]
    refine Finset.prod_congr rfl fun g _ => ?_
    simp only [conjugate_emb_apply]
    rfl
  · intro L hL p hpm z hz
    have hL' : ∀ z, z ∈ L.lattice ↔ ∃ a : 𝓞 K, ((a : K) : ℂ) = z := fun z => (hL z).trans (hlat z)
    refine l (l1 ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
    rcases hpm with rfl | rfl
    · exact (le_sup_left : _ ≤ _ ⊔ W') ((le_sup_right : W ≤ _ ⊔ W) (hWc L hL' hz))
    · exact (le_sup_right : W' ≤ _ ⊔ W') (hWc' L hL' hz)
  · intro L hL
    obtain ⟨hG, hxi, hf8, hm⟩ := GlobalTheory.T.host_xi_order_bounds P L hL
    have hx := (hxi P.host.pde (by simp)).2
    have hx' := (hxi P.host.pde' (by simp)).2
    have hcl := GlobalTheory.log_classNumber_le_log_abs_discr_div P.host.E P.R.f hdeg
    have hlE' : lE = Real.log |((discr P.host.E : ℤ) : ℝ)| / (2 * P.R.f) := by rw [hlE, hdeg]; push_cast; rfl
    rw [← hlE'] at hcl
    have hrd := hL.rd
    rw [← hlE'] at hrd
    have hL4 := hL.len
    have hnum := GlobalTheory.sum_sizes_le_ring_polynomial P.R.f P.R.r P.R.m L lE lh (Real.log P.restRowsFiniteGroupCard) (by exact_mod_cast hf8)
      (by exact_mod_cast hL.rank) (by exact_mod_cast hm) (Nat.cast_nonneg _) hL4 hrd hlE0 hL.deg hcl hG
    have hlh0 : 0 ≤ lh := Real.log_natCast_nonneg _
    have a0 := hL.g 0
    have a1 := hL.g 1
    obtain ⟨a2, a3⟩ := hL.p
    have b0 := log_mul_pred_le (P.host.g 0)
    have b1 := log_mul_pred_le (P.host.g 1)
    have hn : ∀ p : ℕ, 0 < p → Real.log ((P.host.g 0 * P.host.g 1 * p : ℕ) : ℝ) =
        Real.log (P.host.g 0) + Real.log (P.host.g 1) + Real.log p := fun p h => by
      push_cast
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    have n1 := hn _ hp
    have n2 := hn _ hp'
    have d1 : Real.log (Module.finrank ℚ P.host.E) ≤ 1 + L := by
      rw [hdeg]; push_cast
      rw [Real.log_mul (by norm_num) (by positivity)]
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      have := hL.deg
      linarith
    have e3 : Real.log ((3 ^ 4 : ℕ) : ℝ) ≤ 8 := by
      push_cast
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      rw [show (81 : ℝ) = 3 ^ 4 by norm_num, Real.log_pow]; push_cast; linarith
    have e5 : Real.log ((5 ^ 4 : ℕ) : ℝ) ≤ 16 := by
      push_cast
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num)
      rw [show (625 : ℝ) = 5 ^ 4 by norm_num, Real.log_pow]; push_cast; linarith
    refine sz_mono s3 ?_ ?_ <;>
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, poR]
      rw [← hlh] at hx hx' ⊢
      rw [n1, n2]
      generalize Real.log ((3 ^ 4 : ℕ) : ℝ) = x3 at e3 ⊢
      generalize Real.log ((5 ^ 4 : ℕ) : ℝ) = x5 at e5 ⊢
      linarith only [hx, hx', hnum, hlh0, a0, a1, a2, a3, b0, b1, d1, e3, e5, hdK, hrd, hL4]
