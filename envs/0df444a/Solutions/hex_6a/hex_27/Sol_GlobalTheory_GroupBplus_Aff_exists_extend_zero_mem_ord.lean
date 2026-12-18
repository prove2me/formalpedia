-- Prove2me | solution 1 for GlobalTheory.GroupBplus.Aff.exists_extend_zero_mem_ord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T02:40:51.404732+00:00
-- url     : https://prove2.me/submissions/8df5f70d-0561-4c6c-8462-03cf52f805eb

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_e0.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFunctionDenominatorStatement
import Definitions.hex_86.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrechartTranslationMapStatement
import Definitions.hex_56.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrechartTranslateOrder
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_ca.hex_1e.Thm_GlobalTheory_AffineThickening_Lifts_zero
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_ce.hex_38.Thm_GlobalTheory_GroupBplus_Aff_tors_mul_val
import Theorems.hex_e1.hex_a0.Thm_GlobalTheory_GroupBplus_Aff_tors_one_val
import Theorems.hex_ac.hex_70.Thm_GlobalTheory_HeckeTate_IsUnimod_bij
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_76.hex_12.Thm_GlobalTheory_ProjVar_CxExt_induction
import Theorems.hex_97.hex_0c.Thm_GlobalTheory_RigidGeneric_Agr_zero
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_ed.hex_83.Thm_GlobalTheory_T_prechart_translation_map
import Theorems.hex_5d.hex_06.Thm_GlobalTheory_T_torsion_function_denominator
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_f1.hex_03.Thm_ReciprocityTheory_L2DbarEstimates_Y_zero
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.GroupBplus.Aff.tors_mul_val
attribute [local simp] GlobalTheory.GroupBplus.Aff.tors_one_val



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
namespace GlobalTheory.GroupBplus.Aff
theorem _root_.solution : ∀ (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [IsAlgClosed K] [CharZero K] [Algebra R K] [IsFractionRing R K] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ (N : ℕ), N ≠ 0 → ∀ (q : PrimeSpectrum R) (c : PreChart G N q), c.IsGrp → ∀ (s₀ : Tors G N K) (u : c.C), ∃ (k : ℕ) (g : Tors G N K → K), g ∈ ord G N K ∧ (∀ ψ : c.C →ₐ[R] K, g (s₀ * torsMap ψ c.j) = algebraMap R K c.r ^ k * ψ u) ∧ ∀ x, (∀ ψ : c.C →ₐ[R] K, x ≠ s₀ * torsMap ψ c.j) → g x = 0 := by
  intro R K _ _ _ _ _ _ _ _ G _ _ hG N hN q c hc s₀ u
  classical
  have hinj : ∀ ψ ψ' : c.C →ₐ[R] K, torsMap ψ c.j = torsMap ψ' c.j → ψ = ψ' := fun ψ ψ' h =>
    (c.bij K).injOn (Set.mem_univ _) (Set.mem_univ _) h
  have hpowval : ∀ (x : Tors G N K) (n : ℕ), (x ^ n).1 = x.1 ^ n := by
    intro x n
    induction n with
    | zero => rw [pow_zero, pow_zero, tors_one_val]
    | succ n ih => rw [pow_succ, pow_succ, tors_mul_val, ih]
  have hkill : ∀ x : Tors G N K, x ^ N = 1 := fun x => Subtype.ext (by rw [hpowval, x.2, tors_one_val])
  have hpow : ∀ (ψ : c.C →ₐ[R] K) (n : ℕ), ∃ ψ' : c.C →ₐ[R] K, torsMap ψ' c.j = torsMap ψ c.j ^ (n + 1) := by
    intro ψ n
    induction n with
    | zero => exact ⟨ψ, by rw [zero_add, pow_one]⟩
    | succ n ih =>
      obtain ⟨ψ', h⟩ := ih
      obtain ⟨ψ'', h'⟩ := hc.2 K ψ' ψ
      exact ⟨ψ'', by rw [h', h, ← pow_succ]⟩
  have hinv : ∀ ψ : c.C →ₐ[R] K, ∃ ψ' : c.C →ₐ[R] K, torsMap ψ' c.j = (torsMap ψ c.j)⁻¹ := by
    intro ψ
    obtain ⟨ψ', h⟩ := hpow ψ (2 * N - 2)
    refine ⟨ψ', ?_⟩
    rw [h]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, show 2 * N - 2 + 1 + 1 = N * 2 by omega, pow_mul, hkill, one_pow]
  let f : Tors G N K → K := fun x =>
    if h : ∃ ψ : c.C →ₐ[R] K, x = s₀ * torsMap ψ c.j then h.choose u else 0
  have hf : ∀ ψ : c.C →ₐ[R] K, f (s₀ * torsMap ψ c.j) = ψ u := by
    intro ψ
    have h : ∃ ψ' : c.C →ₐ[R] K, s₀ * torsMap ψ c.j = s₀ * torsMap ψ' c.j := ⟨ψ, rfl⟩
    have e : ψ = h.choose := hinj _ _ (mul_left_cancel h.choose_spec)
    show (if h : ∃ ψ' : c.C →ₐ[R] K, s₀ * torsMap ψ c.j = s₀ * torsMap ψ' c.j then h.choose u else 0) = _
    rw [dif_pos h, ← e]
  have hf0 : ∀ x, (∀ ψ : c.C →ₐ[R] K, x ≠ s₀ * torsMap ψ c.j) → f x = 0 := by
    intro x hx
    exact dif_neg (fun ⟨ψ, h⟩ => hx ψ h)
  have hmem : ∀ s : Tors G N K, ∃ a : c.C, ∀ ψ : c.C →ₐ[R] K, ψ a = f (s * torsMap ψ c.j) := by
    intro s
    by_cases h : ∃ ψ₁ ψ₂ : c.C →ₐ[R] K, s * torsMap ψ₁ c.j = s₀ * torsMap ψ₂ c.j
    · obtain ⟨ψ₁, ψ₂, h⟩ := h
      obtain ⟨ψ₃, h₃⟩ := hinv ψ₁
      obtain ⟨ψ₀, h₀⟩ := hc.2 K ψ₂ ψ₃
      have hs : s = s₀ * torsMap ψ₀ c.j := by
        rw [h₀, h₃, ← _root_.mul_assoc, ← h, mul_inv_cancel_right]
      obtain ⟨T, hT⟩ := GlobalTheory.T.prechart_translation_map R K G N q c hc ψ₀
      refine ⟨T u, fun ψ => ?_⟩
      rw [hs, _root_.mul_assoc, ← hT, hf]
      rfl
    · refine ⟨0, fun ψ => ?_⟩
      rw [map_zero, hf0 _ (fun ψ' h' => h ⟨ψ, ψ', h'⟩)]
  obtain ⟨k, hk⟩ := GlobalTheory.T.torsion_function_denominator R K G hG N hN q c hc f hmem
  refine ⟨k, c.r ^ k • f, hk, fun ψ => ?_, fun x hx => ?_⟩
  · rw [Pi.smul_apply, hf, Algebra.smul_def, map_pow]
  · rw [Pi.smul_apply, hf0 x hx, smul_zero]
end GlobalTheory.GroupBplus.Aff
