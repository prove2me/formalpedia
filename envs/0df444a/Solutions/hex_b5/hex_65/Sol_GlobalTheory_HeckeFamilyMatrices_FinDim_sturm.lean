-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.FinDim.sturm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:30:36.50488+00:00
-- url     : https://prove2.me/submissions/e2c48bf1-3cee-461d-81df-61f2bdd0c89e

import Mathlib
import Definitions.hex_52.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EtaSixProductDifferentiable
import Definitions.hex_2a.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteDimensionalModularFormCuspForm
import Theorems.hex_6a.hex_fd.Thm_GlobalTheory_HeckeFamilyMatrices_FinDim_bigO_qParam_pow
import Theorems.hex_46.hex_03.Thm_GlobalTheory_HeckeFamilyMatrices_FinDim_coeff_eq_zero_of_bigO
import Theorems.hex_50.hex_8b.Thm_GlobalTheory_HeckeFamilyMatrices_FinDim_qParam_pow_bigO
import Theorems.hex_21.hex_aa.Thm_GlobalTheory_HeckeFamilyMatrices_FinDim_norm_bigO

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices UpperHalfPlane ModularForm
open scoped MatrixGroups ModularForm Manifold
noncomputable section
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.FinDim
open Asymptotics Filter Topology Function
namespace GlobalTheory.HeckeFamilyMatrices.FinDim
theorem _root_.solution {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {h : ℝ} (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) (k : ℤ) :
    ∃ m : ℕ, ∀ f : ModularForm Γ k, (∀ n < m, (qExpansion h f).coeff n = 0) → f = 0 := by
  set M := (k * Nat.card (𝒮ℒ ⧸ (Γ.subgroupOf 𝒮ℒ))).toNat / 12 + 1
  refine ⟨⌈(M : ℝ) * h⌉₊, fun f hf => ?_⟩
  have h1 := coeff_eq_zero_of_bigO one_mem_strictPeriods_SL (ModularForm.norm 𝒮ℒ f) M
    ((norm_bigO f).trans ((bigO_qParam_pow hh hΓ f _ hf).trans (qParam_pow_bigO hh (Nat.le_ceil _))))
  have h2 : ModularForm.norm 𝒮ℒ f = 0 := by
    apply ModularForm.sturm_bound_levelOne
    refine lt_of_lt_of_le ?_ (PowerSeries.nat_le_order _ _ h1)
    exact_mod_cast Nat.lt_succ_self _
  rw [ModularForm.norm_eq_zero_iff] at h2
  ext τ
  simpa using congr_fun h2 τ
end GlobalTheory.HeckeFamilyMatrices.FinDim
