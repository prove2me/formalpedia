-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.S7.cap_psM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:04:05.857919+00:00
-- url     : https://prove2.me/submissions/df81a636-4831-4f15-bfdd-2c9a6ac934d5

import Definitions.hex_4b.hex_5a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiCapelliStatement
import Definitions.hex_67.hex_30.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_CapPhi
import Definitions.hex_b0.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ProdOfFnSmul
import Definitions.hex_d6.hex_8c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_CasPsA
import Definitions.hex_f9.hex_46.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_GelfandPsB
import Definitions.hex_f5.hex_9f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ChainHSlice
import Theorems.hex_44.hex_86.Thm_ReciprocityTheory_ChartRestriction_DS_S7_CapPs_qdet_chain
import Theorems.hex_8b.hex_0b.Thm_ReciprocityTheory_ChartRestriction_DS_S7_CapPs_sm_chainH
import Theorems.hex_99.hex_cc.Thm_ReciprocityTheory_ChartRestriction_DS_S7_CapPs_chainH_slice
import Theorems.hex_9e.hex_04.Thm_ReciprocityTheory_ChartRestriction_DS_S7_CapPs_chain_Fint
import Theorems.hex_92.hex_bf.Thm_ReciprocityTheory_ChartRestriction_DS_S7_CapPs_cap_conj_phi
import Theorems.hex_38.hex_e7.Thm_ReciprocityTheory_ChartRestriction_DS_S7_GPs_emb_mem
import Theorems.hex_6f.hex_eb.Thm_ReciprocityTheory_ChartRestriction_DS_S7_GPs_hasFDerivAt_Fint
import Theorems.hex_db.hex_b8.Thm_ReciprocityTheory_ChartRestriction_DS_S7_GPs_int_int
import Theorems.hex_b8.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_S7_GPs_psM_eq
import Theorems.hex_6c.hex_68.Thm_ReciprocityTheory_ChartRestriction_DS_S7_GPs_smooth_g0_on_Wset
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_DS_S7_Ps1_isOpen_Uset
import Theorems.hex_37.hex_32.Thm_ReciprocityTheory_ChartRestriction_DS_S7_Ps1_posSet_subset_Uset
import Theorems.hex_8d.hex_27.Thm_ReciprocityTheory_ChartRestriction_DS_S7_Ps1_toMK_inv_eq
import Theorems.hex_46.hex_b6.Thm_ReciprocityTheory_ChartRestriction_DS_S7_compactSpace_KG


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ComplexOrder ContDiff ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {ε : Fin n → Bool} {Λ : Fin n → ℝ}
open CapPs
namespace ReciprocityTheory.ChartRestriction.DS.S7
theorem _root_.solution (T : KType ε Λ) (μ : Fin n → ℤ) (lam : Fin n → ℝ) (hμ : IsMu lam μ) :
    ∃ U : Set (Matrix (Fin n) (Fin n) ℂ), IsOpen U ∧ posSet n ⊆ U ∧ DifferentiableOn ℂ (psM T μ) U ∧
      ∀ (Y : ℂ), ∀ z ∈ U,
        Formalism.QuantumDeterminants.qdetOp negL (Y + ((n : ℂ) - 1) / 2) (psM T μ) z =
          Formalism.QuantumDeterminants.capP (fun s => (lam s : ℂ)) Y • psM T μ z := by
  have := compactSpace_KG ε
  have hK : ∀ k : KG ε, toMK k⁻¹ * toMK k = 1 ∧ toMK k * toMK k⁻¹ = 1 := fun k => by
    rw [Ps1.toMK_inv_eq, ← Matrix.star_eq_conjTranspose]
    exact ⟨Unitary.star_mul_self_of_mem k.2.1, Unitary.mul_star_self_of_mem k.2.1⟩
  refine ⟨Ps1.Uset ε, Ps1.isOpen_Uset, Ps1.posSet_subset_Uset, fun z hz => ?_, fun Y z hz => ?_⟩
  · exact (GPs.hasFDerivAt_Fint T (GPs.smooth_g0_on_Wset μ) hz).differentiableAt.differentiableWithinAt
  set u : ℂ := Y + ((n : ℂ) - 1) / 2 with hu
  set C : ℂ := Formalism.QuantumDeterminants.capP (fun s => (lam s : ℂ)) Y with hC
  have hint : ∀ k : KG ε, ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) •
      chainH (sσ u σ) (GPs.g0 μ) (GPs.emb z k) = C * GPs.g0 μ (GPs.emb z k) := by
    intro k
    rw [Finset.sum_congr rfl fun σ _ => by rw [chainH_slice _ (GPs.smooth_g0_on_Wset μ) _ (GPs.emb_mem hz k)], ← qdet_chain]
    exact cap_conj_phi μ lam hμ Y (toMK k⁻¹) (toMK k) (hK k).1 (hK k).2 (GPs.emb_mem hz k)
  have hI : ∀ σ : Equiv.Perm (Fin n),
      Integrable (fun k => chainH (sσ u σ) (GPs.g0 μ) (GPs.emb z k) • GPs.Pk T k) (muK ε) :=
    fun σ => GPs.int_int T (sm_chainH _ (GPs.smooth_g0_on_Wset μ)) hz
  rw [GPs.psM_eq, qdet_chain, Finset.sum_congr rfl fun σ _ => by rw [chain_Fint T _ (GPs.smooth_g0_on_Wset μ) z hz]]
  calc ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) • GPs.Fint T (chainH (sσ u σ) (GPs.g0 μ)) z
      = GPs.cK T • ∫ k, ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) •
          (chainH (sσ u σ) (GPs.g0 μ) (GPs.emb z k) • GPs.Pk T k) ∂(muK ε) := by
        have e := integral_finsetSum (μ := muK ε) Finset.univ
          (fun σ _ => (hI σ).smul (((Equiv.Perm.sign σ : ℤ) : ℂ)))
        simp only [Pi.smul_apply] at e
        rw [e, Finset.smul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [integral_smul, GPs.Fint, smul_comm]
    _ = GPs.cK T • ∫ k, C • (GPs.g0 μ (GPs.emb z k) • GPs.Pk T k) ∂(muK ε) := by
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
        simp only [← smul_assoc, ← Finset.sum_smul]
        rw [hint k, smul_eq_mul]
    _ = C • GPs.Fint T (GPs.g0 μ) z := by
        rw [integral_smul, GPs.Fint, smul_comm]
end ReciprocityTheory.ChartRestriction.DS.S7
