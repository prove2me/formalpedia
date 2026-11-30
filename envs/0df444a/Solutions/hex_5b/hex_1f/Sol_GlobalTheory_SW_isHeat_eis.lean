-- Prove2me | solution 1 for GlobalTheory.SW.isHeat_eis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:55:03.316048+00:00
-- url     : https://prove2.me/submissions/977cc962-dbbf-46a1-a8a0-31566595c516

import Mathlib
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_6c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SchwartzBruhatInnerProductSelfNonnegBoundsStatement
import Definitions.hex_1b.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PosSemidefSubMulConjTranspose
import Definitions.hex_53.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianThetaEisensteinConvergeBoundedStatement
import Definitions.hex_2d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_EisAutomorphyLinear
import Definitions.hex_3e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DerivDerivConstMulCexpBilinearAtZero
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_0f.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustStatementPfA
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_EisensteinSeriesOfSchwartzIsHolomorphic
import Theorems.hex_e5.hex_8c.Thm_GlobalTheory_SW_EisHeat_eventually_posDef
import Theorems.hex_3b.hex_45.Thm_GlobalTheory_SW_EisHeat_isOpen_dom
import Theorems.hex_f7.hex_81.Thm_GlobalTheory_SW_EisHeat_isHeat_tsum
import Theorems.hex_98.hex_ac.Thm_GlobalTheory_SW_EisHeat_isHeat_const_mul
import Theorems.hex_36.hex_f3.Thm_GlobalTheory_SW_EisHeat_hFac_inv_bound
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_94.hex_a7.Thm_GlobalTheory_SW_Base_I_mem_Hn
import Theorems.hex_d8.hex_2c.Thm_GlobalTheory_SW_EisTrans_exists_mem_HnGe
import Theorems.hex_35.hex_3e.Thm_GlobalTheory_SW_EisTrans_hFac_inv_bound
import Theorems.hex_9e.hex_d3.Thm_GlobalTheory_SW_Model_I_mem_Hn
import Theorems.hex_a0.hex_0e.Thm_GlobalTheory_SW_isHeat_hFac_inv
import Theorems.hex_c8.hex_0f.Thm_GlobalTheory_SW_rowEmb_apply
import Theorems.hex_c2.hex_07.Thm_GlobalTheory_T_hermitianTheta_eisenstein_converge_bounded
import Theorems.hex_97.hex_21.Thm_GlobalTheory_T_schwartzBruhatInnerProduct_self_nonneg_bounds
import Theorems.hex_d9.hex_0d.Thm_GlobalTheory_spanCovol_bot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SW.rowEmb_apply
attribute [local simp] GlobalTheory.spanCovol_bot



set_option autoImplicit false
open Matrix Complex NumberField GlobalTheory.SW Filter Topology
open ReciprocityTheory.ChartRestriction.G.FD (cc herm)
open scoped ComplexConjugate ComplexOrder Real
open GlobalTheory.SW.EisHeat
namespace GlobalTheory.SW
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (Ψ : Finset (E →+* ℂ)), IsType Ψ → ∀ (n N : ℕ), Even n → 4 * N < n → ∀ φ : Matrix (Fin n) (Fin N) E → ℂ, IsSB φ → IsHeat Ψ (eis Ψ φ) := by
  rintro E _ _ _ Ψ hΨ n N hn hN φ ⟨R, hR, hφ⟩
  refine isHeat_tsum Ψ (D := fun U : Lag E N => eisTerm Ψ U.2.choose φ)
    (fun U => isHeat_const_mul Ψ (isHeat_hFac_inv E Ψ n N _ U.2.choose_spec.1) _) fun p hp => ?_
  obtain ⟨B, hB⟩ := (GlobalTheory.T.schwartzBruhatInnerProduct_self_nonneg_bounds E _ _ R φ hR hφ).2.2.2.2.1
  obtain ⟨δ₀, hδ₀, hI⟩ := EisTrans.exists_mem_HnGe Ψ (Base.I_mem_Hn (N := N) Ψ)
  obtain ⟨C, hC⟩ := GlobalTheory.T.hermitianTheta_eisenstein_converge_bounded E Ψ hΨ n N hn hN R δ₀ hR hδ₀
  have hs := (hC φ hφ B hB _ hI).1
  obtain ⟨δ, hδ, hp'⟩ := EisTrans.exists_mem_HnGe Ψ hp
  have h1 := eventually_posDef Ψ (δ / 2) (p := p) fun τ => by
    have h : (((δ / 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosDef :=
      PosDef.one.smul (by exact_mod_cast half_pos hδ)
    convert PosDef.posSemidef_add (hp' τ) h using 1
    rw [sub_add, ← sub_smul]
    congr 2
    push_cast
    ring
  obtain ⟨K, hK⟩ := hFac_inv_bound Ψ n N (half_pos hδ) (‖p‖ + 1)
  have h2 : ∀ᶠ q : CF Ψ N N × CF Ψ n N × CF Ψ n N in 𝓝 p, ‖q‖ < ‖p‖ + 1 :=
    continuous_norm.continuousAt.eventually_lt_const (lt_add_one _)
  refine ⟨_, (h1.and h2).and ((isOpen_dom Ψ).mem_nhds hp), _, hs.mul_left K, fun U q hq => ?_⟩
  obtain ⟨⟨q1, q2⟩, q3⟩ := hq
  have e : ∀ {m : ℕ} (x : CF Ψ m N), ‖x‖ ≤ ‖q‖ → ∀ τ a b, ‖x τ a b‖ ≤ ‖p‖ + 1 :=
    fun x hx τ a b => (norm_le_pi_norm _ b).trans <| (norm_le_pi_norm _ a).trans <|
      (norm_le_pi_norm x τ).trans <| hx.trans q2.le
  simp only [eisTerm]
  rw [norm_mul, norm_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hK _ U.2.choose_spec.1 _ q3 (fun τ => (q1 τ).posSemidef) _ _
    (e _ (norm_fst_le q)) (e _ ((norm_fst_le q.2).trans (norm_snd_le q)))
    (e _ ((norm_snd_le q.2).trans (norm_snd_le q)))) (norm_nonneg _)
end GlobalTheory.SW
