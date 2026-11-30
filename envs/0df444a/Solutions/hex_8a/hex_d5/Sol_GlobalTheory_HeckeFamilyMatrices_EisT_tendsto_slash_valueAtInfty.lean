-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.EisT.tendsto_slash_valueAtInfty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:14:19.91231+00:00
-- url     : https://prove2.me/submissions/cf33661e-90a4-4830-a3f8-25c3769e4e65

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_f0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorsOnHalfPlaneFunctionsAgreeExplicit
import Definitions.hex_56.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTOperatorExplicitModularFormStatement
import Definitions.hex_25.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoSlashValueAtInfty
import Theorems.hex_bf.hex_ef.Thm_GlobalTheory_HeckeFamilyMatrices_EisT_lev_finiteIndex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane Filter Topology
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.EisT
open Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped Pointwise
namespace GlobalTheory.HeckeFamilyMatrices.EisT
theorem _root_.solution (N l : ℕ) (k : ℤ) (hN : 0 < N) (hl : 0 < l) (f : ModularForm (Lev N l) k)
    (γ : SL(2, ℤ)) :
    Tendsto (⇑f ∣[k] γ) atImInfty (𝓝 (valueAtInfty (⇑f ∣[k] γ))) := by
  haveI : NeZero N := ⟨hN.ne'⟩
  haveI : NeZero l := ⟨hl.ne'⟩
  haveI := lev_finiteIndex N l
  have : ((ConjAct.toConjAct (γ : GL (Fin 2) ℝ)⁻¹) • (Lev N l : Subgroup (GL (Fin 2) ℝ))).IsArithmetic := by
    simpa [(show Rat.castHom ℝ = algebraMap ℚ ℝ by rfl), map_inv, map_mapGL]
      using! Subgroup.IsArithmetic.conj (Lev N l : Subgroup (GL (Fin 2) ℝ)) (mapGL ℚ γ)⁻¹
  obtain ⟨c, hc, hO⟩ := ModularFormClass.exp_decay_sub_atImInfty' (ModularForm.translate f (γ : GL (Fin 2) ℝ))
  have him : Tendsto (fun τ : ℍ => τ.im) atImInfty atTop := tendsto_comap
  have h0 : Tendsto (fun τ : ℍ => Real.exp (-c * τ.im)) atImInfty (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (him.const_mul_atTop_of_neg (by linarith))
  have := hO.trans_tendsto h0
  simp only [ModularForm.coe_translate] at this
  have h2 := this.add_const (valueAtInfty (⇑f ∣[k] (γ : GL (Fin 2) ℝ)))
  simpa [ModularForm.SL_slash] using h2
end GlobalTheory.HeckeFamilyMatrices.EisT
