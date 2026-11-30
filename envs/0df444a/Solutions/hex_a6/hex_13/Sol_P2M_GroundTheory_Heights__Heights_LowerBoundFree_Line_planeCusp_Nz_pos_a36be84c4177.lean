-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_planeCusp_Nz_pos_a36be84c4177
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:30:30.320981+00:00
-- url     : https://prove2.me/submissions/d5b94750-8bc3-4c65-aa5a-8ca7f1bcdbe5

import Mathlib
import Definitions.hex_a8.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_EqZeroOfIsIsoSub
import Definitions.hex_c8.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CuspData
import Theorems.hex_6a.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_planeLine_isIso_198fefcc3791
import Theorems.hex_8f.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_planeLine_family_931f5c881113

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
open GroundTheory.Heights₂.Heights.LowerBoundFree.Line
open GaussianInt
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.Line
theorem _root_.solution (II : IntersectionSystem)
    (hII : ∀ W : Ideal (MRing (PBlk 2)), IsArithVar W 1 → 0 ≤ II Unit (PBlk 2) W 1 ![fsLine 2]) (z : (Σ _ : Unit, Fin 2) → ℂ) : 0 < (planeCusp II hII).Nz z planeLine := by
  have key : ∀ ρ (w : Fin ρ → GaussianInt × GaussianInt), IsNzFamily planeLine ρ w →
      0 < (∏ τ : Unit, ((planeCusp II hII).gramLie z τ w).det.re) /
        ((Submodule.span GaussianInt (Set.range w)).toAddSubgroup.relIndex planeLine.toAddSubgroup : ℝ) := by
    intro ρ w ⟨h1, hmem, hli, hidx⟩
    have hidx' : (0 : ℝ) < ((Submodule.span GaussianInt (Set.range w)).toAddSubgroup.relIndex
        planeLine.toAddSubgroup : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hidx
    refine div_pos ?_ hidx'
    have hρ := family_le_one planeLine_isIso hmem hli
    interval_cases ρ
    · simp only [Finset.univ_unique, Finset.prod_singleton, Matrix.det_unique]
      simp only [CuspData.gramLie, planeCusp, Matrix.of_apply]
      have hw0 : planeLie (w default) ≠ 0 :=
        fun h => hli.ne_zero default (eq_zero_of_planeLie planeLine_isIso (hmem default) h)
      show 0 < (∑ _c : Fin 1, starRingEnd ℂ (planeLie (w default)) * planeLie (w default)).re
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, ← Complex.normSq_eq_conj_mul_self,
        Complex.ofReal_re]
      exact Complex.normSq_pos.2 hw0
  unfold CuspData.Nz
  rw [dif_pos planeLine_family]
  exact key _ _ planeLine_family.choose_spec.choose_spec
end GroundTheory.Heights₂.Heights.LowerBoundFree.Line
