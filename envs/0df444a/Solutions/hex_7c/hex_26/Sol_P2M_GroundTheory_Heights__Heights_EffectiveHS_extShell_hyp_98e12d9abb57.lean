-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_extShell_hyp_98e12d9abb57
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:40:43.748247+00:00
-- url     : https://prove2.me/submissions/10016e8c-294a-4786-92e3-5d29f5ac61ff

import Mathlib
import Definitions.hex_96.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_InhabitantsExt
import Definitions.hex_c1.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtTwist
import Definitions.hex_be.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtShell
import Definitions.hex_48.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtCutoff
import Definitions.hex_45.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtBergman
import Definitions.hex_dc.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_InhabitantsExtDelta
import Theorems.hex_0c.hex_91.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_exSJac_adc158195b77
import Theorems.hex_3b.hex_55.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_extDelta_hyp_49dfdcff161c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open ExtInhabitants
namespace GroundTheory.Heights₂.Heights.EffectiveHS
theorem _root_.solution : IsOpen (univ : Set exEmb.U) ∧ exZ.S ⊆ univ ∧
    (∀ k, ContinuousOn (exOne k ∘ (exEmb.A.chart k).symm)
      ((exEmb.A.chart k).target ∩ (exEmb.A.chart k).symm ⁻¹' univ)) ∧
    (∀ k l, ∀ x ∈ (exEmb.A.chart k).source ∩ (exEmb.A.chart l).source ∩ univ,
      exOne k x = jac exEmb.A k l x * exEmb.L₂.g k l x * exEmb.L.g k l x ^ (1 + 2) * exOne l x) ∧
    (∀ x ∈ exZ.S, exOne (chartIdx exEmb.A x) x =
      (fun _ => (1 : ℂ)) x * sJac exEmb.A exZ.s (chartIdx exEmb.A x) x) ∧ exZ.S.Nonempty := by
  refine ⟨isOpen_univ, subset_univ _, fun k => continuousOn_const, fun k l x _ => ?_,
    fun x _ => ?_, ?_⟩
  · simp [exOne, jac_flat, trivLB]
  · change (1 : ℂ) = 1 * sJac (flatAtlas 1) (fun i => lin exE (exC i)) _ x
    rw [exSJac, one_mul]
  · obtain ⟨X, Z, -, -, h⟩ := extDelta_hyp
    exact ⟨0, by
      change (0 : Fin 1 → ℂ) ∈ zeroSet (flatAtlas 1) (fun i => lin exE (exC i))
      rw [exZero]; rfl⟩
end GroundTheory.Heights₂.Heights.EffectiveHS
