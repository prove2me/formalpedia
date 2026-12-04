-- Prove2me | solution 1 for GlobalTheory.DiscreteSum.EnoughCompact.exists_irred_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:10:33.108869+00:00
-- url     : https://prove2.me/submissions/0e75c695-8caa-42d3-ae1c-85773e5d41e9

import Mathlib
import Definitions.hex_4a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_InnerEqZeroOfNotUEquiv
import Definitions.hex_31.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsCompactOperatorOfIsHilbertSchmidt
import Theorems.hex_9e.hex_8b.Thm_GlobalTheory_DiscreteSum_EnoughCompact_exists_finiteDimensional
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_2a.hex_39.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_completeSpace
import Theorems.hex_84.hex_9d.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_orthogonal
import Theorems.hex_53.hex_38.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_starProjection_apply
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AutMult Filter ContinuousLinearMap Module.End
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.DiscreteSum
variable {G K H : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ρ : G →* (K →L[ℂ] K)} {π : G →* (H →L[ℂ] H)} {W : Submodule ℂ K}
namespace GlobalTheory.DiscreteSum
namespace EnoughCompact
theorem _root_.solution (hρ : IsUnitaryRep ρ) (h : EnoughCompact ρ) (hW : IsSubrep ρ W) (h0 : W ≠ ⊥) :
    ∃ X ≤ W, IsIrredSubrep ρ X := by
  obtain ⟨E, hE, hS, hWE⟩ := h.exists_finiteDimensional hρ hW h0
  obtain ⟨U, ⟨hU, hUW, hUE⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun U => IsSubrep ρ U ∧ U ≤ W ∧ U ⊓ E ≠ ⊥) (fun U => Module.finrank ℂ ↥(U ⊓ E)) ⟨W, hW, le_rfl, hWE⟩
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUE
  let X := sInf {Y | IsSubrep ρ Y ∧ x ∈ Y}
  have hX : IsSubrep ρ X := ⟨by
    rw [Submodule.coe_sInf]
    exact isClosed_biInter fun Y hY => hY.1.1,
    fun g v hv => Submodule.mem_sInf.2 fun Y hY => hY.1.2 g v (Submodule.mem_sInf.1 hv Y hY)⟩
  have hxX : x ∈ X := Submodule.mem_sInf.2 fun Y hY => hY.2
  have hXU : X ≤ U := sInf_le ⟨hU, hx.1⟩
  refine ⟨X, hXU.trans hUW, hX, (Submodule.ne_bot_iff _).2 ⟨x, hxX, hx0⟩, fun Y hYX hY => ?_⟩
  have := hY.completeSpace
  by_cases hy : Y.starProjection x = 0
  · have : X ≤ Yᗮ := sInf_le ⟨hY.orthogonal hρ, (Submodule.starProjection_apply_eq_zero_iff _).1 hy⟩
    exact .inl (le_bot_iff.1 ((le_inf le_rfl (hYX.trans this)).trans (Submodule.inf_orthogonal_eq_bot _).le))
  · have h1 : Y ⊓ E ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨_, ⟨Y.starProjection_apply_mem x,
      hS _ (mem_homIn_top.2 (hY.starProjection_apply hρ)) x hx.2⟩, hy⟩
    have h2 : Y ⊓ E ≤ U ⊓ E := inf_le_inf_right _ (hYX.trans hXU)
    have : FiniteDimensional ℂ ↥(U ⊓ E) := Submodule.finiteDimensional_of_le inf_le_right
    have h3 := Submodule.eq_of_le_of_finrank_le h2
      (hmin ⟨hY, hYX.trans (hXU.trans hUW), h1⟩ (Submodule.finrank_mono h2))
    exact .inr (le_antisymm hYX (sInf_le ⟨hY, (h3 ▸ hx : x ∈ Y ⊓ E).1⟩))
end EnoughCompact
end GlobalTheory.DiscreteSum
