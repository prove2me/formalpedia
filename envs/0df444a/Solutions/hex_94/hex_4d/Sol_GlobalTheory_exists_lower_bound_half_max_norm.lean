-- Prove2me | solution 1 for GlobalTheory.exists_lower_bound_half_max_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T11:05:01.335971+00:00
-- url     : https://prove2.me/submissions/44878cc6-e2af-4162-9bb7-f09bd87b91fb

import Mathlib
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_60.hex_ce.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_PeriodicSchwarzLemma
import Definitions.hex_76.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaximumBoundField
import Definitions.hex_1e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPosLowerBoundNearMax
import Theorems.hex_51.hex_d6.Thm_P2M_GlobalTheory_HalfMax_c_pos__76d28d486147
import Theorems.hex_f8.hex_47.Thm_GlobalTheory_HalfMax_exists_herm_eq_zero
import Theorems.hex_20.hex_30.Thm_GlobalTheory_HalfMax_exists_le_maj_of_iso
import Theorems.hex_8d.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_maj_pos
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open NumberField Complex Filter ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate Topology Real
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ)
    (X : Data E r) (la : Wt X.Ψ r) (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ P ∈ X.SS la, ∀ z ∈ X.dom,
      (∀ x ∈ X.dom, X.pnorm la P x ≤ 2 * X.pnorm la P z) → 0 < X.pnorm la P z → ε ≤ X.la1 z := by
  obtain ⟨δ, hδ, hiso⟩ := HalfMax.exists_herm_eq_zero X
  obtain ⟨ε, hε, hmax⟩ := HalfMax.exists_le_maj_of_iso X la
  have hm : 0 < min δ ε := lt_min hδ hε
  refine ⟨Real.sqrt (min δ ε), Real.sqrt_pos.2 hm, fun P hP z hz hhalf hpos => ?_⟩
  refine Real.sqrt_le_sqrt (le_csInf ?_ ?_)
  · by_contra hne
    have hbot : ∀ v ∈ X.Λ, v = 0 := fun v hv => by
      by_contra hv0
      exact hne ⟨_, v, hv, hv0, rfl⟩
    have h1 : Submodule.span E (X.Λ : Set (Fin r → E)) = ⊥ := Submodule.span_eq_bot.2 hbot
    have h2 : (1 : Fin r → E) ∈ Submodule.span E (X.Λ : Set (Fin r → E)) := by
      rw [X.Λ_span]; exact Submodule.mem_top
    rw [h1, Submodule.mem_bot] at h2
    exact one_ne_zero (congrFun h2 ⟨0, hr⟩)
  · rintro _ ⟨v, hv, hv0, rfl⟩
    have hp : ∀ τ : X.Ψ, 0 < X.maj z τ (Data.emb τ.1 v) := fun τ => by
      refine X.maj_pos hz τ fun h => hv0 ?_
      funext a
      have := congr_fun h a
      simpa [Data.emb] using this
    obtain ⟨τ, hτ⟩ : ∃ τ : X.Ψ, min δ ε ≤ X.c τ * X.maj z τ (Data.emb τ.1 v) := by
      by_contra hcon
      push Not at hcon
      have hvv := hiso z hz v hv fun τ => (hcon τ).trans_le (min_le_left _ _)
      obtain ⟨τ, hτ⟩ := hmax P hP z hz hhalf hpos v ⟨hv, hvv, hv0⟩
      exact absurd ((min_le_right δ ε).trans hτ) (not_le.2 (hcon τ))
    exact hτ.trans (Finset.single_le_sum
      (f := fun τ : X.Ψ => X.c τ * X.maj z τ (Data.emb τ.1 v))
      (fun σ _ => (mul_pos (HalfMax.c_pos' X σ) (hp σ)).le) (Finset.mem_univ τ))
end GlobalTheory
