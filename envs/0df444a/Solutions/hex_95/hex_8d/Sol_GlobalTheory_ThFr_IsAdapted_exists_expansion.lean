-- Prove2me | solution 1 for GlobalTheory.ThFr.IsAdapted.exists_expansion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:55:11.078492+00:00
-- url     : https://prove2.me/submissions/8d293316-9624-4e53-b0ba-86855d3f5848

import Mathlib
import Definitions.hex_a6.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowCoefficientBounds
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MatRmulUnipMulHeadProj
import Definitions.hex_b7.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsSymplecticCoordinatesAdapted
import Definitions.hex_d3.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsHarmonicAndMemMinorSpan
import Theorems.hex_dc.hex_c8.Thm_GlobalTheory_ThFr_flow_rmul
import Theorems.hex_52.hex_9f.Thm_GlobalTheory_ThFr_summable_norm_flowCoeff
import Theorems.hex_b1.hex_4a.Thm_GlobalTheory_ThFr_IsAdapted_hasSum_flowCoeff
import Theorems.hex_0a.hex_fb.Thm_GlobalTheory_ThFr_IsAdapted_flowCoeff_eq_zero
import Theorems.hex_f5.hex_38.Thm_GlobalTheory_ThFr_IsAdapted_exists_unip
import Theorems.hex_e7.hex_4e.Thm_GlobalTheory_PerMove_rmul_mem_GG
import Theorems.hex_3d.hex_a0.Thm_GlobalTheory_ThFr_per_rmul_unip
import Theorems.hex_25.hex_8a.Thm_GlobalTheory_ThFr_thFr_congr
import Theorems.hex_6b.hex_92.Thm_GlobalTheory_ThFr_unip_mem_Bor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex
open scoped ComplexConjugate
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (thetaChar omegaStd)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.ThFr
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {g : ℕ}
variable {q0 : ℕ} (hr : X.p0 + q0 = r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ)
  (idx : Fin g ≃ X.Ψ × Fin r)
variable {X bas} (hs : IsSympl X bas)
include hs
variable {ξ : Fin r → E} {S : Finset (Fin g)} (hA : IsAdapted X bas ξ S)
include hA
namespace GlobalTheory.ThFr
namespace IsAdapted
theorem _root_.solution (hξ : X.IsIso ξ) (n : ℕ) (a b : Fin n → Fin g → ℝ)
    {c : X.Ψ → Fin q0 → ℕ} {c' : X.Ψ → Fin X.p0 → ℕ} {P : Harm.Poly ℂ X.Ψ q0 X.p0 (Fin n)}
    (hH : Harm.IsHarmonic P) (hP : P ∈ GaussGauge.minorSpan (Fin n) c c')
    (hc : ∃ τ, (∃ i : Fin q0, i.val + 1 = q0 ∧ 1 ≤ c τ i) ∨
      ∃ i : Fin X.p0, i.val + 1 = X.p0 ∧ 1 ≤ c' τ i) {x : Frame X.Ψ r} (hx : x ∈ X.dom) :
    ∃ A : (Fin n → Fin g → ℤ) → ℂ, (Summable fun m => ‖A m‖) ∧
      (∀ s : X.Ψ → ℂ, X.flow ξ s x ∈ X.dom →
        HasSum (fun m : Fin n → Fin g → ℤ => A m * cexp (4 * Real.pi * I * ∑ τ,
          (((∑ k, cuspNu X bas ξ fun i => (m k i : ℝ) + a k i) τ : ℝ) : ℂ) * s τ))
          (thFr X hr bas idx n a b P (X.flow ξ s x))) ∧
      ∀ m : Fin n → Fin g → ℤ, (∑ k, cuspNu X bas ξ fun i => (m k i : ℝ) + a k i) = 0 → A m = 0 := by
  obtain ⟨K, hK⟩ := hA.exists_unip idx hs hξ hx
  obtain ⟨τ, hc⟩ := hc
  have hy := PerMove.rmul_mem_GG hx (unip_mem_Bor X K)
  refine ⟨_, summable_norm_flowCoeff hr idx hs n a b P hy, fun s hxs => ?_,
    fun m hm => hA.flowCoeff_eq_zero hr idx hs hξ n a b hP hc hy hK (congrFun hm τ)⟩
  rw [← thFr_congr bas idx (per_rmul_unip X _ K), ← flow_rmul]
  exact hA.hasSum_flowCoeff hr idx hs hξ n a b hH hy
    (flow_rmul X ξ s x _ ▸ PerMove.rmul_mem_GG hxs (unip_mem_Bor X K))
end IsAdapted
end GlobalTheory.ThFr
