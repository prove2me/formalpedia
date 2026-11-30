-- Prove2me | solution 1 for PolyaBridge.CoerciveForm.form_complete
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:31:06.146189+00:00
-- url     : https://prove2.me/submissions/55c8f134-0c03-4ca9-8b1a-07a5ce27b1c8

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_62.hex_6a.Thm_PolyaBridge_CoerciveForm_cauchySeq_of_formCauchy
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
open PolyaBridge PolyaBridge.CoerciveForm
open scoped InnerProductSpace
variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
omit [CompleteSpace H]
namespace PolyaBridge.CoerciveForm
theorem _root_.solution (J : V →L[ℝ] H) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hB : IsCoercive B) (u : ℕ → V) (f : H)
    (huf : Filter.Tendsto (fun n => J (u n)) Filter.atTop (𝓝 f))
    (hu : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      B (u m - u n) (u m - u n) < ε) :
    ∃ v : V, J v = f ∧
      Filter.Tendsto (fun n => B (u n - v) (u n - v)) Filter.atTop (𝓝 0) := by
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_formCauchy B hB u hu)
  refine ⟨v, ?_, ?_⟩
  · exact tendsto_nhds_unique (J.continuous.continuousAt.tendsto.comp hv) huf
  · have hd : Filter.Tendsto (fun n => u n - v) Filter.atTop (𝓝 (0 : V)) := by
      simpa using hv.sub
        (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => v) Filter.atTop (𝓝 v))
    have hq := B.continuous₂.continuousAt.tendsto.comp (hd.prodMk_nhds hd)
    change Filter.Tendsto (fun n => B (u n - v) (u n - v)) Filter.atTop
      (𝓝 (B (0 : V) 0)) at hq
    simpa only [map_zero, ContinuousLinearMap.zero_apply] using hq
end PolyaBridge.CoerciveForm
