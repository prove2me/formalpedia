-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.FarP.klaw
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:12:59.080529+00:00
-- url     : https://prove2.me/submissions/2f151e6b-519c-4619-9dca-6b6557dd9e38

import Definitions.hex_1c.hex_aa.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_CurveGR
import Definitions.hex_9c.hex_ad.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ContinuousSecondCayleyBlockMapBis
import Definitions.hex_f9.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_RowsBlocks
import Definitions.hex_b4.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_NormDetFirstBlockCompact
import Definitions.hex_bc.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_RightConn
import Definitions.hex_18.hex_b5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_CosetSumApply
import Theorems.hex_14.hex_78.Thm_PositivityTheory_Rg_Sw_AbsSt_rightConn
import Theorems.hex_c8.hex_18.Thm_PositivityTheory_Rg_Sw_HSt_FarP_cosetSum_apply
import Theorems.hex_15.hex_14.Thm_PositivityTheory_Rg_Sw_HSt_FarP_fz_mul_k
import Theorems.hex_ec.hex_b2.Thm_PositivityTheory_Rg_Sw_HSt_FarP_termSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped NNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.FarP
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.HSt
variable {m n : ℕ} {e : ℤ} {G : Type} [Group G] [TopologicalSpace G]
  {Pp Γ : Subgroup G} {ι : GR n →* G} {s₀ : ℂ} {Ht : G → ℝ≥0} {f : G → ℂ} {U : Set ℂ} {d : Polynomial ℂ}
  {Ê : ℂ → G → ℂ} {t : ℝ}
theorem solution (hS : SecFz) (h : HD m n e G Pp Γ ι s₀ Ht f U d Ê t) :
    ∀ z ∈ U, ∀ (g : G) (y k : GR n), k ∈ KR n → Ê z (g * ι (y * k)) = Ê z (g * ι y) * F0 m 0 e k := by
  intro z hz g y k hk
  have hfar : ∀ z' : ℂ, t < z'.re → Ê z' (g * ι (y * k)) = Ê z' (g * ι y) * F0 m 0 e k := by
    intro z' hz'
    rw [(h.far z' hz').2, (h.far z' hz').2, cosetSum_apply, cosetSum_apply, mul_assoc, ← tsum_mul_right]
    congr 1
    refine tsum_congr fun q => ?_
    obtain ⟨y₀, C, hC⟩ := termSplit hS h z' (((q.out : Γ) : G) * g)
    have e1 : ((q.out : Γ) : G) * (g * ι (y * k)) = ((q.out : Γ) : G) * g * ι (y * k) := by rw [mul_assoc]
    have e2 : ((q.out : Γ) : G) * (g * ι y) = ((q.out : Γ) : G) * g * ι y := by rw [mul_assoc]
    change trm Ht f s₀ z' _ = trm Ht f s₀ z' _ * _
    rw [e1, e2, hC, hC, ← mul_assoc y₀ y k, fz_mul_k hS _ _ _ hk]
    ring
  obtain ⟨σ, hσ⟩ := h.hR.1
  have hpre : IsPreconnected U := rightConn U h.hU h.hR
  have hA1 : AnalyticOnNhd ℂ (fun z => Ê z (g * ι (y * k))) U := (h.hol _).analyticOnNhd h.hU
  have hA2 : AnalyticOnNhd ℂ (fun z => Ê z (g * ι y) * F0 m 0 e k) U :=
    ((h.hol _).mul_const _).analyticOnNhd h.hU
  set z₀ : ℂ := ((max σ t + 1 : ℝ) : ℂ)
  have hz₀ : z₀ ∈ U := hσ (by simp [z₀, GlobalTheory.Cont.rightOf]; linarith [le_max_left σ t])
  have hev : (fun z => Ê z (g * ι (y * k))) =ᶠ[𝓝 z₀] fun z => Ê z (g * ι y) * F0 m 0 e k := by
    have ho : IsOpen {z : ℂ | t < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hm : z₀ ∈ {z : ℂ | t < z.re} := by simp [z₀]; linarith [le_max_right σ t]
    filter_upwards [ho.mem_nhds hm] with z hz using hfar z hz
  exact hA1.eqOn_of_preconnected_of_eventuallyEq hA2 hpre hz₀ hev hz
