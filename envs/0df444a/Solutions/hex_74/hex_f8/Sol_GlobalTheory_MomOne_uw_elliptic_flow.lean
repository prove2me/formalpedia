-- Prove2me | solution 1 for GlobalTheory.MomOne.uw_elliptic_flow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T19:56:43.798289+00:00
-- url     : https://prove2.me/submissions/f63b6edd-4a29-4dda-b05a-9d0339c5e1ec

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_76.hex_25.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_WeierstrassPAddOfNeOfDerivNeZero
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Theorems.hex_bc.hex_a9.Thm_GlobalTheory_MomOne_UW_analyticAt_x_of_not_mem_lattice
import Theorems.hex_e4.hex_87.Thm_GlobalTheory_MomOne_UW_analyticAt_y
import Theorems.hex_2d.hex_01.Thm_GlobalTheory_MomOne_UW_meromorphic_x
import Theorems.hex_1c.hex_e2.Thm_GlobalTheory_MomOne_UW_meromorphic_y
import Theorems.hex_a8.hex_4b.Thm_GlobalTheory_MomOne_UW_x_add
import Theorems.hex_3a.hex_67.Thm_GlobalTheory_MomOne_UW_y_add
import Theorems.hex_e7.hex_df.Thm_GlobalTheory_MomOne_UW_ell_u
import Theorems.hex_e0.hex_db.Thm_GlobalTheory_MomOne_UW_ell_w
import Theorems.hex_22.hex_44.Thm_GlobalTheory_MomOne_UW_analyticAt_uw
import Theorems.hex_ed.hex_e7.Thm_GlobalTheory_MomOne_UW_flow_off
import Theorems.hex_07.hex_95.Thm_GlobalTheory_MomOne_UW_norm_x_lt
import Theorems.hex_0b.hex_2e.Thm_GlobalTheory_eventually_ne_notMem_periodLattice
import Theorems.hex_f5.hex_a8.Thm_GlobalTheory_eventually_notMem_periodLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open PowerSeries GlobalTheory.MomOne Filter PeriodPair
open scoped ComplexConjugate BigOperators Topology
namespace GlobalTheory.MomOne.UW
variable {q : ℕ} [Fact q.Prime] (M : Mdl q)
private lemma exists_analytic_u_w_factor_near_lattice (h : M.Ok) {l : ℂ} (hl : l ∈ M.L.lattice) :
    ∃ f g : ℂ → ℂ, AnalyticAt ℂ f l ∧ AnalyticAt ℂ g l ∧ f l = M.c ∧ g l = 0 ∧
      ∀ᶠ z in 𝓝 l, M.u z = (z - l) * f z ∧ M.w z = (z - l) * g z ∧
        (z ≠ l → z ∉ M.L.lattice ∧ M.y z ≠ 0) := by
  have hc : M.c ≠ 0 := h.1
  obtain ⟨Xt, hXdef⟩ : ∃ Xt : ℂ → ℂ, Xt = fun z => ((z - l) ^ 2 * (℘[M.L - l] z - 1 / l ^ 2) + 1) / M.c ^ 2 -
      M.ι.symm (M.W.b₂ / 12) * (z - l) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Yt, hYdef⟩ : ∃ Yt : ℂ → ℂ, Yt = fun z => (((z - l) ^ 3 * ℘'[M.L - l] z - 2) / M.c ^ 3 -
      M.ι.symm M.W.a₁ * (z - l) * Xt z - M.ι.symm M.W.a₃ * (z - l) ^ 3) / 2 := ⟨_, rfl⟩
  have hP0 := M.L.analyticAt_weierstrassPExcept l
  have hD0 := M.L.analyticAt_derivWeierstrassPExcept l
  have hXt : AnalyticAt ℂ Xt l := by
    rw [hXdef]
    fun_prop
  have hYt : AnalyticAt ℂ Yt l := by
    rw [hYdef]
    fun_prop
  have hXl : Xt l = 1 / M.c ^ 2 := by
    rw [hXdef]
    beta_reduce
    ring
  have hYl : Yt l = -1 / M.c ^ 3 := by
    rw [hYdef]
    beta_reduce
    ring
  have hYne : Yt l ≠ 0 := by
    rw [hYl]
    exact div_ne_zero (by norm_num) (pow_ne_zero 3 hc)
  have hf : AnalyticAt ℂ (fun z => -Xt z / Yt z) l := hXt.neg.div hYt hYne
  have hg : AnalyticAt ℂ (fun z => -(z - l) ^ 2 / Yt z) l := by
    have hs : AnalyticAt ℂ (fun z => -(z - l) ^ 2) l := by fun_prop
    exact hs.div hYt hYne
  have hfl : -Xt l / Yt l = M.c := by
    rw [hXl, hYl]
    field_simp
  have hev1 : ∀ᶠ z in 𝓝 l, Yt z ≠ 0 := hYt.continuousAt.eventually_ne hYne
  have hev2 : ∀ᶠ z in 𝓝 l, z ≠ l → z ∉ M.L.lattice :=
    eventually_nhdsWithin_iff.mp (GlobalTheory.eventually_ne_notMem_periodLattice M.L l)
  refine ⟨fun z => -Xt z / Yt z, fun z => -(z - l) ^ 2 / Yt z, hf, hg, hfl, by simp, ?_⟩
  filter_upwards [hev1, hev2] with z hz1 hz2
  by_cases hzl : z = l
  · rw [hzl]
    exact ⟨by simp [Mdl.u, hl], by simp [Mdl.w, hl], fun h' => absurd rfl h'⟩
  have hzL := hz2 hzl
  have hs : z - l ≠ 0 := sub_ne_zero.mpr hzl
  have hP : ℘[M.L] z = ℘[M.L - l] z - 1 / l ^ 2 + 1 / (z - l) ^ 2 := by
    have e := M.L.weierstrassPExcept_def ⟨l, hl⟩ z
    linear_combination -e
  have hD : ℘'[M.L] z = ℘'[M.L - l] z - 2 / (z - l) ^ 3 := by
    have e := M.L.derivWeierstrassPExcept_def ⟨l, hl⟩ z
    linear_combination -e
  have hx : (z - l) ^ 2 * M.x z = Xt z := by
    rw [hXdef]
    simp only [Mdl.x, hP]
    field_simp
  have hy : (z - l) ^ 3 * M.y z = Yt z := by
    rw [hYdef]
    simp only [Mdl.y, hD]
    rw [← hx]
    field_simp
  have hy0 : M.y z ≠ 0 := by
    intro h0
    apply hz1
    rw [← hy, h0, mul_zero]
  refine ⟨?_, ?_, fun _ => ⟨hzL, hy0⟩⟩
  · simp only [Mdl.u, if_neg hzL]
    rw [← hx, ← hy]
    field_simp
  · simp only [Mdl.w, if_neg hzL]
    rw [← hy]
    field_simp
end GlobalTheory.MomOne.UW
namespace GlobalTheory.MomOne
open UW
end GlobalTheory.MomOne
end

set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne Filter PeriodPair
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne
open UW
namespace GlobalTheory.MomOne
theorem _root_.solution : ∀ (q : ℕ) [Fact q.Prime] (M : Mdl q), M.Ok → Ell M.L M.u ∧ Ell M.L M.w ∧ Ell M.L M.x ∧ Ell M.L M.y ∧ M.u 0 = 0 ∧ M.w 0 = 0 ∧ deriv M.u 0 = M.c ∧ (∀ z, z ∉ M.L.lattice → AnalyticAt ℂ M.x z ∧ AnalyticAt ℂ M.y z) ∧ ∀ z₀, M.Small z₀ → AnalyticAt ℂ M.u z₀ ∧ AnalyticAt ℂ M.w z₀ ∧ ‖M.ι (M.u z₀)‖ < 1 ∧ ‖M.ι (M.w z₀)‖ < 1 ∧ (∀ᶠ z in 𝓝[≠] z₀, z ∉ M.L.lattice ∧ M.y z ≠ 0 ∧ M.x z * M.w z = M.u z ∧ M.y z * M.w z = -1) ∧ ∀ᶠ z in 𝓝 z₀, (let a₁ := M.ι.symm M.W.a₁; let a₂ := M.ι.symm M.W.a₂; let a₃ := M.ι.symm M.W.a₃; let a₄ := M.ι.symm M.W.a₄; let a₆ := M.ι.symm M.W.a₆; let u := M.u z; let w := M.w z; w = u ^ 3 + a₁ * u * w + a₂ * u ^ 2 * w + a₃ * w ^ 2 + a₄ * u * w ^ 2 + a₆ * w ^ 3 ∧ deriv M.u z = M.c * (1 - a₁ * u - a₂ * u ^ 2 - 2 * a₃ * w - 2 * a₄ * u * w - 3 * a₆ * w ^ 2) ∧ deriv M.w z = M.c * (3 * u ^ 2 + a₁ * w + 2 * a₂ * u * w + a₄ * w ^ 2)) := by
  intro q _ M h
  have h0 : (0 : ℂ) ∈ M.L.lattice := zero_mem _
  have hlat : ∀ l ∈ M.L.lattice, AnalyticAt ℂ M.u l ∧ AnalyticAt ℂ M.w l ∧ deriv M.u l = M.c ∧
      deriv M.w l = 0 ∧ ∀ᶠ z in 𝓝 l, z ≠ l → z ∉ M.L.lattice ∧ M.y z ≠ 0 := by
    intro l hl
    obtain ⟨f, g, hf, hg, hfl, hgl, hev⟩ := UW.exists_analytic_u_w_factor_near_lattice M h hl
    have hu : M.u =ᶠ[𝓝 l] fun z => (z - l) * f z := hev.mono fun z hz => hz.1
    have hw : M.w =ᶠ[𝓝 l] fun z => (z - l) * g z := hev.mono fun z hz => hz.2.1
    have hdu : HasDerivAt (fun z => (z - l) * f z) (1 * f l + (l - l) * deriv f l) l :=
      ((hasDerivAt_id' l).sub_const l).mul hf.differentiableAt.hasDerivAt
    have hdw : HasDerivAt (fun z => (z - l) * g z) (1 * g l + (l - l) * deriv g l) l :=
      ((hasDerivAt_id' l).sub_const l).mul hg.differentiableAt.hasDerivAt
    have hfa : AnalyticAt ℂ (fun z => (z - l) * f z) l := by fun_prop
    have hga : AnalyticAt ℂ (fun z => (z - l) * g z) l := by fun_prop
    refine ⟨hfa.congr hu.symm, hga.congr hw.symm, ?_, ?_, hev.mono fun z hz => hz.2.2⟩
    · rw [hu.deriv_eq, hdu.deriv]
      simp [hfl]
    · rw [hw.deriv_eq, hdw.deriv]
      simp [hgl]
  refine ⟨UW.ell_u M, UW.ell_w M, ⟨UW.meromorphic_x M, fun l hl z => UW.x_add M hl z⟩,
    ⟨UW.meromorphic_y M, fun l hl z => UW.y_add M hl z⟩, by simp [Mdl.u, h0], by simp [Mdl.w, h0],
    (hlat 0 h0).2.2.1, fun z hz => ⟨UW.analyticAt_x_of_not_mem_lattice M hz, UW.analyticAt_y M hz⟩, ?_⟩
  intro z₀ hs
  by_cases hl : z₀ ∈ M.L.lattice
  · obtain ⟨hua, hwa, hdu, hdw, hev⟩ := hlat z₀ hl
    have hu0 : M.u z₀ = 0 := by simp [Mdl.u, hl]
    have hw0 : M.w z₀ = 0 := by simp [Mdl.w, hl]
    refine ⟨hua, hwa, by simp [hu0], by simp [hw0], ?_, ?_⟩
    · rw [eventually_nhdsWithin_iff]
      filter_upwards [hev] with z hz hne
      obtain ⟨hzL, hy⟩ := hz hne
      have hu : M.u z = -M.x z / M.y z := by simp [Mdl.u, hzL]
      have hw : M.w z = -1 / M.y z := by simp [Mdl.w, hzL]
      refine ⟨hzL, hy, ?_, ?_⟩
      · rw [hu, hw]
        ring
      · rw [hw]
        field_simp
    · filter_upwards [hev] with z hz
      by_cases hne : z = z₀
      · rw [hne]
        simp [hu0, hw0, hdu, hdw]
      · obtain ⟨hzL, hy⟩ := hz hne
        exact UW.flow_off M h hzL hy
  · have hx1 : 1 < ‖M.ι (M.x z₀)‖ := hs.resolve_left hl
    have hlt := UW.norm_x_lt M h hl hx1
    have hYpos : 0 < ‖M.ι (M.y z₀)‖ := lt_trans (lt_trans zero_lt_one hx1) hlt
    have hy : M.y z₀ ≠ 0 := fun h0 => by simp [h0] at hYpos
    obtain ⟨hua, hwa⟩ := UW.analyticAt_uw M hl hy
    have hu0 : M.u z₀ = -M.x z₀ / M.y z₀ := by simp [Mdl.u, hl]
    have hw0 : M.w z₀ = -1 / M.y z₀ := by simp [Mdl.w, hl]
    have hev1 := GlobalTheory.eventually_notMem_periodLattice M.L hl
    have hev2 := (UW.analyticAt_y M hl).continuousAt.eventually_ne hy
    refine ⟨hua, hwa, ?_, ?_, ?_, ?_⟩
    · rw [hu0, map_div₀, map_neg, norm_div, norm_neg, div_lt_one hYpos]
      exact hlt
    · rw [hw0, map_div₀, map_neg, map_one, norm_div, norm_neg, norm_one, div_lt_one hYpos]
      exact lt_trans hx1 hlt
    · filter_upwards [nhdsWithin_le_nhds hev1, nhdsWithin_le_nhds hev2] with z hzL hyz
      have hu : M.u z = -M.x z / M.y z := by simp [Mdl.u, hzL]
      have hw : M.w z = -1 / M.y z := by simp [Mdl.w, hzL]
      refine ⟨hzL, hyz, ?_, ?_⟩
      · rw [hu, hw]
        ring
      · rw [hw]
        field_simp
    · filter_upwards [hev1, hev2] with z hzL hyz
      exact UW.flow_off M h hzL hyz
end GlobalTheory.MomOne
