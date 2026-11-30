-- Prove2me | solution 1 for NCPSeqOpt.AugLag.Supplement.theorem_7_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:10:27.250806+00:00
-- url     : https://prove2.me/submissions/81b92923-931c-4a94-b398-47d6cf4a35e3

import Mathlib
import Definitions.hex_4f.hex_b4.Def_MoreauProx_Decomposition_Cones
import Definitions.hex_2b.hex_af.Def_NCPSeqOpt_AugLag_Setting
import Definitions.hex_24.hex_c2.Def_StrictCQ_CAKKT_Setting
import Definitions.hex_5f.hex_ee.Def_NCPSeqOpt_AugLag_Supplement_Setting

open NCPSeqOpt
open NCPSeqOpt.AugLag
open NCPSeqOpt.AugLag.Supplement

open MoreauProx.Decomposition NCPSeqOpt.AugLag
open scoped InnerProductSpace
open Filter Topology

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → E) (hG : ContDiff ℝ 1 G)
    (K : Set E) (hK : IsClosedConvexCone K)
    (xbar : EuclideanSpace ℝ (Fin n)) (hfeas : G xbar ∈ K) :
    (IsCAKKTRegular G K xbar ↔ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 f →
        IsCAKKT f G K xbar → IsKKT f G K xbar) ∧
    (IsAKKTRegular G K xbar ↔ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 f →
        IsAKKT f G K xbar → IsKKT f G K xbar) ∧
    (IsAGPRegular G K xbar ↔ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 f →
        IsAGP f G K xbar → IsKKT f G K xbar) ∧
    (IsTAKKTRegular G K xbar ↔ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 f →
        IsTAKKT f G K xbar → IsKKT f G K xbar) := by
          -- projections at the feasible point
          have hprojK : proj K (G xbar) = G xbar := by
            have hex : ∃ v, IsProj K (G xbar) v := ⟨G xbar, hfeas, fun u _ => by simp⟩
            unfold proj
            rw [dif_pos hex]
            obtain ⟨hv, hle⟩ := hex.choose_spec
            have := hle (G xbar) hfeas
            simp only [sub_self, norm_zero] at this
            have h0 : ‖G xbar - hex.choose‖ = 0 := le_antisymm this (norm_nonneg _)
            rw [norm_eq_zero, sub_eq_zero] at h0
            exact h0.symm
          have hprojP : proj (polarCone K) (G xbar) = 0 := by
            unfold proj
            split_ifs with hex
            · obtain ⟨hv, hle⟩ := hex.choose_spec
              set v := hex.choose
              have h0 : (0 : E) ∈ polarCone K := fun x _ => by simp
              have h1 := hle 0 h0
              have h2 : ⟪G xbar, v⟫_ℝ ≤ 0 := hv _ hfeas
              have h3 : ‖G xbar - v‖ ^ 2 ≤ ‖G xbar‖ ^ 2 := by
                simpa using pow_le_pow_left₀ (norm_nonneg _) h1 2
              rw [norm_sub_sq_real] at h3
              have h4 : ‖v‖ ^ 2 ≤ 0 := by nlinarith
              have h5 : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
              exact norm_eq_zero.mp h5
            · rfl
          have hgradc : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 f → Continuous (gradient f) := by
            intro f hf
            have := hf.continuous_fderiv one_ne_zero
            exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp this
          have hwlim : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 f →
              ∀ x : ℕ → EuclideanSpace ℝ (Fin n), Tendsto x atTop (𝓝 xbar) →
              ∀ v : ℕ → EuclideanSpace ℝ (Fin n),
              Tendsto (fun k => gradient f (x k) + v k) atTop (𝓝 0) →
              Tendsto v atTop (𝓝 (-gradient f xbar)) := by
            intro f hf x hx v hv
            have hg := ((hgradc f hf).tendsto xbar).comp hx
            have := hv.sub hg
            simpa using this
          have hlin : ∀ w : EuclideanSpace ℝ (Fin n),
              ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) => -⟪w, y⟫_ℝ) ∧
              ∀ y, gradient (fun y : EuclideanSpace ℝ (Fin n) => -⟪w, y⟫_ℝ) y = -w := by
            intro w
            have heq : (fun y : EuclideanSpace ℝ (Fin n) => -⟪w, y⟫_ℝ) =
                ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (-w)) := by
              funext y
              simp
            refine ⟨?_, fun y => ?_⟩
            · rw [heq]; exact ContinuousLinearMap.contDiff _
            · apply HasGradientAt.gradient
              rw [hasGradientAt_iff_hasFDerivAt, heq]
              exact ContinuousLinearMap.hasFDerivAt _
          have hsq : ∀ (a r : ℕ → ℝ), (∀ k, |a k| ≤ r k) → Tendsto r atTop (𝓝 0) →
              Tendsto a atTop (𝓝 0) := by
            intro a r h hr
            exact squeeze_zero_norm (fun k => by rw [Real.norm_eq_abs]; exact h k) hr
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
          -- CAKKT
          · intro hreg f hf hC
            obtain ⟨_, x, Λ, hΛ, hx, hgr, h1, h2⟩ := hC
            have hw := hwlim f hf x hx _ hgr
            have hmem : -gradient f xbar ∈ KC G K xbar 0 := by
              apply hreg
              refine ⟨fun k => (x k, max |⟪Λ k, proj K (G (x k))⟫_ℝ|
                |⟪Λ k, proj (polarCone K) (G (x k))⟫_ℝ|), fun k => adjD G (x k) (Λ k),
                fun k => trivial, ?_, hw, fun k => ⟨Λ k, hΛ k, le_rfl, rfl⟩⟩
              exact hx.prodMk_nhds (by simpa using h1.abs.max h2.abs)
            obtain ⟨L, hL, hle, hadj⟩ := hmem
            refine ⟨hfeas, L, hL, ?_, ?_⟩
            · rw [hadj]; simp
            · rw [hprojK] at hle
              exact abs_nonpos_iff.mp (le_of_max_le_left hle)
          · intro H w hw
            obtain ⟨z, v, -, hz, hv, hmem⟩ := hw
            have hmem' : ∀ k, ∃ Λ ∈ polarCone K, max |⟪Λ, proj K (G (z k).1)⟫_ℝ|
                |⟪Λ, proj (polarCone K) (G (z k).1)⟫_ℝ| ≤ (z k).2 ∧ adjD G (z k).1 Λ = v k := hmem
            choose L hL hle hadj using hmem'
            have hz1 : Tendsto (fun k => (z k).1) atTop (𝓝 xbar) := (continuous_fst.tendsto _).comp hz
            have hz2 : Tendsto (fun k => (z k).2) atTop (𝓝 0) := (continuous_snd.tendsto _).comp hz
            obtain ⟨hcd, hgrad⟩ := hlin w
            have hgt : Tendsto (fun k => gradient (fun y : EuclideanSpace ℝ (Fin n) => -⟪w, y⟫_ℝ) (z k).1
                + adjD G (z k).1 (L k)) atTop (𝓝 0) := by
              simp only [hgrad, hadj]
              simpa using (tendsto_const_nhds (x := -w)).add hv
            obtain ⟨-, M, hM, hgM, hcM⟩ := H _ hcd ⟨hfeas, fun k => (z k).1, L, hL, hz1, hgt,
              hsq _ _ (fun k => (le_max_left _ _).trans (hle k)) hz2,
              hsq _ _ (fun k => (le_max_right _ _).trans (hle k)) hz2⟩
            rw [hgrad] at hgM
            refine ⟨M, hM, ?_, (neg_add_eq_zero.mp hgM).symm⟩
            rw [hprojK, hprojP, hcM, inner_zero_right]; simp
          -- AKKT
          · intro hreg f hf hC
            obtain ⟨_, y, x, Λ, hΛ, hy, hx, hgr, hyK, hc⟩ := hC
            have hw := hwlim f hf x hx _ hgr
            have hmem : -gradient f xbar ∈ KA G K xbar 0 := by
              apply hreg
              refine ⟨fun k => (x k, ‖y k‖), fun k => adjD G (x k) (Λ k),
                fun k => trivial, ?_, hw, fun k => ⟨Λ k, hΛ k, y k, le_rfl, hyK k, hc k, rfl⟩⟩
              exact hx.prodMk_nhds (by simpa using hy.norm)
            obtain ⟨L, hL, y0, hy0, -, hc0, hadj⟩ := hmem
            have : y0 = 0 := norm_eq_zero.mp (le_antisymm hy0 (norm_nonneg _))
            subst this
            refine ⟨hfeas, L, hL, ?_, ?_⟩
            · rw [hadj]; simp
            · simpa using hc0
          · intro H w hw
            obtain ⟨z, v, -, hz, hv, hmem⟩ := hw
            have hmem' : ∀ k, ∃ Λ ∈ polarCone K, ∃ y : E, ‖y‖ ≤ (z k).2 ∧ G (z k).1 + y ∈ K ∧
                ⟪Λ, G (z k).1 + y⟫_ℝ = 0 ∧ adjD G (z k).1 Λ = v k := hmem
            choose L hL y hy hyK hc hadj using hmem'
            have hz1 : Tendsto (fun k => (z k).1) atTop (𝓝 xbar) := (continuous_fst.tendsto _).comp hz
            have hz2 : Tendsto (fun k => (z k).2) atTop (𝓝 0) := (continuous_snd.tendsto _).comp hz
            obtain ⟨hcd, hgrad⟩ := hlin w
            have hgt : Tendsto (fun k => gradient (fun y : EuclideanSpace ℝ (Fin n) => -⟪w, y⟫_ℝ) (z k).1
                + adjD G (z k).1 (L k)) atTop (𝓝 0) := by
              simp only [hgrad, hadj]
              simpa using (tendsto_const_nhds (x := -w)).add hv
            obtain ⟨-, M, hM, hgM, hcM⟩ := H _ hcd ⟨hfeas, y, fun k => (z k).1, L, hL,
              squeeze_zero_norm hy hz2, hz1, hgt, hyK, hc⟩
            rw [hgrad] at hgM
            exact ⟨M, hM, 0, by simp, by simpa using hfeas, by simpa using hcM,
                (neg_add_eq_zero.mp hgM).symm⟩
          -- AGP
          · intro hreg f hf hC
            obtain ⟨_, x, Λ, hΛ, hx, hgr, h1⟩ := hC
            have hw := hwlim f hf x hx _ hgr
            have hmem : -gradient f xbar ∈ KAGP G K xbar 0 := by
              apply hreg
              refine ⟨fun k => (x k, |⟪Λ k, proj K (G (x k))⟫_ℝ|), fun k => adjD G (x k) (Λ k),
                fun k => trivial, ?_, hw, fun k => ⟨Λ k, hΛ k, le_rfl, rfl⟩⟩
              exact hx.prodMk_nhds (by simpa using h1.abs)
            obtain ⟨L, hL, hle, hadj⟩ := hmem
            refine ⟨hfeas, L, hL, ?_, ?_⟩
            · rw [hadj]; simp
            · rw [hprojK] at hle
              exact abs_nonpos_iff.mp hle
          · intro H w hw
            obtain ⟨z, v, -, hz, hv, hmem⟩ := hw
            have hmem' : ∀ k, ∃ Λ ∈ polarCone K, |⟪Λ, proj K (G (z k).1)⟫_ℝ| ≤ (z k).2 ∧
                adjD G (z k).1 Λ = v k := hmem
            choose L hL hle hadj using hmem'
            have hz1 : Tendsto (fun k => (z k).1) atTop (𝓝 xbar) := (continuous_fst.tendsto _).comp hz
            have hz2 : Tendsto (fun k => (z k).2) atTop (𝓝 0) := (continuous_snd.tendsto _).comp hz
            obtain ⟨hcd, hgrad⟩ := hlin w
            have hgt : Tendsto (fun k => gradient (fun y : EuclideanSpace ℝ (Fin n) => -⟪w, y⟫_ℝ) (z k).1
                + adjD G (z k).1 (L k)) atTop (𝓝 0) := by
              simp only [hgrad, hadj]
              simpa using (tendsto_const_nhds (x := -w)).add hv
            obtain ⟨-, M, hM, hgM, hcM⟩ := H _ hcd ⟨hfeas, fun k => (z k).1, L, hL, hz1, hgt,
              hsq _ _ hle hz2⟩
            rw [hgrad] at hgM
            refine ⟨M, hM, ?_, (neg_add_eq_zero.mp hgM).symm⟩
            rw [hprojK, hcM]; simp
          -- TAKKT
          · intro hreg f hf hC
            obtain ⟨_, x, Λ, hΛ, hx, hgr, h1⟩ := hC
            have hw := hwlim f hf x hx _ hgr
            have hmem : -gradient f xbar ∈ KT G K xbar 0 := by
              apply hreg
              refine ⟨fun k => (x k, |⟪Λ k, G (x k)⟫_ℝ|), fun k => adjD G (x k) (Λ k),
                fun k => trivial, ?_, hw, fun k => ⟨Λ k, hΛ k, le_rfl, rfl⟩⟩
              exact hx.prodMk_nhds (by simpa using h1.abs)
            obtain ⟨L, hL, hle, hadj⟩ := hmem
            refine ⟨hfeas, L, hL, ?_, ?_⟩
            · rw [hadj]; simp
            · exact abs_nonpos_iff.mp hle
          · intro H w hw
            obtain ⟨z, v, -, hz, hv, hmem⟩ := hw
            have hmem' : ∀ k, ∃ Λ ∈ polarCone K, |⟪Λ, G (z k).1⟫_ℝ| ≤ (z k).2 ∧
                adjD G (z k).1 Λ = v k := hmem
            choose L hL hle hadj using hmem'
            have hz1 : Tendsto (fun k => (z k).1) atTop (𝓝 xbar) := (continuous_fst.tendsto _).comp hz
            have hz2 : Tendsto (fun k => (z k).2) atTop (𝓝 0) := (continuous_snd.tendsto _).comp hz
            obtain ⟨hcd, hgrad⟩ := hlin w
            have hgt : Tendsto (fun k => gradient (fun y : EuclideanSpace ℝ (Fin n) => -⟪w, y⟫_ℝ) (z k).1
                + adjD G (z k).1 (L k)) atTop (𝓝 0) := by
              simp only [hgrad, hadj]
              simpa using (tendsto_const_nhds (x := -w)).add hv
            obtain ⟨-, M, hM, hgM, hcM⟩ := H _ hcd ⟨hfeas, fun k => (z k).1, L, hL, hz1, hgt,
              hsq _ _ hle hz2⟩
            rw [hgrad] at hgM
            refine ⟨M, hM, ?_, (neg_add_eq_zero.mp hgM).symm⟩
            rw [hcM]; simp
