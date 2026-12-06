-- Prove2me | solution 1 for FiniteEnergyPlane.exists_linearization_rightInverse_sobolevNorm_le
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T17:51:02.479968+00:00
-- url     : https://prove2.me/submissions/a2cdd007-410d-458c-bf42-2f665ad46a21
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting
import Mathlib
import Theorems.hex_9c.hex_bc.Thm_DbarRegularity_sobolevNorm_const_smul
import Theorems.hex_88.hex_c1.Thm_DbarRegularity_sobolevNorm_lt_top
import Theorems.hex_5c.hex_c7.Thm_DbarRegularity_eqOn_zero_of_sobolevNorm_eq_zero
import Theorems.hex_67.hex_c8.Thm_DbarRegularity_sobolevNorm_zero
import Theorems.hex_84.hex_83.Thm_JHolomorphic_deriv_dbarJ_add_smul_linear
import Theorems.hex_19.hex_63.Thm_FiniteEnergyPlane_exists_subseq_tendsto_linearization_kernel
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem ri_lt_two_mul (D : ℝ≥0∞) (h0 : D ≠ 0) (ht : D ≠ ⊤) : D < 2 * D := by
  rw [two_mul]; exact ENNReal.lt_add_right ht h0

theorem ri_inv_mul_le_two (D X : ℝ≥0∞) (h0 : D ≠ 0) (ht : D ≠ ⊤) (hX : X ≤ 2 * D) :
    D⁻¹ * X ≤ 2 := by
  calc D⁻¹ * X ≤ D⁻¹ * (2 * D) := by gcongr
    _ = 2 * (D⁻¹ * D) := by ring
    _ = 2 := by rw [ENNReal.inv_mul_cancel h0 ht, mul_one]

theorem ri_one_le_inv_mul (D X : ℝ≥0∞) (h0 : D ≠ 0) (ht : D ≠ ⊤) (hX : D ≤ X) :
    1 ≤ D⁻¹ * X := by
  calc (1 : ℝ≥0∞) = D⁻¹ * D := (ENNReal.inv_mul_cancel h0 ht).symm
    _ ≤ D⁻¹ * X := by gcongr

theorem ri_inv_mul_le_inv (n : ℕ) (G D : ℝ≥0∞) (h0 : D ≠ 0) (ht : D ≠ ⊤)
    (h : ((n : ℝ≥0∞) + 1) * G ≤ D) : D⁻¹ * G ≤ ((n : ℝ≥0∞) + 1)⁻¹ := by
  have hn0 : ((n : ℝ≥0∞) + 1) ≠ 0 := by positivity
  have hnt : ((n : ℝ≥0∞) + 1) ≠ ⊤ := by simp
  have hG : G ≤ ((n : ℝ≥0∞) + 1)⁻¹ * D := by
    calc G = ((n : ℝ≥0∞) + 1)⁻¹ * (((n : ℝ≥0∞) + 1) * G) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hn0 hnt, one_mul]
      _ ≤ ((n : ℝ≥0∞) + 1)⁻¹ * D := by gcongr
  calc D⁻¹ * G ≤ D⁻¹ * (((n : ℝ≥0∞) + 1)⁻¹ * D) := by gcongr
    _ = ((n : ℝ≥0∞) + 1)⁻¹ * (D⁻¹ * D) := by ring
    _ = ((n : ℝ≥0∞) + 1)⁻¹ := by rw [ENNReal.inv_mul_cancel h0 ht, mul_one]

theorem ri_enorm_inv_toReal (D : ℝ≥0∞) (h0 : D ≠ 0) (ht : D ≠ ⊤) :
    ‖(D.toReal)⁻¹‖ₑ = D⁻¹ := by
  have hd : 0 < D.toReal := ENNReal.toReal_pos h0 ht
  rw [Real.enorm_eq_ofReal (inv_nonneg.2 hd.le), ENNReal.ofReal_inv_of_pos hd,
    ENNReal.ofReal_toReal ht]

theorem ri_tendsto_inv_succ :
    Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
  have h := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  refine h.congr fun n => ?_
  simp [Function.comp]

theorem exists_linearization_rightInverse_sobolevNorm_le_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀)
    (honto : ∀ f : ℂ → V 1, ContDiffOn ℝ ∞ f (closedBall 0 1) →
      ∃ ξ : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) ∧
        (∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) ∧
        ∀ z ∈ ball (0 : ℂ) 1,
          deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ) z) 0 = f z)
    (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤) :
    ∃ C : ℝ≥0, ∀ g : ℂ → V 1, ContDiffOn ℝ ∞ g (closedBall 0 1) →
      ∃ ξ : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) ∧
        (∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) ∧
        (∀ z ∈ ball (0 : ℂ) 1,
          deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ) z) 0 = g z) ∧
        DbarRegularity.sobolevNorm 2 p (ball 0 1) ξ ≤
          C * DbarRegularity.sobolevNorm 1 p (ball 0 1) g := by
  classical
  set J := Jtilde H J₀ with hJdef
  set Dc : Set ℂ := closedBall 0 1 with hDc
  set B : Set ℂ := ball 0 1 with hB
  -- the linearized operator, as a function of the field
  set L : (ℂ → V 1) → ℂ → V 1 := fun ξ z =>
    deriv (fun τ : ℝ => JHolomorphic.dbarJ J (u₀ + τ • ξ) z) 0 with hLdef
  set N1 : (ℂ → V 1) → ℝ≥0∞ := fun f => DbarRegularity.sobolevNorm 1 p B f with hN1
  set N2 : (ℂ → V 1) → ℝ≥0∞ := fun f => DbarRegularity.sobolevNorm 2 p B f with hN2
  set S : (ℂ → V 1) → Prop := fun ξ =>
    ContDiffOn ℝ ∞ ξ Dc ∧ ∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t)) with hSdef
  have hp0 : p ≠ 0 := (zero_lt_two.trans hp).ne'
  have hBD : B ⊆ Dc := ball_subset_closedBall
  have hnD : ∀ w ∈ B, Dc ∈ 𝓝 w := fun w hw => mem_of_superset (isOpen_ball.mem_nhds hw) hBD
  -- differentiability of `u₀` and of `J̃₀` along `u₀`
  have hu₀' := hu₀
  obtain ⟨⟨-, hu, hu0, -, -, -⟩, -⟩ := hu₀'
  simp only [Finset.coe_empty, Set.diff_empty] at hu hu0
  obtain ⟨hOo, hJc, -⟩ := (jtilde_isAlmostComplexOn H hH J₀ hJ₀).1
  have hud : ∀ w ∈ B, DifferentiableAt ℝ u₀ w := fun w hw =>
    (hu.contDiffAt (hnD w hw)).differentiableAt (by simp)
  have hJd : ∀ w ∈ B, DifferentiableAt ℝ J (u₀ w) := fun w hw =>
    (hJc.contDiffAt (hOo.mem_nhds (hu0 w (hBD hw)))).differentiableAt (by simp)
  have hSd : ∀ ξ, S ξ → ∀ w ∈ B, DifferentiableAt ℝ ξ w := fun ξ hξ w hw =>
    (hξ.1.contDiffAt (hnD w hw)).differentiableAt (by simp)
  -- linearity
  have hlin : ∀ ξ η, S ξ → S η → ∀ a b : ℝ, ∀ z ∈ B,
      L (a • ξ + b • η) z = a • L ξ z + b • L η z := fun ξ η hξ hη a b z hz =>
    JHolomorphic.deriv_dbarJ_add_smul_linear J u₀ ξ η z a b (hud z hz) (hSd ξ hξ z hz)
      (hSd η hη z hz) (hJd z hz)
  have hSlin : ∀ ξ η, S ξ → S η → ∀ a b : ℝ, S (a • ξ + b • η) := by
    intro ξ η hξ hη a b
    refine ⟨(hξ.1.const_smul a).add (hη.1.const_smul b), fun t => ?_⟩
    obtain ⟨v, hv⟩ := hξ.2 t
    obtain ⟨w, hw⟩ := hη.2 t
    refine ⟨a • v + b • w, ?_⟩
    simp only [map_add, map_smul, hv, hw, Pi.add_apply, Pi.smul_apply]
  have hS0 : S 0 := ⟨contDiffOn_const, fun t => ⟨0, by simp⟩⟩
  have hL0 : ∀ z, L 0 z = 0 := by
    intro z
    simp only [hLdef, smul_zero, add_zero, deriv_const]
  have hsub : ∀ f h : ℂ → V 1, f - h = (1 : ℝ) • f + (-1 : ℝ) • h := by
    intro f h; funext z; simp [sub_eq_add_neg]
  have hN2fin : ∀ ξ, S ξ → N2 ξ ≠ ⊤ := fun ξ hξ =>
    (DbarRegularity.sobolevNorm_lt_top 2 p 0 1 one_pos ξ
      (hξ.1.of_le (WithTop.coe_le_coe.2 le_top))).ne
  have hN2smul : ∀ ξ, S ξ → ∀ c : ℝ, N2 (c • ξ) = ‖c‖ₑ * N2 ξ := fun ξ hξ c =>
    DbarRegularity.sobolevNorm_const_smul 2 p B isOpen_ball c ξ
      ((hξ.1.of_le (WithTop.coe_le_coe.2 le_top)).mono hBD)
  -- argue by contradiction
  by_contra hne
  push_neg at hne
  have hbad : ∀ n : ℕ, ∃ g : ℂ → V 1, ContDiffOn ℝ ∞ g Dc ∧
      ∀ ξ, S ξ → (∀ z ∈ B, L ξ z = g z) → ((n : ℝ≥0∞) + 1) * N1 g < N2 ξ := by
    intro n
    obtain ⟨g, hg, hgb⟩ := hne ((n : ℝ≥0) + 1)
    refine ⟨g, hg, fun ξ hξ hLξ => ?_⟩
    have h := hgb ξ hξ.1 hξ.2 hLξ
    simpa using h
  choose g hg hgbad using hbad
  choose ξ hξs hξb hξL using fun n => honto (g n) (hg n)
  have hS : ∀ n, S (ξ n) := fun n => ⟨hξs n, hξb n⟩
  have hξL' : ∀ n, ∀ z ∈ B, L (ξ n) z = g n z := fun n z hz => hξL n z hz
  have hpos : ∀ n, N1 (g n) ≠ 0 := by
    intro n h0
    have heq := DbarRegularity.eqOn_zero_of_sobolevNorm_eq_zero 1 p hp0 B isOpen_ball (g n)
      ((hg n).continuousOn.mono hBD) h0
    have h := hgbad n 0 hS0 (fun z hz => by rw [hL0 z, heq hz]; rfl)
    have hz : N2 (0 : ℂ → V 1) = 0 := DbarRegularity.sobolevNorm_zero 2 p _
    rw [h0, mul_zero, hz] at h
    exact lt_irrefl _ h
  -- the kernel and the distance to it
  set K : Set (ℂ → V 1) := {κ | S κ ∧ ∀ z ∈ B, L κ z = 0} with hKdef
  have hK0 : (0 : ℂ → V 1) ∈ K := ⟨hS0, fun z _ => hL0 z⟩
  have hKlin : ∀ κ₁ ∈ K, ∀ κ₂ ∈ K, ∀ a b : ℝ, a • κ₁ + b • κ₂ ∈ K := by
    intro κ₁ hκ₁ κ₂ hκ₂ a b
    refine ⟨hSlin _ _ hκ₁.1 hκ₂.1 a b, fun z hz => ?_⟩
    rw [hlin _ _ hκ₁.1 hκ₂.1 a b z hz, hκ₁.2 z hz, hκ₂.2 z hz, smul_zero, smul_zero, add_zero]
  set D : ℕ → ℝ≥0∞ := fun n => ⨅ κ ∈ K, N2 (ξ n - κ) with hDdef
  have hDge : ∀ n : ℕ, ((n : ℝ≥0∞) + 1) * N1 (g n) ≤ D n := by
    intro n
    refine le_iInf₂ fun κ hκ => (hgbad n (ξ n - κ) ?_ ?_).le
    · rw [hsub]; exact hSlin _ _ (hS n) hκ.1 1 (-1)
    · intro z hz
      rw [hsub, hlin _ _ (hS n) hκ.1 1 (-1) z hz, hξL' n z hz, hκ.2 z hz]
      simp
  have hD0 : ∀ n, D n ≠ 0 := by
    intro n h
    have h1 : ((n : ℝ≥0∞) + 1) * N1 (g n) ≠ 0 := mul_ne_zero (by positivity) (hpos n)
    exact h1 (le_antisymm ((hDge n).trans h.le) bot_le)
  have hDt : ∀ n, D n ≠ ⊤ := by
    intro n h
    have h1 : D n ≤ N2 (ξ n - 0) := iInf₂_le 0 hK0
    rw [sub_zero, h] at h1
    exact hN2fin _ (hS n) (top_le_iff.1 h1)
  have hnear : ∀ n, ∃ κ ∈ K, N2 (ξ n - κ) < 2 * D n := by
    intro n
    have h := ri_lt_two_mul (D n) (hD0 n) (hDt n)
    simp only [hDdef, iInf_lt_iff] at h
    obtain ⟨κ, hκ, h⟩ := h
    exact ⟨κ, hκ, h⟩
  choose κ hκK hκlt using hnear
  set d : ℕ → ℝ := fun n => (D n).toReal with hddef
  have hd : ∀ n, 0 < d n := fun n => ENNReal.toReal_pos (hD0 n) (hDt n)
  have hdn : ∀ n, ‖(d n)⁻¹‖ₑ = (D n)⁻¹ := fun n => ri_enorm_inv_toReal _ (hD0 n) (hDt n)
  set η : ℕ → ℂ → V 1 := fun n => (d n)⁻¹ • ξ n + (-(d n)⁻¹) • κ n with hηdef
  set g' : ℕ → ℂ → V 1 := fun n => (d n)⁻¹ • g n with hg'def
  have hηS : ∀ n, S (η n) := fun n => hSlin _ _ (hS n) (hκK n).1 _ _
  have hηeq : ∀ n, η n = (d n)⁻¹ • (ξ n - κ n) := by
    intro n; funext z
    simp only [hηdef, Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
    rw [smul_sub, neg_smul, sub_eq_add_neg]
  have hηL : ∀ n, ∀ z ∈ B, L (η n) z = g' n z := by
    intro n z hz
    rw [hlin _ _ (hS n) (hκK n).1 _ _ z hz, hξL' n z hz, (hκK n).2 z hz, smul_zero, add_zero]
    rfl
  have hg' : ∀ n, ContDiffOn ℝ ∞ (g' n) Dc := fun n => ((hg n).const_smul (d n)⁻¹).congr fun _ _ => rfl
  have hηB : ∀ n, N2 (η n) ≤ ((2 : ℝ≥0) : ℝ≥0∞) := by
    intro n
    have hsS : S (ξ n - κ n) := by rw [hsub]; exact hSlin _ _ (hS n) (hκK n).1 1 (-1)
    rw [hηeq n, hN2smul _ hsS, hdn n]
    exact_mod_cast ri_inv_mul_le_two _ _ (hD0 n) (hDt n) (hκlt n).le
  have hg'0 : Tendsto (fun n => N1 (g' n)) atTop (𝓝 0) := by
    have hle : ∀ n : ℕ, N1 (g' n) ≤ ((n : ℝ≥0∞) + 1)⁻¹ := by
      intro n
      have hs := DbarRegularity.sobolevNorm_const_smul 1 p B isOpen_ball (d n)⁻¹ (g n)
        (((hg n).of_le (WithTop.coe_le_coe.2 le_top)).mono hBD)
      show DbarRegularity.sobolevNorm 1 p B ((d n)⁻¹ • g n) ≤ _
      rw [hs, hdn n]
      exact ri_inv_mul_le_inv n _ _ (hD0 n) (hDt n) (hDge n)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ri_tendsto_inv_succ
      (fun _ => bot_le) hle
  have hfar : ∀ n, ∀ κ' ∈ K, 1 ≤ N2 (η n - κ') := by
    intro n κ' hκ'
    have hmem : (1 : ℝ) • κ n + d n • κ' ∈ K := hKlin _ (hκK n) _ hκ' 1 (d n)
    have halg : η n - κ' = (d n)⁻¹ • (ξ n - ((1 : ℝ) • κ n + d n • κ')) := by
      funext z
      simp only [hηdef, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_sub, smul_add, smul_smul,
        inv_mul_cancel₀ (hd n).ne', one_smul, neg_smul, mul_one, Pi.neg_apply]
      module
    have hsS : S (ξ n - ((1 : ℝ) • κ n + d n • κ')) := by
      rw [hsub]; exact hSlin _ _ (hS n) hmem.1 1 (-1)
    rw [halg, hN2smul _ hsS, hdn n]
    exact ri_one_le_inv_mul _ _ (hD0 n) (hDt n) (iInf₂_le _ hmem)
  obtain ⟨φ, -, κ', hκ's, hκ'b, hκ'L, hlim⟩ :=
    exists_subseq_tendsto_linearization_kernel H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀ p hp hp'
      η g' 2 (fun n => (hηS n).1) (fun n => (hηS n).2) hηB hg' hηL hg'0
  have hK' : κ' ∈ K := ⟨⟨hκ's, hκ'b⟩, hκ'L⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds zero_lt_one))
  exact absurd (hN N le_rfl) (not_lt.2 (hfar (φ N) κ' hK'))

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀)
    (honto : ∀ f : ℂ → V 1, ContDiffOn ℝ ∞ f (closedBall 0 1) →
      ∃ ξ : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) ∧
        (∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) ∧
        ∀ z ∈ ball (0 : ℂ) 1,
          deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ) z) 0 = f z)
    (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤) :
    ∃ C : ℝ≥0, ∀ g : ℂ → V 1, ContDiffOn ℝ ∞ g (closedBall 0 1) →
      ∃ ξ : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) ∧
        (∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) ∧
        (∀ z ∈ ball (0 : ℂ) 1,
          deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ) z) 0 = g z) ∧
        DbarRegularity.sobolevNorm 2 p (ball 0 1) ξ ≤
          C * DbarRegularity.sobolevNorm 1 p (ball 0 1) g :=
  exists_linearization_rightInverse_sobolevNorm_le_aux H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀ honto p hp hp'
