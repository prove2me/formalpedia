-- Prove2me | solution 1 for EthierKurtz.boundaryDiffusionGraph_linear
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T13:25:54.83208+00:00
-- url     : https://prove2.me/submissions/26b8951f-c5f2-44c8-8d72-4292ec25bfe1

import Definitions.hex_fe.hex_73.Def_EthierKurtz_diffusionBoundaryTests
import Definitions.hex_85.hex_86.Def_EthierKurtz_boundaryDiffusionGraph

open Filter MeasureTheory
open scoped Topology ENNReal

namespace EthierKurtzLinearAux

open EthierKurtz

lemma isOpen_J (r₀ r₁ : EReal) : IsOpen {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁} :=
  (isOpen_Ioo (a := r₀) (b := r₁)).preimage continuous_coe_real_ereal

lemma mem_iff (r₀ r₁ : EReal) (a b : ℝ → ℝ) (r : ℝ) (q : Fin 2 → ℝ)
    (f g : C(Set.Icc r₀ r₁, ℝ)) :
    (f, g) ∈ boundaryDiffusionGraph r₀ r₁ a b r q ↔
      (ContDiffOn ℝ 2 (intervalRealRestriction f) {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁} ∧
        (∀ x ∈ {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁}, intervalRealRestriction g x =
          (a x / 2) * deriv (deriv (intervalRealRestriction f)) x +
            b x * deriv (intervalRealRestriction f) x) ∧
        ∀ i : Fin 2,
          ((diffusionBoundaryTests a b r (if i = 0 then r₀ else r₁)).1 < ∞ →
            (diffusionBoundaryTests a b r (if i = 0 then r₀ else r₁)).2 = ∞ →
            Tendsto (intervalRealRestriction g)
              (Filter.comap (fun x : ℝ => (x : EReal)) (𝓝[Set.Ioo r₀ r₁] (if i = 0 then r₀ else r₁)))
              (𝓝 0)) ∧
          ((diffusionBoundaryTests a b r (if i = 0 then r₀ else r₁)).1 < ∞ →
            (diffusionBoundaryTests a b r (if i = 0 then r₀ else r₁)).2 < ∞ → ∃ L H : ℝ,
            Tendsto (intervalRealRestriction g)
              (Filter.comap (fun x : ℝ => (x : EReal)) (𝓝[Set.Ioo r₀ r₁] (if i = 0 then r₀ else r₁)))
              (𝓝 H) ∧
            Tendsto (fun x => Real.exp (boundaryDriftPrimitive a b r x) *
                deriv (intervalRealRestriction f) x)
              (Filter.comap (fun x : ℝ => (x : EReal)) (𝓝[Set.Ioo r₀ r₁] (if i = 0 then r₀ else r₁)))
              (𝓝 L) ∧
            q i * H = (if i = 0 then 1 else -1) * (1 - q i) * L)) := Iff.rfl

lemma R_add {r₀ r₁ : EReal} (f g : C(Set.Icc r₀ r₁, ℝ)) :
    intervalRealRestriction (f + g) = intervalRealRestriction f + intervalRealRestriction g := by
  funext x; simp only [intervalRealRestriction, Pi.add_apply]
  by_cases h : (x : EReal) ∈ Set.Icc r₀ r₁
  · rw [dif_pos h, dif_pos h, dif_pos h]; rfl
  · rw [dif_neg h, dif_neg h, dif_neg h]; simp

lemma R_smul {r₀ r₁ : EReal} (c : ℝ) (f : C(Set.Icc r₀ r₁, ℝ)) :
    intervalRealRestriction (c • f) = c • intervalRealRestriction f := by
  funext x; simp only [intervalRealRestriction, Pi.smul_apply]
  by_cases h : (x : EReal) ∈ Set.Icc r₀ r₁
  · rw [dif_pos h, dif_pos h]; rfl
  · rw [dif_neg h, dif_neg h]; simp

lemma R_zero {r₀ r₁ : EReal} :
    intervalRealRestriction (0 : C(Set.Icc r₀ r₁, ℝ)) = 0 := by
  funext x; simp only [intervalRealRestriction]
  by_cases h : (x : EReal) ∈ Set.Icc r₀ r₁
  · rw [dif_pos h]; rfl
  · rw [dif_neg h]; rfl

lemma R_one_eqOn {r₀ r₁ : EReal} :
    Set.EqOn (intervalRealRestriction (1 : C(Set.Icc r₀ r₁, ℝ))) (fun _ => (1 : ℝ))
      {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁} := by
  intro x hx
  unfold intervalRealRestriction
  rw [dif_pos ⟨hx.1.le, hx.2.le⟩]; simp

lemma J_mem_F (r₀ r₁ e : EReal) :
    {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁} ∈
      Filter.comap (fun x : ℝ => (x : EReal)) (𝓝[Set.Ioo r₀ r₁] e) :=
  Filter.preimage_mem_comap self_mem_nhdsWithin

lemma deriv_add_on {J : Set ℝ} (hJ : IsOpen J) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f J) (hg : ContDiffOn ℝ 2 g J) {x : ℝ} (hx : x ∈ J) :
    deriv (f + g) x = deriv f x + deriv g x := by
  have h1 : DifferentiableAt ℝ f x :=
    (hf.differentiableOn (by norm_num)).differentiableAt (hJ.mem_nhds hx)
  have h2 : DifferentiableAt ℝ g x :=
    (hg.differentiableOn (by norm_num)).differentiableAt (hJ.mem_nhds hx)
  exact deriv_add h1 h2

lemma deriv2_add_on {J : Set ℝ} (hJ : IsOpen J) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f J) (hg : ContDiffOn ℝ 2 g J) {x : ℝ} (hx : x ∈ J) :
    deriv (deriv (f + g)) x = deriv (deriv f) x + deriv (deriv g) x := by
  have heq : deriv (f + g) =ᶠ[𝓝 x] deriv f + deriv g := by
    filter_upwards [hJ.mem_nhds hx] with y hy
    exact deriv_add_on hJ hf hg hy
  rw [heq.deriv_eq]
  have hf' : ContDiffOn ℝ 1 (deriv f) J := hf.deriv_of_isOpen hJ (by norm_num)
  have hg' : ContDiffOn ℝ 1 (deriv g) J := hg.deriv_of_isOpen hJ (by norm_num)
  have h1 : DifferentiableAt ℝ (deriv f) x :=
    (hf'.differentiableOn (by norm_num)).differentiableAt (hJ.mem_nhds hx)
  have h2 : DifferentiableAt ℝ (deriv g) x :=
    (hg'.differentiableOn (by norm_num)).differentiableAt (hJ.mem_nhds hx)
  exact deriv_add h1 h2

end EthierKurtzLinearAux

open EthierKurtz EthierKurtzLinearAux in
theorem solution (r₀ r₁ : EReal) (a b : ℝ → ℝ) (r : ℝ)
    (q : Fin 2 → ℝ) :
    (0 : C(Set.Icc r₀ r₁, ℝ) × C(Set.Icc r₀ r₁, ℝ)) ∈ EthierKurtz.boundaryDiffusionGraph r₀ r₁ a b r q ∧
    (∀ x y, x ∈ EthierKurtz.boundaryDiffusionGraph r₀ r₁ a b r q →
      y ∈ EthierKurtz.boundaryDiffusionGraph r₀ r₁ a b r q → x + y ∈ EthierKurtz.boundaryDiffusionGraph r₀ r₁ a b r q) ∧
    (∀ (c : ℝ) x, x ∈ EthierKurtz.boundaryDiffusionGraph r₀ r₁ a b r q →
      c • x ∈ EthierKurtz.boundaryDiffusionGraph r₀ r₁ a b r q) ∧
    ((1 : C(Set.Icc r₀ r₁, ℝ)), (0 : C(Set.Icc r₀ r₁, ℝ))) ∈
      EthierKurtz.boundaryDiffusionGraph r₀ r₁ a b r q := by
  set J := {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁} with hJdef
  have hJ : IsOpen J := isOpen_J r₀ r₁
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- zero
    show ((0 : C(Set.Icc r₀ r₁, ℝ)), (0 : C(Set.Icc r₀ r₁, ℝ))) ∈ _
    rw [mem_iff, R_zero]
    refine ⟨contDiffOn_const, ?_, ?_⟩
    · intro x _; simp
    · intro i
      refine ⟨fun _ _ => tendsto_const_nhds, fun _ _ => ⟨0, 0, tendsto_const_nhds, ?_, by simp⟩⟩
      simpa using tendsto_const_nhds
  · rintro ⟨f1, g1⟩ ⟨f2, g2⟩ h1 h2
    rw [mem_iff] at h1 h2
    obtain ⟨hc1, he1, hb1⟩ := h1
    obtain ⟨hc2, he2, hb2⟩ := h2
    rw [Prod.mk_add_mk, mem_iff, R_add, R_add]
    refine ⟨hc1.add hc2, ?_, ?_⟩
    · intro x hx
      rw [deriv2_add_on hJ hc1 hc2 hx, deriv_add_on hJ hc1 hc2 hx]
      simp only [Pi.add_apply]
      rw [he1 x hx, he2 x hx]; ring
    · intro i
      obtain ⟨hx1, hr1⟩ := hb1 i
      obtain ⟨hx2, hr2⟩ := hb2 i
      refine ⟨fun hu hv => by have := (hx1 hu hv).add (hx2 hu hv); rw [add_zero] at this; exact this, fun hu hv => ?_⟩
      obtain ⟨L1, H1, t1, s1, e1⟩ := hr1 hu hv
      obtain ⟨L2, H2, t2, s2, e2⟩ := hr2 hu hv
      refine ⟨L1 + L2, H1 + H2, t1.add t2, ?_, by rw [mul_add, e1, e2]; ring⟩
      have := s1.add s2
      refine this.congr' ?_
      filter_upwards [J_mem_F r₀ r₁ (if i = 0 then r₀ else r₁)] with x hx
      rw [deriv_add_on hJ hc1 hc2 hx]; ring
  · rintro c ⟨f, g⟩ h
    rw [mem_iff] at h
    obtain ⟨hc, he, hb⟩ := h
    rw [Prod.smul_mk, mem_iff, R_smul, R_smul]
    have hd : ∀ x ∈ J, deriv (c • intervalRealRestriction f) x =
        c * deriv (intervalRealRestriction f) x := by
      intro x hx
      exact deriv_const_smul c ((hc.differentiableOn (by norm_num)).differentiableAt (hJ.mem_nhds hx))
    have hd2 : ∀ x ∈ J, deriv (deriv (c • intervalRealRestriction f)) x =
        c * deriv (deriv (intervalRealRestriction f)) x := by
      intro x hx
      have heq : deriv (c • intervalRealRestriction f) =ᶠ[𝓝 x]
          c • deriv (intervalRealRestriction f) := by
        filter_upwards [hJ.mem_nhds hx] with y hy
        rw [hd y hy]; rfl
      rw [heq.deriv_eq]
      have hf' : ContDiffOn ℝ 1 (deriv (intervalRealRestriction f)) J :=
        hc.deriv_of_isOpen hJ (by norm_num)
      exact deriv_const_smul c ((hf'.differentiableOn (by norm_num)).differentiableAt (hJ.mem_nhds hx))
    refine ⟨hc.const_smul c, ?_, ?_⟩
    · intro x hx
      rw [hd2 x hx, hd x hx]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [he x hx]; ring
    · intro i
      obtain ⟨hx1, hr1⟩ := hb i
      refine ⟨fun hu hv => by have := (hx1 hu hv).const_smul c; rw [smul_zero] at this; exact this, fun hu hv => ?_⟩
      obtain ⟨L1, H1, t1, s1, e1⟩ := hr1 hu hv
      refine ⟨c * L1, c * H1, t1.const_smul c, ?_, ?_⟩
      · refine (s1.const_mul c).congr' ?_
        filter_upwards [J_mem_F r₀ r₁ (if i = 0 then r₀ else r₁)] with x hx
        rw [hd x hx]; ring
      · calc q i * (c * H1) = c * (q i * H1) := by ring
          _ = _ := by rw [e1]; ring
  · rw [mem_iff, R_zero]
    have hcd : ContDiffOn ℝ 2 (intervalRealRestriction (1 : C(Set.Icc r₀ r₁, ℝ))) J :=
      contDiffOn_const.congr R_one_eqOn
    have hd : ∀ x ∈ J, deriv (intervalRealRestriction (1 : C(Set.Icc r₀ r₁, ℝ))) x = 0 := by
      intro x hx
      have : intervalRealRestriction (1 : C(Set.Icc r₀ r₁, ℝ)) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [hJ.mem_nhds hx] with y hy
        exact R_one_eqOn hy
      rw [this.deriv_eq]; simp
    refine ⟨hcd, ?_, ?_⟩
    · intro x hx
      have : deriv (deriv (intervalRealRestriction (1 : C(Set.Icc r₀ r₁, ℝ)))) x = 0 := by
        have h2 : deriv (intervalRealRestriction (1 : C(Set.Icc r₀ r₁, ℝ))) =ᶠ[𝓝 x]
            fun _ => (0 : ℝ) := by
          filter_upwards [hJ.mem_nhds hx] with y hy
          exact hd y hy
        rw [h2.deriv_eq]; simp
      rw [this, hd x hx]; simp
    · intro i
      refine ⟨fun _ _ => tendsto_const_nhds, fun _ _ => ⟨0, 0, tendsto_const_nhds, ?_, by simp⟩⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [J_mem_F r₀ r₁ (if i = 0 then r₀ else r₁)] with x hx
      rw [hd x hx]; simp
