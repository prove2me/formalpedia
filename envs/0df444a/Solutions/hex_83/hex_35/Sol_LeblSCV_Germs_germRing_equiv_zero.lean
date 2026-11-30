-- Prove2me | solution 1 for LeblSCV.Germs.germRing_equiv_zero
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T10:08:19.159365+00:00
-- url     : https://prove2.me/submissions/a58123b2-117e-4b42-a1e6-e0782c9daff2

import Mathlib
import Definitions.hex_26.hex_45.Def_LeblSCV_Germs_holomorphicGerms

open Filter Topology Set Metric

noncomputable section

namespace M3Aux
open LeblSCV.Germs

section basics
variable {n : ℕ} {p : Fin n → ℂ}

/-- the germ of a function holomorphic near `p`. -/
def mkGerm (f : (Fin n → ℂ) → ℂ) (hf : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z) : GermRing n p :=
  ⟨(f : (𝓝 p).Germ ℂ), f, hf, rfl⟩

lemma mkGerm_val (f : (Fin n → ℂ) → ℂ) (hf : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z) :
    (mkGerm f hf).1 = (f : (𝓝 p).Germ ℂ) := rfl

lemma exists_rep (g : GermRing n p) : ∃ f : (Fin n → ℂ) → ℂ,
    ∃ hf : (∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z), g = mkGerm f hf := by
  obtain ⟨f, hf, hfg⟩ := g.2
  exact ⟨f, hf, Subtype.ext hfg.symm⟩

lemma germ_eq_iff (a b : GermRing n p) : a = b ↔ a.1 = b.1 := Subtype.ext_iff

lemma mkGerm_eq_iff {f g : (Fin n → ℂ) → ℂ} (hf : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z)
    (hg : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ g z) : mkGerm f hf = mkGerm g hg ↔ f =ᶠ[𝓝 p] g := by
  rw [germ_eq_iff, mkGerm_val, mkGerm_val, Filter.Germ.coe_eq]

lemma val_mul (a b : GermRing n p) : (a * b).1 = a.1 * b.1 := rfl
lemma val_add (a b : GermRing n p) : (a + b).1 = a.1 + b.1 := rfl
lemma val_sub (a b : GermRing n p) : (a - b).1 = a.1 - b.1 := rfl
lemma val_one : (1 : GermRing n p).1 = 1 := rfl
lemma val_zero : (0 : GermRing n p).1 = 0 := rfl

/-- evaluation of a germ at the base point. -/
noncomputable def ev (n : ℕ) (p : Fin n → ℂ) : GermRing n p →+* ℂ :=
  (Filter.Germ.valueRingHom).comp (holomorphicGerms n p).subtype

lemma ev_mkGerm (f : (Fin n → ℂ) → ℂ) (hf : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z) :
    ev n p (mkGerm f hf) = f p := rfl

lemma isUnit_iff_ev (g : GermRing n p) : IsUnit g ↔ ev n p g ≠ 0 := by
  constructor
  · intro h
    exact (h.map (ev n p)).ne_zero
  · intro h
    obtain ⟨f, hf, rfl⟩ := exists_rep g
    rw [ev_mkGerm] at h
    have hc : ContinuousAt f p := hf.self_of_nhds.continuousAt
    have hne : ∀ᶠ z in 𝓝 p, f z ≠ 0 := hc.eventually_ne h
    have hinv : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ (fun z => (f z)⁻¹) z := by
      filter_upwards [hf, hne] with z hz hz0
      exact hz.inv hz0
    refine isUnit_iff_exists_inv.2 ⟨mkGerm _ hinv, ?_⟩
    rw [germ_eq_iff, val_mul, mkGerm_val, mkGerm_val, val_one, ← Filter.Germ.coe_mul,
      ← Filter.Germ.coe_one, Filter.Germ.coe_eq]
    filter_upwards [hne] with z hz
    simp [hz]

end basics

section identity

/-- identity theorem along a complex line inside a convex open set. -/
lemma eq_zero_of_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : Set E}
    (hBo : IsOpen B) (hBc : Convex ℝ B) {F : E → ℂ} (hF : DifferentiableOn ℂ F B) {a y : E}
    (ha : a ∈ B) (hy : y ∈ B) (hline : (fun t : ℂ => F (a + t • (y - a))) =ᶠ[𝓝 0] 0) :
    F y = 0 := by
  set ℓ : ℂ → E := fun t => a + t • (y - a) with hℓ
  have hℓc : Continuous ℓ := by fun_prop
  set T := ℓ ⁻¹' B with hT
  have hTo : IsOpen T := hBo.preimage hℓc
  have hTc : Convex ℝ T := by
    intro t1 ht1 t2 ht2 s u hs hu hsu
    show ℓ (s • t1 + u • t2) ∈ B
    have key : ℓ (s • t1 + u • t2) = s • ℓ t1 + u • ℓ t2 := by
      simp only [hℓ]
      generalize y - a = w
      rw [add_smul, smul_assoc, smul_assoc, smul_add, smul_add]
      have : a = s • a + u • a := by rw [← add_smul, hsu, one_smul]
      conv_lhs => rw [this]
      abel
    rw [key]
    exact hBc ht1 ht2 hs hu hsu
  have h0 : (0 : ℂ) ∈ T := by simp [hT, hℓ, ha]
  have h1 : (1 : ℂ) ∈ T := by simp [hT, hℓ, hy]
  have hFℓ : AnalyticOnNhd ℂ (F ∘ ℓ) T :=
    (hF.comp (by fun_prop : Differentiable ℂ ℓ).differentiableOn (fun t ht => ht)).analyticOnNhd hTo
  have := hFℓ.eqOn_zero_of_preconnected_of_eventuallyEq_zero hTc.isPreconnected h0 hline
  have e := this h1
  simpa [hℓ] using e

variable {n : ℕ} {p : Fin n → ℂ}

lemma exists_ball_of_rep {f : (Fin n → ℂ) → ℂ} (hf : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z) :
    ∃ r > 0, DifferentiableOn ℂ f (ball p r) := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 hf
  exact ⟨r, hr, fun z hz => (h z hz).differentiableWithinAt⟩

/-- if every complex line through `p` meets the zero set of `f` near `p`, then `f` vanishes
near `p`. -/
lemma eventuallyEq_zero_of_lines {f : (Fin n → ℂ) → ℂ}
    (hf : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z)
    (hl : ∀ v : Fin n → ℂ, (fun t : ℂ => f (p + t • v)) =ᶠ[𝓝 0] 0) : f =ᶠ[𝓝 p] 0 := by
  obtain ⟨r, hr, hd⟩ := exists_ball_of_rep hf
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with y hy
  exact eq_zero_of_line isOpen_ball (convex_ball p r) hd (mem_ball_self hr) hy (hl (y - p))

lemma exists_line_ne {f : (Fin n → ℂ) → ℂ} (hf : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z)
    (hne : ¬ f =ᶠ[𝓝 p] 0) : ∃ v : Fin n → ℂ, ¬ (fun t : ℂ => f (p + t • v)) =ᶠ[𝓝 0] 0 := by
  by_contra h
  push_neg at h
  exact hne (eventuallyEq_zero_of_lines hf h)

instance germRing_nontrivial : Nontrivial (GermRing n p) :=
  ⟨⟨0, 1, fun h => by
    have := congrArg (ev n p) h
    simp at this⟩⟩

lemma germRing_noZeroDivisors : NoZeroDivisors (GermRing n p) := by
  constructor
  intro a b hab
  obtain ⟨fa, hfa, rfl⟩ := exists_rep a
  obtain ⟨fb, hfb, rfl⟩ := exists_rep b
  have hprod : (fun z => fa z * fb z) =ᶠ[𝓝 p] 0 := by
    have := (germ_eq_iff _ _).1 hab
    rw [val_mul, mkGerm_val, mkGerm_val, val_zero, ← Filter.Germ.coe_mul,
      ← Filter.Germ.coe_zero, Filter.Germ.coe_eq] at this
    exact this
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 (hfa.and (hfb.and hprod))
  by_cases hall : ∀ z ∈ ball p r, fa z = 0
  · left
    rw [germ_eq_iff, mkGerm_val, val_zero, ← Filter.Germ.coe_zero, Filter.Germ.coe_eq]
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with z hz
    exact hall z hz
  · right
    push_neg at hall
    obtain ⟨a0, ha0, hfa0⟩ := hall
    have hcont : ContinuousAt fa a0 := (h a0 ha0).1.continuousAt
    have hbz : fb =ᶠ[𝓝 a0] 0 := by
      filter_upwards [hcont.eventually_ne hfa0, isOpen_ball.mem_nhds ha0] with z hz hzB
      have := (h z hzB).2.2
      simp only [Pi.zero_apply, mul_eq_zero] at this
      exact this.resolve_left hz
    have hdb : DifferentiableOn ℂ fb (ball p r) := fun z hz => (h z hz).2.1.differentiableWithinAt
    rw [germ_eq_iff, mkGerm_val, val_zero, ← Filter.Germ.coe_zero, Filter.Germ.coe_eq]
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with y hy
    refine eq_zero_of_line isOpen_ball (convex_ball p r) hdb ha0 hy ?_
    have ht : Tendsto (fun t : ℂ => a0 + t • (y - a0)) (𝓝 0) (𝓝 a0) := by
      have : Continuous (fun t : ℂ => a0 + t • (y - a0)) := by fun_prop
      simpa using this.tendsto 0
    exact ht.eventually hbz

theorem germRing_isDomain (n : ℕ) (p : Fin n → ℂ) : IsDomain (GermRing n p) := by
  haveI := germRing_noZeroDivisors (n := n) (p := p)
  exact NoZeroDivisors.to_isDomain _

end identity

section nu
variable {n : ℕ} {p : Fin n → ℂ}

lemma analyticAt_line {f : (Fin n → ℂ) → ℂ} (hf : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z)
    (v : Fin n → ℂ) : AnalyticAt ℂ (fun t : ℂ => f (p + t • v)) 0 := by
  have ht : Tendsto (fun t : ℂ => p + t • v) (𝓝 0) (𝓝 p) := by
    have : Continuous (fun t : ℂ => p + t • v) := by fun_prop
    simpa using this.tendsto 0
  have hev : ∀ᶠ t in 𝓝 (0 : ℂ), DifferentiableAt ℂ (fun t : ℂ => f (p + t • v)) t := by
    filter_upwards [ht.eventually hf] with t ht'
    exact ht'.comp t (by fun_prop)
  exact Complex.analyticAt_iff_eventually_differentiableAt.2 hev

/-- the measure used for well-foundedness of strict divisibility. -/
noncomputable def nu (g : GermRing n p) : ℕ∞ :=
  ⨅ (f : (Fin n → ℂ) → ℂ) (_ : (∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z) ∧
    ((f : (𝓝 p).Germ ℂ) = g.1)) (v : Fin n → ℂ), analyticOrderAt (fun t : ℂ => f (p + t • v)) 0

lemma ev_eq_zero_of_not_isUnit {x : GermRing n p} (hx : ¬ IsUnit x) : ev n p x = 0 := by
  by_contra h
  exact hx ((isUnit_iff_ev x).2 h)

lemma nu_lt_of_dvdNotUnit {a b : GermRing n p} (h : DvdNotUnit a b) : nu a < nu b := by
  obtain ⟨ha0, x, hx, rfl⟩ := h
  obtain ⟨fa, hfa, rfl⟩ := exists_rep a
  obtain ⟨fx, hfx, rfl⟩ := exists_rep x
  -- nu a is finite
  have hfa_ne : ¬ fa =ᶠ[𝓝 p] 0 := by
    intro h; apply ha0
    rw [germ_eq_iff, mkGerm_val, val_zero, ← Filter.Germ.coe_zero, Filter.Germ.coe_eq]
    exact h
  obtain ⟨v0, hv0⟩ := exists_line_ne hfa hfa_ne
  have hlt : nu (mkGerm fa hfa) < ⊤ := by
    refine lt_of_le_of_lt (iInf₂_le_of_le fa ⟨hfa, rfl⟩ (iInf_le _ v0)) ?_
    rw [lt_top_iff_ne_top, Ne, analyticOrderAt_eq_top]
    exact hv0
  -- lower bound
  have hle : nu (mkGerm fa hfa) + 1 ≤ nu (mkGerm fa hfa * mkGerm fx hfx) := by
    refine le_iInf₂ fun fb hfb => le_iInf fun v => ?_
    have heq : fb =ᶠ[𝓝 p] fun z => fa z * fx z := by
      have := hfb.2
      rw [val_mul, mkGerm_val, mkGerm_val, ← Filter.Germ.coe_mul, Filter.Germ.coe_eq] at this
      exact this
    have ht : Tendsto (fun t : ℂ => p + t • v) (𝓝 0) (𝓝 p) := by
      have : Continuous (fun t : ℂ => p + t • v) := by fun_prop
      simpa using this.tendsto 0
    have heq' : (fun t : ℂ => fb (p + t • v)) =ᶠ[𝓝 0]
        (fun t : ℂ => fa (p + t • v)) * (fun t : ℂ => fx (p + t • v)) :=
      ht.eventually heq
    rw [analyticOrderAt_congr heq', analyticOrderAt_mul (analyticAt_line hfa v)
      (analyticAt_line hfx v)]
    have h1 : nu (mkGerm fa hfa) ≤ analyticOrderAt (fun t : ℂ => fa (p + t • v)) 0 :=
      iInf₂_le_of_le fa ⟨hfa, rfl⟩ (iInf_le _ v)
    have h2 : 1 ≤ analyticOrderAt (fun t : ℂ => fx (p + t • v)) 0 := by
      rw [ENat.one_le_iff_ne_zero, Ne, (analyticAt_line hfx v).analyticOrderAt_eq_zero]
      push_neg
      have := ev_eq_zero_of_not_isUnit hx
      rw [ev_mkGerm] at this
      simpa using this
    exact add_le_add h1 h2
  exact lt_of_lt_of_le (ENat.lt_add_one_iff (ne_top_of_lt hlt) |>.2 le_rfl) hle

theorem germRing_wfDvdMonoid (n : ℕ) (p : Fin n → ℂ) : WfDvdMonoid (GermRing n p) :=
  ⟨Subrelation.wf (fun h => nu_lt_of_dvdNotUnit h) (InvImage.wf nu wellFounded_lt)⟩

end nu

section pullback

/-- pulling back germs along a holomorphic map. -/
def pullback {m n : ℕ} (φ : (Fin m → ℂ) → (Fin n → ℂ)) (hφ : Differentiable ℂ φ)
    (q : Fin m → ℂ) (p : Fin n → ℂ) (hq : φ q = p) : GermRing n p →+* GermRing m q where
  toFun g := ⟨g.1.compTendsto φ (hq ▸ hφ.continuous.tendsto q), by
    obtain ⟨f, hf, hfg⟩ := g.2
    refine ⟨f ∘ φ, ?_, ?_⟩
    · have ht : Tendsto φ (𝓝 q) (𝓝 p) := hq ▸ hφ.continuous.tendsto q
      filter_upwards [ht.eventually hf] with z hz
      exact hz.comp z (hφ z)
    · rw [← hfg]; rfl⟩
  map_one' := rfl
  map_mul' a b := by
    obtain ⟨f, hf, rfl⟩ := exists_rep a
    obtain ⟨g, hg, rfl⟩ := exists_rep b
    rfl
  map_zero' := rfl
  map_add' a b := by
    obtain ⟨f, hf, rfl⟩ := exists_rep a
    obtain ⟨g, hg, rfl⟩ := exists_rep b
    rfl

lemma pullback_mkGerm {m n : ℕ} (φ : (Fin m → ℂ) → (Fin n → ℂ)) (hφ : Differentiable ℂ φ)
    (q : Fin m → ℂ) (p : Fin n → ℂ) (hq : φ q = p) (f : (Fin n → ℂ) → ℂ)
    (hf : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z) :
    (pullback φ hφ q p hq (mkGerm f hf)).1 = ((f ∘ φ : (Fin m → ℂ) → ℂ) : (𝓝 q).Germ ℂ) := rfl

/-- pullbacks along mutually inverse holomorphic maps give a ring isomorphism. -/
def pullbackEquiv {n : ℕ} (φ ψ : (Fin n → ℂ) → (Fin n → ℂ)) (hφ : Differentiable ℂ φ)
    (hψ : Differentiable ℂ ψ) (hφψ : ∀ z, φ (ψ z) = z) (hψφ : ∀ z, ψ (φ z) = z)
    (q p : Fin n → ℂ) (hq : φ q = p) : GermRing n p ≃+* GermRing n q :=
  RingEquiv.ofRingHom (pullback φ hφ q p hq)
    (pullback ψ hψ p q (by rw [← hq, hψφ]))
    (by
      ext g
      obtain ⟨f, hf, rfl⟩ := exists_rep g
      show ((f ∘ ψ) ∘ φ : (Fin n → ℂ) → ℂ) = (f : (𝓝 q).Germ ℂ)
      congr 1
      funext z; simp [hψφ])
    (by
      ext g
      obtain ⟨f, hf, rfl⟩ := exists_rep g
      show ((f ∘ φ) ∘ ψ : (Fin n → ℂ) → ℂ) = (f : (𝓝 p).Germ ℂ)
      congr 1
      funext z; simp [hφψ])

theorem germRing_equiv_zero (n : ℕ) (p : Fin n → ℂ) :
    Nonempty (GermRing n p ≃+* GermRing n 0) :=
  ⟨pullbackEquiv (fun z => z + p) (fun z => z - p) (by fun_prop) (by fun_prop)
    (fun z => by simp) (fun z => by simp) 0 p (by simp)⟩

end pullback

end M3Aux

end

open LeblSCV.Germs in
theorem solution (n : ℕ) (p : Fin n → ℂ) :
    Nonempty (GermRing n p ≃+* GermRing n 0) :=
  M3Aux.germRing_equiv_zero n p
