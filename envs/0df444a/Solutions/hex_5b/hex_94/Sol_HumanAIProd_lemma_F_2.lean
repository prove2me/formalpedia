-- Prove2me | solution 1 for HumanAIProd.lemma_F_2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:56:55.406542+00:00
-- url     : https://prove2.me/submissions/fd386efe-2e7e-4510-9021-471aeffad055

import Mathlib
import Definitions.hex_80.hex_0e.Def_HumanAIProd_Forward

open HumanAIProd Set Filter

private lemma increments {p : ℝ → ℝ} {γ : ℝ} (hp : IsProductionFn p γ)
    {x y a b : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (ha : 0 ≤ a) (hab : a ≤ b) :
    p (y+b) - p (x+b) ≤ p (y+a) - p (x+a) := by
  let f := fun z => p (z+b) - p (z+a)
  have hd (z : ℝ) : HasDerivAt f (deriv p (z+b) - deriv p (z+a)) z := by
    simpa [f, Function.comp_def] using!
      (((hp.diff (z+b)).hasDerivAt.comp z ((hasDerivAt_id' z).add_const b)).sub
        ((hp.diff (z+a)).hasDerivAt.comp z ((hasDerivAt_id' z).add_const a)))
  have hf : Differentiable ℝ f := fun z => (hd z).differentiableAt
  have hm : AntitoneOn f (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hf.continuous.continuousOn hf.differentiableOn
    intro z hz
    have hz' : 0 ≤ z := interior_subset hz
    rw [(hd z).deriv]
    exact sub_nonpos.2 (hp.concave.antitoneOn_deriv (fun t _ => hp.diff t)
      (add_nonneg hz' ha) (add_nonneg hz' (ha.trans hab)) (by linarith))
  have ht := hm hx (hx.trans hxy) hxy
  unfold f at ht
  linarith

theorem solution (p lam : ℝ → ℝ) (γ s1 s2 δ μ : ℝ) (hγ : 0 < γ) (hp : IsProductionFn p γ)
    (hlam : IsTransition lam) (hlam2 : Differentiable ℝ (deriv lam)) (hs1 : 0 ≤ s1)
    (hs12 : s1 < s2) (hδ : 0 < δ) (hμ : 0 < μ) (V1 V2 : ℝ → ℝ)
    (hV : IsHJB p lam γ s1 s2 δ μ V1 V2) (h14 : Footnote14 p lam γ (rhoGap V1 V2)) :
    ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      (∀ c ∈ Icc a b, effortD p lam γ s1 (rhoGap V1 V2) c < s2 - s1) →
      effortD p lam γ s1 (rhoGap V1 V2) b ≤ effortD p lam γ s1 (rhoGap V1 V2) a := by
  intro a b ha hab hs
  have hb := ha.trans hab
  let ρ := rhoGap V1 V2
  let f (z e : ℝ) := p (s1+e+z) - γ*e + lam e * ρ z
  let S (z : ℝ) := {e : ℝ | 0 ≤ e ∧ ∀ t, 0 ≤ t → f z t ≤ f z e}
  have bound (z : ℝ) (hz : 0 ≤ z) : BddAbove (S z) := by
    obtain ⟨c,hc,hc'⟩ := h14 z hz
    obtain ⟨R,hR⟩ := eventually_atTop.1 hc'
    refine ⟨max R ((p (s1+z) - p 0 - f z 0)/(γ-c)), ?_⟩
    intro e he
    by_contra! h
    have ht := (div_lt_iff₀ (sub_pos.2 hc)).mp ((le_max_right _ _).trans_lt h)
    have hu := hR e ((le_max_left _ _).trans h.le)
    change p e + ρ z * lam e ≤ c * e at hu
    have hi := increments hp (x:=0) (y:=e) (a:=0) (b:=s1+z) le_rfl he.1 le_rfl (add_nonneg hs1 hz)
    rw [zero_add, add_zero, zero_add, show e+(s1+z) = s1+e+z by ring] at hi
    have hv := he.2 0 le_rfl
    dsimp [f] at hv ht
    linarith only [hi, hu, ht, hv]
  obtain ⟨x,hx,hx'⟩ := (hV.low a ha).1
  have opt : x ∈ S a := by
    refine ⟨hx,fun t ht => ?_⟩
    change f a x = δ * V1 a at hx'
    rw [hx']
    exact (hV.low a ha).2 ⟨t,ht,rfl⟩
  have hgap : x < s2-s1 := (le_csSup (bound a ha) opt).trans_lt (hs a ⟨le_rfl,hab⟩)
  have hρ : ρ b ≤ ρ a := by
    obtain ⟨y,hy,hy'⟩ := (hV.high b hb).1
    have hi := (hV.high a ha).2 (show p (s2+y+a) - γ*y ∈ _ from ⟨y,hy,rfl⟩)
    have hl := (hV.low b hb).2 (show p (s1+x+b) - γ*x + lam x*(V2 b-V1 b) ∈ _ from ⟨x,hx,rfl⟩)
    have hu := increments hp (x:=s1+x) (y:=s2+y) (a:=a) (b:=b)
      (add_nonneg hs1 hx) (by linarith [mem_Ici.mp hy]) ha hab
    by_contra! h
    change V2 a - V1 a < V2 b - V1 b at h
    have ht := mul_lt_mul_of_pos_left h (add_pos (add_pos hδ hμ) (hlam.pos _ hx))
    linarith only [hx',hy',hi,hl,hu,ht]
  change sSup (S b) ≤ sSup (S a)
  obtain ⟨y,hy,hy'⟩ := (hV.low b hb).1
  have opt' : y ∈ S b := by
    refine ⟨hy,fun t ht => ?_⟩
    change f b y = δ * V1 b at hy'
    rw [hy']
    exact (hV.low b hb).2 ⟨t,ht,rfl⟩
  apply csSup_le ⟨y,opt'⟩
  intro t ht
  rcases le_or_gt t x with h|h
  · exact h.trans (le_csSup (bound a ha) opt)
  apply le_csSup (bound a ha)
  refine ⟨ht.1,fun z hz => (opt.2 z hz).trans ?_⟩
  have hu := increments hp (x:=s1+x) (y:=s1+t) (a:=a) (b:=b)
    (add_nonneg hs1 hx) (by linarith) ha hab
  have hd := mul_nonneg (sub_nonneg.2 (hlam.mono hx ht.1 h).le) (sub_nonneg.2 hρ)
  have hm := ht.2 x hx
  dsimp [f] at hm ⊢
  linarith only [hd,hu,hm]
