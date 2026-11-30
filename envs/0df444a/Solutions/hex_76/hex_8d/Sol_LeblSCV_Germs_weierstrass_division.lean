-- Prove2me | solution 1 for LeblSCV.Germs.weierstrass_division
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T10:09:16.652086+00:00
-- url     : https://prove2.me/submissions/7c776e94-0d63-49ca-be8e-a157fef1d8e3

import Mathlib
import Definitions.hex_f8.hex_46.Def_LeblSCV_Germs_weierstrassPolynomial
import Theorems.hex_64.hex_02.Thm_LeblSCV_Shared_circleIntegral_differentiableOn_of_param
import Theorems.hex_bb.hex_2d.Thm_LeblSCV_Shared_poly_eq_zero_of_eq_mul_of_roots_mem

open Polynomial Metric Filter Topology Set Real

namespace DivAux
open LeblSCV.Germs


/-- coefficient of `w^j` in the difference quotient `(P(ζ) - P(w)) / (ζ - w)`. -/
noncomputable def Tcoef {k : ℕ} (c : Fin k → ℂ) (ζ : ℂ) (j : ℕ) : ℂ :=
  ζ ^ (k - 1 - j) + ∑ l : Fin k, if j < (l : ℕ) then c l * ζ ^ ((l : ℕ) - 1 - j) else 0

lemma pow_sub_pow_eq (ζ w : ℂ) (m : ℕ) :
    ζ ^ m - w ^ m = (ζ - w) * ∑ j ∈ Finset.range m, ζ ^ (m - 1 - j) * w ^ j := by
  have h := (Commute.all w ζ).geom_sum₂_mul m
  have : ∑ j ∈ Finset.range m, ζ ^ (m - 1 - j) * w ^ j =
      ∑ i ∈ Finset.range m, w ^ i * ζ ^ (m - 1 - i) := by
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [this]
  linear_combination h

lemma sum_range_ite_lt (g : ℕ → ℂ) {l k : ℕ} (hl : l ≤ k) :
    ∑ j ∈ Finset.range k, (if j < l then g j else 0) = ∑ j ∈ Finset.range l, g j := by
  rw [← Finset.sum_range_add_sum_Ico _ hl]
  have h1 : ∑ j ∈ Finset.range l, (if j < l then g j else 0) = ∑ j ∈ Finset.range l, g j :=
    Finset.sum_congr rfl fun j hj => if_pos (Finset.mem_range.1 hj)
  have h2 : ∑ j ∈ Finset.Ico l k, (if j < l then g j else 0) = 0 :=
    Finset.sum_eq_zero fun j hj => if_neg (by simp at hj; omega)
  rw [h1, h2, add_zero]

lemma wpoly_sub_eq {k : ℕ} (c : Fin k → ℂ) (ζ w : ℂ) :
    (ζ ^ k + ∑ l : Fin k, c l * ζ ^ (l : ℕ)) - (w ^ k + ∑ l : Fin k, c l * w ^ (l : ℕ)) =
      (ζ - w) * ∑ j : Fin k, Tcoef c ζ j * w ^ (j : ℕ) := by
  have e1 : (ζ ^ k + ∑ l : Fin k, c l * ζ ^ (l : ℕ)) - (w ^ k + ∑ l : Fin k, c l * w ^ (l : ℕ))
      = (ζ ^ k - w ^ k) + ∑ l : Fin k, c l * (ζ ^ (l : ℕ) - w ^ (l : ℕ)) := by
    rw [Finset.sum_congr rfl (fun l _ => mul_sub (c l) _ _), Finset.sum_sub_distrib]; ring
  rw [e1]
  simp only [pow_sub_pow_eq ζ w, Tcoef, add_mul, Finset.sum_add_distrib, mul_add]
  congr 1
  · rw [Fin.sum_univ_eq_sum_range (fun j => ζ ^ (k - 1 - j) * w ^ j)]
  · have hL : ∀ l : Fin k, c l * ((ζ - w) * ∑ j ∈ Finset.range l, ζ ^ ((l:ℕ) - 1 - j) * w ^ j)
        = ∑ j : Fin k, (ζ - w) *
          (if (j:ℕ) < l then c l * ζ ^ ((l:ℕ) - 1 - j) * w ^ (j:ℕ) else 0) := by
      intro l
      rw [Fin.sum_univ_eq_sum_range (fun j => (ζ - w) *
        (if j < (l:ℕ) then c l * ζ ^ ((l:ℕ) - 1 - j) * w ^ j else 0))]
      simp only [mul_ite, mul_zero]
      rw [sum_range_ite_lt _ l.isLt.le, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl (fun l _ => hL l), Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> ring

/-- equality at a point from equality on a punctured neighborhood, for continuous functions. -/
lemma eq_of_eventuallyEq_nhdsNE {f g : ℂ → ℂ} {a : ℂ} (hf : ContinuousAt f a)
    (hg : ContinuousAt g a) (h : f =ᶠ[𝓝[≠] a] g) : f a = g a :=
  tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' h.symm)




lemma wpoly_ne_zero_of_le {k : ℕ} (hk : 1 ≤ k) (a : Fin k → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hS : ∑ l, ‖a l‖ * ρ ^ (l : ℕ) < ρ ^ k) {ζ : ℂ} (hζ : ρ ≤ ‖ζ‖) :
    ζ ^ k + ∑ l, a l * ζ ^ (l : ℕ) ≠ 0 := by
  intro h
  have h1 : ζ ^ k = -∑ l, a l * ζ ^ (l : ℕ) := by linear_combination h
  set t := ‖ζ‖ / ρ with ht_def
  have ht : 1 ≤ t := (one_le_div hρ).2 hζ
  have ht0 : 0 < t := by linarith
  have hζt : ‖ζ‖ = t * ρ := by rw [ht_def]; field_simp
  have h2 : ‖ζ‖ ^ k ≤ ∑ l, ‖a l‖ * ‖ζ‖ ^ (l : ℕ) := by
    rw [← norm_pow, h1, norm_neg]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun l _ => by
      rw [norm_mul, norm_pow]))
  have h3 : ∑ l, ‖a l‖ * ‖ζ‖ ^ (l : ℕ) ≤ t ^ (k - 1) * ∑ l, ‖a l‖ * ρ ^ (l : ℕ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [hζt, mul_pow]
    have : t ^ (l : ℕ) ≤ t ^ (k - 1) := pow_le_pow_right₀ ht (by omega)
    calc ‖a l‖ * (t ^ (l:ℕ) * ρ ^ (l:ℕ)) ≤ ‖a l‖ * (t ^ (k-1) * ρ ^ (l:ℕ)) := by gcongr
      _ = _ := by ring
  have h4 : t ^ (k - 1) * ∑ l, ‖a l‖ * ρ ^ (l : ℕ) < t ^ (k-1) * ρ ^ k :=
    mul_lt_mul_of_pos_left hS (pow_pos ht0 _)
  have h5 : t ^ (k-1) * ρ ^ k ≤ ‖ζ‖ ^ k := by
    rw [hζt, mul_pow]
    have : t ^ (k-1) ≤ t ^ k := pow_le_pow_right₀ ht (by omega)
    gcongr
  linarith

/-- the polynomial `X^k + ∑ a_l X^l`. -/
noncomputable def wpolyPoly {k : ℕ} (a : Fin k → ℂ) : ℂ[X] :=
  X ^ k + ∑ l : Fin k, C (a l) * X ^ (l : ℕ)

lemma wpolyPoly_monic {k : ℕ} (a : Fin k → ℂ) : (wpolyPoly a).Monic :=
  monic_X_pow_add (degree_sum_fin_lt a)

lemma wpolyPoly_natDegree {k : ℕ} (a : Fin k → ℂ) : (wpolyPoly a).natDegree = k := by
  unfold wpolyPoly
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]; exact degree_sum_fin_lt a

lemma wpolyPoly_eval {k : ℕ} (a : Fin k → ℂ) (w : ℂ) :
    (wpolyPoly a).eval w = w ^ k + ∑ l, a l * w ^ (l : ℕ) := by
  simp [wpolyPoly, eval_finset_sum]

lemma poly_eventually_ne (p : ℂ[X]) (hp : p ≠ 0) (a : ℂ) : ∀ᶠ v in 𝓝[≠] a, p.eval v ≠ 0 := by
  have hfin : {v | p.eval v = 0}.Finite :=
    (p.roots.toFinset.finite_toSet).subset (fun v hv => by
      simp only [mem_setOf_eq] at hv
      simp [mem_roots hp, IsRoot.def, hv])
  have hcl : IsClosed ({v | p.eval v = 0} \ {a}) := (hfin.diff).isClosed
  have hmem : ({v | p.eval v = 0} \ {a})ᶜ ∈ 𝓝 a :=
    hcl.isOpen_compl.mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with v hv hva
  intro h
  exact hv ⟨h, hva⟩

lemma Tcoef_differentiableOn {d k : ℕ} {s : Set ((Fin d → ℂ) × ℂ)} (c : Fin k → (Fin d → ℂ) → ℂ)
    (hc : ∀ l, DifferentiableOn ℂ (fun p : (Fin d → ℂ) × ℂ => c l p.1) s) (j : ℕ) :
    DifferentiableOn ℂ (fun p : (Fin d → ℂ) × ℂ => Tcoef (fun l => c l p.1) p.2 j) s := by
  unfold Tcoef
  apply DifferentiableOn.add (by fun_prop)
  apply DifferentiableOn.fun_sum
  intro l _
  split_ifs
  · exact (hc l).mul (by fun_prop)
  · exact differentiableOn_const _

lemma wpolyFun_differentiableOn {d k : ℕ} {U' : Set (Fin d → ℂ)} (c : Fin k → (Fin d → ℂ) → ℂ)
    (hc : ∀ l, DifferentiableOn ℂ (c l) U') :
    DifferentiableOn ℂ (weierstrassPolyFun c) (U' ×ˢ univ) := by
  unfold weierstrassPolyFun
  apply DifferentiableOn.add (by fun_prop)
  apply DifferentiableOn.fun_sum
  intro l _
  exact ((hc l).comp differentiableOn_fst (fun p hp => hp.1)).mul (by fun_prop)

lemma norm_prod_lt {d : ℕ} {x : Fin d → ℂ} {w : ℂ} {r : ℝ} (hx : ‖x‖ < r) (hw : ‖w‖ < r) :
    ‖(x, w)‖ < r := by
  rw [Prod.norm_def]; exact max_lt hx hw

lemma DOn_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : Set E} {c d : E → ℂ}
    (hc : DifferentiableOn ℂ c s) (hd : DifferentiableOn ℂ d s) (hx : ∀ x ∈ s, d x ≠ 0) :
    DifferentiableOn ℂ (fun x => c x / d x) s := by
  simp_rw [div_eq_mul_inv]
  exact hc.fun_mul (hd.fun_inv hx)

theorem weierstrass_division {d k : ℕ} (hk : 1 ≤ k) (W : Set ((Fin d → ℂ) × ℂ))
    (hW : IsOpen W) (h0W : (0 : (Fin d → ℂ) × ℂ) ∈ W) (f : (Fin d → ℂ) × ℂ → ℂ)
    (hf : DifferentiableOn ℂ f W) (U' : Set (Fin d → ℂ)) (c : Fin k → (Fin d → ℂ) → ℂ)
    (hP : IsWeierstrassPolynomial U' c) :
    ∃ V : Set ((Fin d → ℂ) × ℂ), IsOpen V ∧ (0 : (Fin d → ℂ) × ℂ) ∈ V ∧ V ⊆ W ∧
      V ⊆ U' ×ˢ Set.univ ∧
      ∃ q r : (Fin d → ℂ) × ℂ → ℂ,
        DifferentiableOn ℂ q V ∧ DifferentiableOn ℂ r V ∧
        (∃ b : Fin k → (Fin d → ℂ) → ℂ, (∀ ℓ, DifferentiableOn ℂ (b ℓ) (Prod.fst '' V)) ∧
          ∀ z ∈ V, r z = ∑ ℓ : Fin k, b ℓ z.1 * z.2 ^ (ℓ : ℕ)) ∧
        (∀ z ∈ V, f z = q z * weierstrassPolyFun c z + r z) ∧
        ∀ q₂ r₂ : (Fin d → ℂ) × ℂ → ℂ,
          DifferentiableOn ℂ q₂ V → DifferentiableOn ℂ r₂ V →
          (∃ b : Fin k → (Fin d → ℂ) → ℂ, (∀ ℓ, DifferentiableOn ℂ (b ℓ) (Prod.fst '' V)) ∧
            ∀ z ∈ V, r₂ z = ∑ ℓ : Fin k, b ℓ z.1 * z.2 ^ (ℓ : ℕ)) →
          (∀ z ∈ V, f z = q₂ z * weierstrassPolyFun c z + r₂ z) →
          Set.EqOn q₂ q V ∧ Set.EqOn r₂ r V := by
  obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.1 hW 0 h0W
  obtain ⟨hU'o, h0U', hc⟩ := hP
  set ρ : ℝ := δ / 2 with hρ_def
  have hρ : 0 < ρ := by positivity
  have hρδ : ρ < δ := by rw [hρ_def]; linarith
  have hcl : ∀ l, ContinuousAt (c l) 0 := fun l =>
    ((hc l).1.differentiableAt (hU'o.mem_nhds h0U')).continuousAt
  have hScont : Tendsto (fun x => ∑ l, ‖c l x‖ * ρ ^ (l : ℕ)) (𝓝 0) (𝓝 0) := by
    have := tendsto_finset_sum (s := Finset.univ) (fun l _ =>
      (((hcl l).norm).mul_const (ρ ^ (l : ℕ))))
    simpa [(hc _).2] using this
  have hev : ∀ᶠ x in 𝓝 (0 : Fin d → ℂ), x ∈ U' ∧ ∑ l, ‖c l x‖ * ρ ^ (l : ℕ) < ρ ^ k :=
    (show ∀ᶠ x in 𝓝 (0 : Fin d → ℂ), x ∈ U' from hU'o.mem_nhds h0U').and (hScont.eventually (gt_mem_nhds (pow_pos hρ k)))
  obtain ⟨ε0, hε0, hε0'⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set ε := min ε0 ρ with hε_def
  have hε : 0 < ε := lt_min hε0 hρ
  have hεx : ∀ x ∈ ball (0 : Fin d → ℂ) ε, x ∈ U' ∧ ∑ l, ‖c l x‖ * ρ ^ (l : ℕ) < ρ ^ k :=
    fun x hx => hε0' x (ball_subset_ball (min_le_left _ _) hx)
  have hxρ : ∀ x ∈ ball (0 : Fin d → ℂ) ε, ‖x‖ < ρ := fun x hx =>
    lt_of_lt_of_le (mem_ball_zero_iff.1 hx) (min_le_right _ _)
  have hinW : ∀ x ∈ ball (0 : Fin d → ℂ) ε, ∀ ζ : ℂ, ‖ζ‖ ≤ ρ → (x, ζ) ∈ ball (0 : (Fin d → ℂ) × ℂ) δ :=
    fun x hx ζ hζ => mem_ball_zero_iff.2 (norm_prod_lt ((hxρ x hx).trans hρδ)
      (lt_of_le_of_lt hζ hρδ))
  have hPne : ∀ x ∈ ball (0 : Fin d → ℂ) ε, ∀ ζ : ℂ, ρ ≤ ‖ζ‖ → weierstrassPolyFun c (x, ζ) ≠ 0 :=
    fun x hx ζ hζ => wpoly_ne_zero_of_le hk (fun l => c l x) hρ (hεx x hx).2 hζ
  set V := ball (0 : Fin d → ℂ) ε ×ˢ ball (0 : ℂ) ρ with hV_def
  have hVo : IsOpen V := isOpen_ball.prod isOpen_ball
  have hcU : ∀ l, DifferentiableOn ℂ (c l) (ball 0 ε) := fun l =>
    (hc l).1.mono (fun x hx => (hεx x hx).1)
  have hPdiff : DifferentiableOn ℂ (weierstrassPolyFun c) (ball 0 ε ×ˢ univ) :=
    wpolyFun_differentiableOn c hcU
  -- the open-ish set where the quotient f / P is holomorphic
  set O : Set ((Fin d → ℂ) × ℂ) :=
    {p | p.1 ∈ ball 0 ε ∧ p ∈ ball 0 δ ∧ weierstrassPolyFun c p ≠ 0} with hO_def
  have hK : DifferentiableOn ℂ (fun p => f p / weierstrassPolyFun c p) O := by
    refine DOn_div (hf.mono fun p (hp : p ∈ O) => hδW hp.2.1)
      (hPdiff.mono fun p (hp : p ∈ O) => ⟨hp.1, trivial⟩) fun p (hp : p ∈ O) => hp.2.2
  have hsphO : ∀ x ∈ ball (0 : Fin d → ℂ) ε, ∀ ζ ∈ sphere (0 : ℂ) ρ, (x, ζ) ∈ O := by
    intro x hx ζ hζ
    have hζn : ‖ζ‖ = ρ := by simpa using hζ
    exact ⟨hx, hinW x hx ζ hζn.le, hPne x hx ζ hζn.ge⟩
  have habsρ : |ρ| = ρ := abs_of_pos hρ
  -- the quotient q
  set F₁ : (Fin d → ℂ) × ℂ → ℂ → ℂ :=
    fun z ζ => f (z.1, ζ) / weierstrassPolyFun c (z.1, ζ) / (ζ - z.2) with hF₁
  have hF₁joint : DifferentiableOn ℂ (fun pz : ((Fin d → ℂ) × ℂ) × ℂ => F₁ pz.1 pz.2)
      (V ×ˢ sphere (0 : ℂ) ρ) := by
    have h1 : DifferentiableOn ℂ (fun pz : ((Fin d → ℂ) × ℂ) × ℂ =>
        f (pz.1.1, pz.2) / weierstrassPolyFun c (pz.1.1, pz.2)) (V ×ˢ sphere (0 : ℂ) ρ) :=
      hK.comp (f := fun pz : ((Fin d → ℂ) × ℂ) × ℂ => (pz.1.1, pz.2)) (by fun_prop)
        (fun pz hpz => hsphO _ hpz.1.1 _ hpz.2)
    have h1' : DifferentiableOn ℂ (fun pz : ((Fin d → ℂ) × ℂ) × ℂ => pz.2 - pz.1.2)
        (V ×ˢ sphere (0 : ℂ) ρ) := by fun_prop
    refine DOn_div h1 h1' fun pz hpz => ?_
    have h2 : ‖pz.1.2‖ < ρ := mem_ball_zero_iff.1 hpz.1.2
    have h3 : ‖pz.2‖ = ρ := by simpa using hpz.2
    intro h; rw [sub_eq_zero] at h; rw [h] at h3; linarith
  have hF₁sep : ∀ ζ ∈ sphere (0 : ℂ) |ρ|, DifferentiableOn ℂ (fun z => F₁ z ζ) V := by
    intro ζ hζ
    rw [habsρ] at hζ
    exact hF₁joint.comp (f := fun z => (z, ζ)) (by fun_prop) (fun z hz => ⟨hz, hζ⟩)
  set q : (Fin d → ℂ) × ℂ → ℂ := fun z => (2 * π * Complex.I)⁻¹ * ∮ ζ in C(0, ρ), F₁ z ζ with hq
  have hqd : DifferentiableOn ℂ q V := by
    refine DifferentiableOn.const_mul ?_ _
    exact LeblSCV.Shared.circleIntegral_differentiableOn_of_param hVo
      (by rw [habsρ]; exact hF₁joint.continuousOn) hF₁sep
  -- the remainder coefficients
  set F₂ : ℕ → (Fin d → ℂ) → ℂ → ℂ :=
    fun j x ζ => f (x, ζ) / weierstrassPolyFun c (x, ζ) * Tcoef (fun l => c l x) ζ j with hF₂
  have hF₂joint : ∀ j, DifferentiableOn ℂ (fun p : (Fin d → ℂ) × ℂ => F₂ j p.1 p.2)
      (ball 0 ε ×ˢ sphere (0 : ℂ) ρ) := by
    intro j
    refine (hK.mono fun p hp => hsphO _ hp.1 _ hp.2).mul ?_
    exact Tcoef_differentiableOn c (fun l => (hcU l).comp differentiableOn_fst
      (fun p hp => hp.1)) j
  set b : Fin k → (Fin d → ℂ) → ℂ :=
    fun j x => (2 * π * Complex.I)⁻¹ * ∮ ζ in C(0, ρ), F₂ j x ζ with hb
  have hbd : ∀ j, DifferentiableOn ℂ (b j) (ball 0 ε) := by
    intro j
    refine DifferentiableOn.const_mul ?_ _
    refine LeblSCV.Shared.circleIntegral_differentiableOn_of_param isOpen_ball
      (by rw [habsρ]; exact (hF₂joint j).continuousOn) fun ζ hζ => ?_
    rw [habsρ] at hζ
    exact (hF₂joint j).comp (f := fun x => (x, ζ)) (by fun_prop) (fun x hx => ⟨hx, hζ⟩)
  set r : (Fin d → ℂ) × ℂ → ℂ := fun z => ∑ j : Fin k, b j z.1 * z.2 ^ (j : ℕ) with hr
  have hrd : DifferentiableOn ℂ r V := by
    apply DifferentiableOn.fun_sum
    intro j _
    exact ((hbd j).comp differentiableOn_fst (fun p hp => hp.1)).mul (by fun_prop)
  -- the main identity
  have hmain : ∀ z ∈ V, f z = q z * weierstrassPolyFun c z + r z := by
    rintro ⟨x, w⟩ ⟨hx, hw⟩
    have hwn : ‖w‖ < ρ := mem_ball_zero_iff.1 hw
    have hd : DifferentiableOn ℂ (fun ζ => f (x, ζ)) (closedBall 0 ρ) :=
      hf.comp (f := fun ζ => (x, ζ)) (by fun_prop)
        (fun ζ hζ => hδW (hinW x hx ζ (mem_closedBall_zero_iff.1 hζ)))
    have hcauchy := hd.circleIntegral_sub_inv_smul hw
    have hcont1 : ContinuousOn (fun ζ => F₁ (x, w) ζ) (sphere (0 : ℂ) ρ) :=
      hF₁joint.continuousOn.comp (f := fun ζ => ((x, w), ζ)) (by fun_prop)
        (fun ζ hζ => ⟨⟨hx, hw⟩, hζ⟩)
    have hcont2 : ∀ j, ContinuousOn (fun ζ => F₂ j x ζ) (sphere (0 : ℂ) ρ) := fun j =>
      (hF₂joint j).continuousOn.comp (f := fun ζ => (x, ζ)) (by fun_prop) (fun ζ hζ => ⟨hx, hζ⟩)
    have heqOn : EqOn (fun ζ => (ζ - w)⁻¹ • f (x, ζ))
        (fun ζ => weierstrassPolyFun c (x, w) * F₁ (x, w) ζ +
          ∑ j : Fin k, w ^ (j : ℕ) * F₂ j x ζ) (sphere (0 : ℂ) ρ) := by
      intro ζ hζ
      have hζn : ‖ζ‖ = ρ := by simpa using hζ
      have hPζ : weierstrassPolyFun c (x, ζ) ≠ 0 := hPne x hx ζ hζn.ge
      have hζw : ζ - w ≠ 0 := by
        intro h; rw [sub_eq_zero] at h; rw [h] at hζn; linarith
      have hid := wpoly_sub_eq (fun l => c l x) ζ w
      simp only [hF₁, hF₂, smul_eq_mul]
      have hPz : weierstrassPolyFun c (x, ζ) = weierstrassPolyFun c (x, w) +
          (ζ - w) * ∑ j : Fin k, Tcoef (fun l => c l x) ζ j * w ^ (j : ℕ) := by
        simp only [weierstrassPolyFun] at hid ⊢
        linear_combination hid
      have : ∑ j : Fin k, w ^ (j : ℕ) * (f (x, ζ) / weierstrassPolyFun c (x, ζ) *
          Tcoef (fun l => c l x) ζ j) = f (x, ζ) / weierstrassPolyFun c (x, ζ) *
          ∑ j : Fin k, Tcoef (fun l => c l x) ζ j * w ^ (j : ℕ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [this]
      field_simp
      rw [hPz]
    rw [circleIntegral.integral_congr hρ.le heqOn] at hcauchy
    have hi1 : CircleIntegrable (fun ζ => weierstrassPolyFun c (x, w) * F₁ (x, w) ζ) 0 ρ :=
      (continuousOn_const.mul hcont1).circleIntegrable hρ.le
    have hi2 : ∀ j ∈ (Finset.univ : Finset (Fin k)),
        CircleIntegrable (fun ζ => w ^ (j : ℕ) * F₂ j x ζ) 0 ρ :=
      fun j _ => (continuousOn_const.mul (hcont2 j)).circleIntegrable hρ.le
    have hi3 : CircleIntegrable (fun ζ => ∑ j : Fin k, w ^ (j : ℕ) * F₂ j x ζ) 0 ρ :=
      (continuousOn_finset_sum (f := fun (j : Fin k) ζ => w ^ (j : ℕ) * F₂ j x ζ) _
        fun j _ => continuousOn_const.mul (hcont2 j)).circleIntegrable hρ.le
    rw [circleIntegral.integral_add hi1 hi3, circleIntegral.integral_const_mul,
      circleIntegral.integral_fun_sum (f := fun (j : Fin k) ζ => w ^ (j : ℕ) * F₂ j x ζ) hi2] at hcauchy
    simp only [circleIntegral.integral_const_mul] at hcauchy
    have h2pi : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have hc' : weierstrassPolyFun c (x, w) * (∮ ζ in C(0, ρ), F₁ (x, w) ζ) +
        ∑ j : Fin k, w ^ (j : ℕ) * (∮ ζ in C(0, ρ), F₂ j x ζ) =
        (2 * π * Complex.I) * f (x, w) := hcauchy
    simp only [hq, hr, hb]
    have hsum : ∑ j : Fin k, ((2 * π * Complex.I)⁻¹ * ∮ ζ in C(0, ρ), F₂ j x ζ) * w ^ (j : ℕ) =
        (2 * π * Complex.I)⁻¹ * ∑ j : Fin k, w ^ (j : ℕ) * (∮ ζ in C(0, ρ), F₂ j x ζ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have hf' : f (x, w) = (2 * π * Complex.I)⁻¹ * ((2 * π * Complex.I) * f (x, w)) := by
      field_simp
    rw [hsum, hf', ← hc']
    ring
  refine ⟨V, hVo, ⟨mem_ball_self hε, mem_ball_self hρ⟩, ?_, ?_, q, r, hqd, hrd,
    ⟨b, fun j => (hbd j).mono (fst_image_prod_subset _ _), fun z _ => rfl⟩, hmain, ?_⟩
  · rintro ⟨x, w⟩ ⟨hx, hw⟩
    exact hδW (hinW x hx w (mem_ball_zero_iff.1 hw).le)
  · rintro ⟨x, w⟩ ⟨hx, _⟩
    exact ⟨(hεx x hx).1, trivial⟩
  · -- uniqueness
    rintro q₂ r₂ hq₂ hr₂ ⟨b₂, _, hr₂eq⟩ hf₂
    have key : ∀ x ∈ ball (0 : Fin d → ℂ) ε,
        (∀ w ∈ ball (0 : ℂ) ρ, r₂ (x, w) = r (x, w)) ∧ ∀ w ∈ ball (0 : ℂ) ρ, q₂ (x, w) = q (x, w) := by
      intro x hx
      set Pp := wpolyPoly (fun l => c l x)
      set R : ℂ[X] := ∑ j : Fin k, C (b j x - b₂ j x) * X ^ (j : ℕ)
      set Q : ℂ → ℂ := fun w => q₂ (x, w) - q (x, w)
      have hQc : ContinuousOn Q (ball 0 ρ) :=
        ((hq₂.sub hqd).continuousOn).comp (by fun_prop) (fun w hw => ⟨hx, hw⟩)
      have hRe : ∀ w ∈ ball (0 : ℂ) ρ, R.eval w = Q w * Pp.eval w := by
        intro w hw
        have e1 := hmain (x, w) ⟨hx, hw⟩
        have e2 := hf₂ (x, w) ⟨hx, hw⟩
        have e3 := hr₂eq (x, w) ⟨hx, hw⟩
        simp only [R, Q, Pp, wpolyPoly_eval, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]
        simp only [weierstrassPolyFun] at e1 e2
        simp only [hr] at e1
        rw [e3] at e2
        have : ∑ j : Fin k, (b j x - b₂ j x) * w ^ (j : ℕ) =
            ∑ j : Fin k, b j x * w ^ (j : ℕ) - ∑ j : Fin k, b₂ j x * w ^ (j : ℕ) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [this]
        linear_combination e2 - e1
      have hroots : ∀ α, Pp.IsRoot α → α ∈ ball (0 : ℂ) ρ := by
        intro α hα
        rw [IsRoot.def, wpolyPoly_eval] at hα
        by_contra h
        rw [mem_ball_zero_iff, not_lt] at h
        exact wpoly_ne_zero_of_le hk (fun l => c l x) hρ (hεx x hx).2 h hα
      have hR0 : R = 0 := by
        refine LeblSCV.Shared.poly_eq_zero_of_eq_mul_of_roots_mem Pp R Q 0 ρ (wpolyPoly_monic _)
          hroots ?_ hQc hRe
        rw [degree_eq_natDegree (wpolyPoly_monic _).ne_zero, wpolyPoly_natDegree]
        exact degree_sum_fin_lt _
      have hrr : ∀ w ∈ ball (0 : ℂ) ρ, r₂ (x, w) = r (x, w) := by
        intro w hw
        have := congrArg (eval w) hR0
        simp only [R, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, eval_zero] at this
        rw [hr₂eq (x, w) ⟨hx, hw⟩]
        simp only [hr]
        rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
        rw [← neg_eq_zero, ← this, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      refine ⟨hrr, fun w hw => ?_⟩
      have hQP : ∀ v ∈ ball (0 : ℂ) ρ, Q v * Pp.eval v = 0 := by
        intro v hv
        rw [← hRe v hv, hR0, eval_zero]
      have hQ0 : Q w = 0 := by
        have hU : ball (0 : ℂ) ρ ∈ 𝓝 w := isOpen_ball.mem_nhds hw
        by_cases hPw : Pp.eval w = 0
        · have := eq_of_eventuallyEq_nhdsNE (f := Q) (g := fun _ => 0)
            (hQc.continuousAt hU) continuousAt_const ?_
          · exact this
          filter_upwards [poly_eventually_ne Pp (wpolyPoly_monic _).ne_zero w,
            nhdsWithin_le_nhds hU] with v hv hvU
          exact (mul_eq_zero.1 (hQP v hvU)).resolve_right hv
        · exact (mul_eq_zero.1 (hQP w hw)).resolve_right hPw
      simp only [Q] at hQ0
      exact sub_eq_zero.1 hQ0
    constructor
    · rintro ⟨x, w⟩ ⟨hx, hw⟩; exact (key x hx).2 w hw
    · rintro ⟨x, w⟩ ⟨hx, hw⟩; exact (key x hx).1 w hw


end DivAux

open LeblSCV.Germs in
theorem solution {d k : ℕ} (hk : 1 ≤ k) (W : Set ((Fin d → ℂ) × ℂ))
    (hW : IsOpen W) (h0W : (0 : (Fin d → ℂ) × ℂ) ∈ W) (f : (Fin d → ℂ) × ℂ → ℂ)
    (hf : DifferentiableOn ℂ f W) (U' : Set (Fin d → ℂ)) (c : Fin k → (Fin d → ℂ) → ℂ)
    (hP : IsWeierstrassPolynomial U' c) :
    ∃ V : Set ((Fin d → ℂ) × ℂ), IsOpen V ∧ (0 : (Fin d → ℂ) × ℂ) ∈ V ∧ V ⊆ W ∧
      V ⊆ U' ×ˢ Set.univ ∧
      ∃ q r : (Fin d → ℂ) × ℂ → ℂ,
        DifferentiableOn ℂ q V ∧ DifferentiableOn ℂ r V ∧
        (∃ b : Fin k → (Fin d → ℂ) → ℂ, (∀ ℓ, DifferentiableOn ℂ (b ℓ) (Prod.fst '' V)) ∧
          ∀ z ∈ V, r z = ∑ ℓ : Fin k, b ℓ z.1 * z.2 ^ (ℓ : ℕ)) ∧
        (∀ z ∈ V, f z = q z * weierstrassPolyFun c z + r z) ∧
        ∀ q₂ r₂ : (Fin d → ℂ) × ℂ → ℂ,
          DifferentiableOn ℂ q₂ V → DifferentiableOn ℂ r₂ V →
          (∃ b : Fin k → (Fin d → ℂ) → ℂ, (∀ ℓ, DifferentiableOn ℂ (b ℓ) (Prod.fst '' V)) ∧
            ∀ z ∈ V, r₂ z = ∑ ℓ : Fin k, b ℓ z.1 * z.2 ^ (ℓ : ℕ)) →
          (∀ z ∈ V, f z = q₂ z * weierstrassPolyFun c z + r₂ z) →
          Set.EqOn q₂ q V ∧ Set.EqOn r₂ r V :=
  DivAux.weierstrass_division hk W hW h0W f hf U' c hP
