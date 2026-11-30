-- Prove2me | solution 1 for MonoIncExtrap.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T10:05:07.175026+00:00
-- url     : https://prove2.me/submissions/98bdfd4e-b5d8-4550-b14f-56f2e81ac0f6

import Definitions.hex_df.hex_3a.Def_MonoIncExtrap_Algorithm1

open InnerProductSpace ThreeOpSplitting.Convergence MonoIncExtrap MonoIncExtrap.Alg1

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private theorem step_bounds {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {z : E n}
    (h : Standing B I z) {x γ N k} (hx : IsPrefix I x γ N k) :
    ∀ i ≤ k, 0 < γ i ∧ γ i ≤ I.γ0 := by
  intro i
  induction i with
  | zero => simp [hx.γ_zero, h.γ0_pos]
  | succ i ih =>
    intro hi
    have hp := (ih (by omega)).1
    rw [hx.γ_succ i (by omega), Input.step]
    have hm := lt_min h.γ0_pos (mul_pos (inv_pos.mpr h.δ_pos) hp)
    exact ⟨mul_pos hm (pow_pos h.δ_pos _),
      (mul_le_of_le_one_right hm.le (pow_le_one₀ h.δ_pos.le h.δ_lt_one.le)).trans (min_le_left ..)⟩

private theorem eta_bound {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {z : E n}
    (h : Standing B I z) : I.η < 1 / 3 := by
  have hν := h.ν_le
  have hp : 0 < 1 + I.ν := by linarith [h.ν_pos]
  have hη := (lt_div_iff₀ hp).mp h.η_lt
  by_contra! hn
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) hp.le]

theorem solution {n : ℕ}
    {B : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    {I : Alg1.Input (EuclideanSpace ℝ (Fin n))} {xstar : EuclideanSpace ℝ (Fin n)}
    (hI : Alg1.Standing B I xstar)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {γ : ℕ → ℝ} {n' : ℕ → ℕ} {s : ℕ}
    (hx : Alg1.IsPrefix I x γ n' s)
    {LS : ℝ} (hLS : 0 < LS)
    (hLip : IsLipschitzOn I.F (Alg1.setS B xstar (I.r0 xstar) I.ν) LS)
    (hs : x s ∈ Alg1.setS B xstar (I.r0 xstar) I.ν)
    (hs' : x (s + 1) ∈ Alg1.setS B xstar (I.r0 xstar) I.ν)
    {g : ℝ} (hg : 0 < g) (hg' : g ≤ I.γ0) :
    I.trial (x s) (x (s + 1)) (γ s) g ∈ Alg1.setShat B xstar (I.r0 xstar) I.ν I.γ0 LS := by
  let R := I.r0 xstar / Real.sqrt (1 - 2 * I.ν^2)
  let a := I.alpha (γ s) g
  let b := g * I.beta (γ s) g
  let u := x (s+1) + a • (x (s+1)-x s) -
    g • (I.F (x (s+1)) + I.beta (γ s) g • (I.F (x (s+1))-I.F (x s)))
  let y := I.J g u
  let d := x (s+1)-xstar + a • (x (s+1)-x s) -
    g • (I.F (x (s+1))-I.F xstar) - b • (I.F (x (s+1))-I.F (x s))
  have hb : g⁻¹ • (u-y) ∈ B y := hI.resolvent g hg u
  obtain ⟨c,hc,hsol⟩ := hI.solution
  have hc' : c = -I.F xstar := by linear_combination (norm := abel) -hsol
  have hmono := hI.assumption.maximal.1 y xstar _ _ hb hc
  rw [hc'] at hmono
  have heq : g • (g⁻¹ • (u-y) - -I.F xstar) = d - (y-xstar) := by
    dsimp only [u,d,a,b]
    match_scalars <;> field_simp <;> ring
  have hm := mul_nonneg hg.le hmono
  rw [← real_inner_smul_right, heq, inner_sub_right, real_inner_self_eq_norm_sq] at hm
  have hdist : ‖y-xstar‖ ≤ ‖d‖ := by
    have hi := real_inner_le_norm (y-xstar) d
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (lt_of_le_of_lt (norm_nonneg d) h)]
  have hp := step_bounds hI hx s le_rfl
  have he : 0 < 1-I.η := by linarith [eta_bound hI]
  let f := 1 + 2 * I.μ * γ s / (1-I.η)
  have hf : 1 ≤ f := by dsimp [f]; have := hI.μ_pos; have := hp.1; linarith [show 0 ≤ 2*I.μ*γ s/(1-I.η) by positivity]
  have hf' : 0 < f := by linarith
  have bval : b = γ s / f := by dsimp only [b, Input.beta, f]; field_simp [hg.ne']
  have aval : a = I.η / f := by
    change I.η * g * I.beta (γ s) g / γ s = _
    rw [mul_assoc, ← show b = g * I.beta (γ s) g from rfl, bval]
    field_simp [hp.1.ne']
  have ba : 0 ≤ b := bval ▸ (div_nonneg hp.1.le hf'.le)
  have aa : 0 ≤ a := aval ▸ (div_nonneg hI.η_nonneg hf'.le)
  have bl : b ≤ I.γ0 := bval ▸ ((div_le_self hp.1.le hf).trans hp.2)
  have al : a ≤ 1/3 := aval ▸ ((div_le_self hI.η_nonneg hf).trans (eta_bound hI).le)
  have hxc : ‖x (s+1)-xstar‖ ≤ R := hs'.2
  have hxp : ‖x s-xstar‖ ≤ R := hs.2
  have hzS : xstar ∈ setS B xstar (I.r0 xstar) I.ν := by
    refine ⟨⟨c,hc⟩, ?_⟩
    simpa using (norm_nonneg (x (s+1)-xstar)).trans hxc
  have hdiff : ‖x (s+1)-x s‖ ≤ 2*R := by
    have := norm_sub_le_norm_sub_add_norm_sub (x (s+1)) xstar (x s)
    rw [norm_sub_rev xstar (x s)] at this
    linarith
  have f1 := (hLip _ hs' _ hzS).trans (mul_le_mul_of_nonneg_left hxc hLS.le)
  have f2 := (hLip _ hs' _ hs).trans (mul_le_mul_of_nonneg_left hdiff hLS.le)
  have hd : ‖d‖ ≤ R + (1/3) * (2*R) + I.γ0 * (LS*R) + I.γ0 * (LS*(2*R)) := by
    dsimp only [d]
    calc
      _ ≤ ((‖x (s+1)-xstar‖ + ‖a • (x (s+1)-x s)‖) + ‖g • (I.F (x (s+1))-I.F xstar)‖)
          + ‖b • (I.F (x (s+1))-I.F (x s))‖ := by
            grw [norm_sub_le, norm_sub_le, norm_add_le]
      _ ≤ _ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg aa, abs_of_nonneg ba, abs_of_pos hg]
        gcongr <;> exact hI.γ0_pos.le
  refine ⟨⟨_,hb⟩, hdist.trans (hd.trans ?_)⟩
  change _ ≤ (5 + 9*I.γ0*LS) * I.r0 xstar / (3 * Real.sqrt (1-2*I.ν^2))
  dsimp [R]
  rw [div_mul_eq_div_div]
  ring_nf
  <;> simp [mul_comm, mul_left_comm]
