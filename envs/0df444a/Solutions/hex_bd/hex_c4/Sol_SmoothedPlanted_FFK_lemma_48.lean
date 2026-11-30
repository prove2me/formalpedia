-- Prove2me | solution 1 for SmoothedPlanted.FFK.lemma_48
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-30T03:09:23.090136+00:00
-- url     : https://prove2.me/submissions/b7df77ef-8c11-4965-8efc-cca344f551ca

import Definitions.hex_a1.hex_65.Def_SmoothedPlanted_FFK_Reweighted

open scoped BigOperators
open MeasureTheory ProbabilityTheory

noncomputable section

open SmoothedPlanted.FFK

lemma allows_symm' {V : Type} [LinearOrder V] {q : ℕ} (Y : CSP V q) (i j : V) (a b : Fin q) :
    allows Y i j a b = allows Y j i b a := by
  unfold allows
  rcases lt_trichotomy i j with h | rfl | h
  · rw [dif_pos h, dif_neg (not_lt.mpr h.le), dif_pos h]
  · simp
  · rw [dif_neg (not_lt.mpr h.le), dif_pos h, dif_pos h]

lemma rho_symm {q : ℕ} (D : PMF (Relation q)) (a b : Fin q) : rho D a b = rho D b a := by
  unfold rho
  congr 3
  ext r; simp [r.2 a b]

lemma key {m q : ℕ} (D : Pair (Fin m) → PMF (Relation q)) (Pi : Matrix (Fin q) (Fin q) ℝ)
    (hD : Dominates D Pi) (x y : Fin m × Fin q) (hxy : x.1 ≠ y.1) :
    ∃ e : Pair (Fin m), ∃ a b : Fin q,
      (∀ Y : CSP (Fin m) q, adjacency (incompatibilityPrime Y) x y =
        if (Y e).val a b = false then 1 else 0) ∧
      rhoMatrix D x y = rho (D e) a b ∧ Pi x.2 y.2 ≤ rho (D e) a b := by
  classical
  have hA : ∀ Y : CSP (Fin m) q, adjacency (incompatibilityPrime Y) x y =
      if allows Y x.1 y.1 x.2 y.2 = false then 1 else 0 := by
    intro Y
    unfold adjacency incompatibilityPrime
    have hne : x ≠ y := fun h => hxy (congrArg Prod.fst h)
    have : (SimpleGraph.fromRel (fun x y : Fin m × Fin q =>
        x.1 ≠ y.1 ∧ allows Y x.1 y.1 x.2 y.2 = false)).Adj x y ↔ allows Y x.1 y.1 x.2 y.2 = false := by
      rw [SimpleGraph.fromRel_adj]
      constructor
      · rintro ⟨_, h | h⟩
        · exact h.2
        · rw [allows_symm']; exact h.2
      · intro h; exact ⟨hne, Or.inl ⟨hxy, h⟩⟩
    by_cases h : allows Y x.1 y.1 x.2 y.2 = false
    · rw [if_pos (this.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (this.mp h')), if_neg h]
  rcases lt_or_gt_of_ne hxy with h | h
  · refine ⟨⟨(x.1, y.1), h⟩, x.2, y.2, ?_, ?_, hD _ _ _⟩
    · intro Y; rw [hA]; unfold allows; rw [dif_pos h]
    · unfold rhoMatrix; rw [dif_pos h]
  · refine ⟨⟨(y.1, x.1), h⟩, y.2, x.2, ?_, ?_, ?_⟩
    · intro Y; rw [hA]; unfold allows; rw [dif_neg (not_lt.mpr h.le), dif_pos h]
    · unfold rhoMatrix; rw [dif_neg (not_lt.mpr h.le), dif_pos h]
    · rw [rho_symm]; exact hD _ _ _

lemma rho_nonneg {q : ℕ} (D : PMF (Relation q)) (a b : Fin q) : 0 ≤ rho D a b := ENNReal.toReal_nonneg

lemma rho_le_one {q : ℕ} (D : PMF (Relation q)) (a b : Fin q) : rho D a b ≤ 1 := by
  rw [show rho D a b = D.toMeasure.real {r | r.val a b = false} from by
    unfold rho; rw [measureReal_def, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete]]
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

lemma pmf_int {q : ℕ} (D : PMF (Relation q)) (a b : Fin q) (u v : ℝ) :
    ∫ r, (if r.val a b = false then u else v) ∂D.toMeasure = u * rho D a b + v * (1 - rho D a b) := by
  classical
  set E : Set (Relation q) := {r | r.val a b = false}
  have hE : MeasurableSet E := trivial
  have hρ : D.toMeasure.real E = rho D a b := by
    unfold rho; rw [measureReal_def, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hE]
  have : (fun r : Relation q => if r.val a b = false then u else v) = E.piecewise (fun _ => u) (fun _ => v) := by
    ext r; simp [E, Set.piecewise]
  rw [this, integral_piecewise hE (integrableOn_const) (integrableOn_const),
    setIntegral_const, setIntegral_const, probReal_compl_eq_one_sub hE, hρ]
  simp [smul_eq_mul]; ring

lemma transfer {m q : ℕ} (D : Pair (Fin m) → PMF (Relation q)) (e : Pair (Fin m)) (F : Relation q → ℝ) :
    ∫ Y, F (Y e) ∂outsideLaw D = ∫ r, F r ∂(D e).toMeasure := by
  have hmp := measurePreserving_eval (fun e => (D e).toMeasure) e
  unfold outsideLaw
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable]
  exact (measurable_from_top (f := F)).aestronglyMeasurable

theorem solution {m q : ℕ} (D : Pair (Fin m) → PMF (Relation q))
    (Pi : Matrix (Fin q) (Fin q) ℝ)
    (hbox : ∀ a b, 0 ≤ Pi a b ∧ Pi a b ≤ 1) (hD : Dominates D Pi) :
    (∀ Y : CSP (Fin m) q, (∀ e, Y e ∈ (D e).support) →
      adjacency (incompatibilityPrime Y) = biasedMatrix Pi + reweightedQ D Pi Y + reweightedP D Pi Y) ∧
    (∀ (Y : CSP (Fin m) q) x y, 0 ≤ reweightedP D Pi Y x y) ∧
    (∀ x y : Fin m × Fin q, ∫ Y, reweightedQ D Pi Y x y ∂outsideLaw D = 0) ∧
    (∀ (Y : CSP (Fin m) q) (i j : Fin m) (a b : Fin q), i ≠ j →
      |reweightedQ D Pi Y (i,a) (j,b)| ≤ 1) ∧
    (∀ (i j : Fin m) (a b : Fin q), i ≠ j →
      variance (fun Y => reweightedQ D Pi Y (i,a) (j,b)) (outsideLaw D) ≤ Pi a b) := by
  classical
  -- zero-diagonal adjacency
  have hA0 : ∀ (Y : CSP (Fin m) q) (x y : Fin m × Fin q), x.1 = y.1 →
      adjacency (incompatibilityPrime Y) x y = 0 := by
    intro Y x y h
    unfold adjacency incompatibilityPrime
    rw [if_neg]
    rw [SimpleGraph.fromRel_adj]
    rintro ⟨_, h' | h'⟩
    · exact h'.1 h
    · exact h'.1 h.symm
  -- formula for Q in the generic case
  have hQ : ∀ (Y : CSP (Fin m) q) (x y : Fin m × Fin q), reweightedQ D Pi Y x y =
      if x.1 ≠ y.1 ∧ 0 < rhoMatrix D x y then
        Pi x.2 y.2 * (adjacency (incompatibilityPrime Y) x y / rhoMatrix D x y - 1) else 0 := by
    intro Y x y; unfold reweightedQ; rfl
  have hP : ∀ (Y : CSP (Fin m) q) (x y : Fin m × Fin q), reweightedP D Pi Y x y =
      if x.1 ≠ y.1 ∧ 0 < rhoMatrix D x y then
        adjacency (incompatibilityPrime Y) x y * (1 - Pi x.2 y.2 / rhoMatrix D x y) else 0 := by
    intro Y x y; unfold reweightedP; rfl
  -- generic integral of Q
  have hint : ∀ x y : Fin m × Fin q, ∫ Y, reweightedQ D Pi Y x y ∂outsideLaw D = 0 := by
    intro x y
    by_cases hc : x.1 ≠ y.1 ∧ 0 < rhoMatrix D x y
    · obtain ⟨e, a, b, hA, hρ, _⟩ := key D Pi hD x y hc.1
      obtain ⟨p, hpp⟩ : ∃ p, Pi x.2 y.2 = p := ⟨_, rfl⟩
      obtain ⟨F, hF⟩ : ∃ F : Relation q → ℝ, F = fun r => if r.val a b = false then p * (1 / rho (D e) a b - 1)
            else p * (0 / rho (D e) a b - 1) := ⟨_, rfl⟩
      have : (fun Y : CSP (Fin m) q => reweightedQ D Pi Y x y) = fun Y => F (Y e) := by
        ext Y; rw [hQ, if_pos hc, hA, hρ, hpp, hF]; dsimp only; split_ifs <;> rfl
      rw [this, transfer D e F, hF, pmf_int]
      rw [hρ] at hc
      have := hc.2.ne'
      field_simp; ring
    · simp only [hQ, if_neg hc, integral_zero]
  refine ⟨?_, ?_, hint, ?_, ?_⟩
  · intro Y hY
    ext x y
    simp only [Matrix.add_apply, biasedMatrix, hQ, hP]
    by_cases h1 : x.1 = y.1
    · simp [h1, hA0 Y x y h1]
    · obtain ⟨e, a, b, hA, hρ, hp⟩ := key D Pi hD x y h1
      rw [if_neg h1, hA, hρ]
      by_cases h2 : 0 < rho (D e) a b
      · simp only [ne_eq, h1, not_false_eq_true, h2, and_self, if_true]
        have := h2.ne'
        split_ifs <;> field_simp <;> ring
      · have h0 : rho (D e) a b = 0 := le_antisymm (not_lt.mp h2) (rho_nonneg _ _ _)
        simp only [h2, and_false, if_false, add_zero]
        have hp0 : Pi x.2 y.2 = 0 := le_antisymm (h0 ▸ hp) (hbox _ _).1
        rw [hp0]
        -- Y e is in the support, so r a b = true
        have hsupp := hY e
        rw [PMF.mem_support_iff] at hsupp
        by_contra hne
        have hf : (Y e).val a b = false := by
          by_contra hf; simp [hf] at hne
        apply hsupp
        have : D e (Y e) ≤ (D e).toOuterMeasure {r | r.val a b = false} := by
          rw [PMF.toOuterMeasure_apply]
          refine le_trans ?_ (ENNReal.le_tsum (Y e))
          simp [Set.indicator, hf]
        unfold rho at h0
        rw [ENNReal.toReal_eq_zero_iff] at h0
        rcases h0 with h0 | h0
        · exact le_antisymm (h0 ▸ this) (by simp)
        · exact absurd h0 (by rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete]; exact measure_ne_top _ _)
  · intro Y x y
    rw [hP]
    split_ifs with hc
    · obtain ⟨e, a, b, hA, hρ, hp⟩ := key D Pi hD x y hc.1
      rw [hA]
      have hρ' : 0 < rhoMatrix D x y := hc.2
      have : Pi x.2 y.2 / rhoMatrix D x y ≤ 1 := by
        rw [div_le_one hρ']; rw [hρ]; exact hp
      split_ifs <;> nlinarith
    · exact le_refl 0
  · intro Y i j a b hij
    rw [hQ]
    split_ifs with hc
    · obtain ⟨e, a', b', hA, hρ, hp⟩ := key D Pi hD (i, a) (j, b) hc.1
      rw [hA]
      have hρ' : 0 < rhoMatrix D (i, a) (j, b) := hc.2
      have hr1 : rhoMatrix D (i,a) (j,b) ≤ 1 := hρ ▸ rho_le_one _ _ _
      have hpb := hbox a b
      have hpr : Pi a b ≤ rhoMatrix D (i,a) (j,b) := hρ ▸ hp
      simp only at hpr ⊢
      rw [abs_le]
      split_ifs
      · have e1 : Pi a b * (1 / rhoMatrix D (i, a) (j, b) - 1) = Pi a b / rhoMatrix D (i,a) (j,b) - Pi a b := by
          field_simp
        rw [e1]
        have : Pi a b / rhoMatrix D (i,a) (j,b) ≤ 1 := by rw [div_le_one hρ']; exact hpr
        have : 0 ≤ Pi a b / rhoMatrix D (i,a) (j,b) := div_nonneg hpb.1 hρ'.le
        constructor <;> linarith
      · simp; constructor <;> linarith
    · simp
  · intro i j a b hij
    set x : Fin m × Fin q := (i, a); set y : Fin m × Fin q := (j, b)
    by_cases hc : x.1 ≠ y.1 ∧ 0 < rhoMatrix D x y
    · obtain ⟨e, a', b', hA, hρ, hp⟩ := key D Pi hD x y hc.1
      have hρ' : 0 < rho (D e) a' b' := hρ ▸ hc.2
      have hr1 := rho_le_one (D e) a' b'
      set ρ := rho (D e) a' b'
      have hpb := hbox a b
      have hpr : Pi a b ≤ ρ := hp
      obtain ⟨p, hpp⟩ : ∃ p, Pi a b = p := ⟨_, rfl⟩
      rw [hpp] at hpb hpr ⊢
      obtain ⟨F, hF⟩ : ∃ F : Relation q → ℝ, F = fun r => if r.val a' b' = false then p * (1 / ρ - 1)
            else p * (0 / ρ - 1) := ⟨_, rfl⟩
      have hfun : (fun Y : CSP (Fin m) q => reweightedQ D Pi Y x y) = fun Y => F (Y e) := by
        ext Y; rw [hQ, if_pos hc, hA, hρ, show x.2 = a from rfl, show y.2 = b from rfl, hpp, hF]
        dsimp only; split_ifs <;> rfl
      have hmeas : AEMeasurable (fun Y => reweightedQ D Pi Y x y) (outsideLaw D) := by
        rw [hfun]
        exact ((measurable_of_countable F).comp (measurable_pi_apply e)).aemeasurable
      rw [variance_eq_integral hmeas, hint x y]
      have hfun' : ∀ Y, reweightedQ D Pi Y x y = F (Y e) := fun Y => congrFun hfun Y
      simp only [hfun']
      obtain ⟨G, hG⟩ : ∃ G : Relation q → ℝ, G = fun r => if r.val a' b' = false then (p * (1 / ρ - 1)) ^ 2
            else (p * (0 / ρ - 1)) ^ 2 := ⟨_, rfl⟩
      have : (fun Y : CSP (Fin m) q => (F (Y e) - 0) ^ 2) = fun Y => G (Y e) := by
        ext Y; rw [hF, hG]; dsimp only; split_ifs <;> simp
      rw [this, transfer D e G, hG, pmf_int, show rho (D e) a' b' = ρ from rfl]
      set t := p / ρ with ht
      have hpt : p = t * ρ := by rw [ht]; field_simp
      have t1 : t ≤ 1 := by rw [ht, div_le_one hρ']; exact hpr
      have t0 : 0 ≤ t := div_nonneg hpb.1 hρ'.le
      rw [hpt]
      have e1 : t * ρ * (1 / ρ - 1) = t * (1 - ρ) := by field_simp
      rw [e1]
      simp only [zero_div, zero_sub, mul_neg, mul_one, neg_sq]
      have h1 : 0 ≤ 1 - ρ := by linarith
      nlinarith [mul_nonneg t0 h1, mul_nonneg (mul_nonneg t0 h1) hρ'.le, mul_nonneg t0 hρ'.le]
    · have : (fun Y : CSP (Fin m) q => reweightedQ D Pi Y x y) = fun _ => 0 := by
        ext Y; rw [hQ, if_neg hc]
      rw [this, show (fun _ : CSP (Fin m) q => (0:ℝ)) = (0 : CSP (Fin m) q → ℝ) from rfl,
        ProbabilityTheory.variance_zero]
      exact (hbox a b).1
