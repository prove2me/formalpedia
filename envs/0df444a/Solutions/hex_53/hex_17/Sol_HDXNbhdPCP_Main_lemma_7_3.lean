-- Prove2me | solution 1 for HDXNbhdPCP.Main.lemma_7_3
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:39:21.95979+00:00
-- url     : https://prove2.me/submissions/063d73fa-3ffc-49d3-a086-8c5fa186a0f9

import Mathlib
import Definitions.hex_94.hex_98.Def_HDXNbhdPCP_Main_Complex

open HDXNbhdPCP.Main Classical

namespace L73

lemma sum_map {α β : Type} (D : FinDist α) (k : α → β) (φ : β → ℝ) :
    ∑ b ∈ (D.map k).supp, (D.map k).w b * φ b = ∑ a ∈ D.supp, D.w a * φ (k a) := by
  simp only [FinDist.map]
  rw [← Finset.sum_fiberwise_of_maps_to (g := k) (t := D.supp.image k)
    (fun a ha => Finset.mem_image_of_mem k ha)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [(Finset.mem_filter.1 ha).2]

lemma sum_map_filter {α β : Type} (D : FinDist α) (k : α → β) (P : β → Prop) (φ : β → ℝ) :
    ∑ b ∈ (D.map k).supp.filter P, (D.map k).w b * φ b =
      ∑ a ∈ D.supp.filter (fun a => P (k a)), D.w a * φ (k a) := by
  rw [Finset.sum_filter, Finset.sum_filter]
  have := sum_map D k (fun b => if P b then φ b else 0)
  simp only [mul_ite, mul_zero] at this ⊢
  exact this

lemma prob_map {α β : Type} (D : FinDist α) (k : α → β) (P : β → Prop) :
    (D.map k).prob P = ∑ a ∈ D.supp.filter (fun a => P (k a)), D.w a := by
  have := sum_map_filter D k P (fun _ => 1)
  simp only [mul_one] at this
  exact this

lemma cheb (μ t W : ℝ) (hμ : 0 < μ) (hW : 0 < W) (h : t + μ < μ / 2) :
    W ≤ W * (4 / μ ^ 2 * t ^ 2) := by
  have hg2 : μ ^ 2 / 4 ≤ t ^ 2 := by nlinarith
  have : 1 ≤ 4 / μ ^ 2 * t ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
  nlinarith

lemma fin_alg (μ K q : ℝ) (hμ : 0 < μ) (hq : 0 < q) :
    4 / μ ^ 2 * (K / q * μ) = 4 * K / (q * μ) := by
  field_simp

lemma cond_prob_eq {α : Type} (D : FinDist α) (E P : α → Prop) :
    (D.cond E).prob P = (∑ a ∈ D.supp.filter E, D.w a * (if P a then 1 else 0)) / D.prob E := by
  simp only [FinDist.prob, FinDist.cond]
  rw [← Finset.sum_div, Finset.sum_filter (s := D.supp.filter E)]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

lemma cond_prob_eq' {α : Type} (D : FinDist α) (E P : α → Prop) (c : α → ℝ)
    (hc : ∀ a, P a → c a = 1) (hc' : ∀ a, ¬ P a → c a = 0) :
    (D.cond E).prob P = (∑ a ∈ D.supp.filter E, D.w a * c a) / D.prob E := by
  rw [cond_prob_eq]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : P a
  · rw [if_pos h, hc a h]
  · rw [if_neg h, hc' a h]

lemma filt_le {α : Type} (S : Finset α) (Q : α → Prop) [DecidablePred Q] (w φ : α → ℝ)
    (h1 : ∀ x ∈ S, Q x → w x ≤ φ x) (h2 : ∀ x ∈ S, 0 ≤ φ x) :
    ∑ x ∈ S.filter Q, w x ≤ ∑ x ∈ S, φ x := by
  calc ∑ x ∈ S.filter Q, w x ≤ ∑ x ∈ S.filter Q, φ x :=
        Finset.sum_le_sum fun x hx => h1 x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2
    _ ≤ ∑ x ∈ S, φ x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun x hx _ => h2 x hx

lemma map_w {α β : Type} (D : FinDist α) (k : α → β) (b : β) :
    (D.map k).w b = ∑ a ∈ D.supp.filter (fun a => k a = b), D.w a := rfl

lemma L1 {α β : Type} (S : Finset α) (w : α → ℝ) (hw : ∀ a ∈ S, 0 < w a) (k : α → β)
    (ψ : α → ℝ) (θ : β → ℝ) :
    ∑ a ∈ S, w a * ((∑ x ∈ S.filter (fun x => k x = k a), w x * ψ x) /
        (∑ x ∈ S.filter (fun x => k x = k a), w x) * θ (k a)) =
      ∑ a ∈ S, w a * (ψ a * θ (k a)) := by
  have hm : ∀ a ∈ S, k a ∈ S.image k := fun a ha => Finset.mem_image_of_mem k ha
  rw [← Finset.sum_fiberwise_of_maps_to hm, ← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_congr rfl fun b hb => ?_
  obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.1 hb
  have hpos : 0 < ∑ x ∈ S.filter (fun x => k x = k a0), w x :=
    Finset.sum_pos (fun x hx => hw x (Finset.mem_filter.1 hx).1) ⟨a0, by simp [ha0]⟩
  calc ∑ a ∈ S.filter (fun a => k a = k a0), w a * ((∑ x ∈ S.filter (fun x => k x = k a), w x * ψ x) /
        (∑ x ∈ S.filter (fun x => k x = k a), w x) * θ (k a))
      = ∑ a ∈ S.filter (fun a => k a = k a0), w a * ((∑ x ∈ S.filter (fun x => k x = k a0), w x * ψ x) /
        (∑ x ∈ S.filter (fun x => k x = k a0), w x) * θ (k a0)) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [(Finset.mem_filter.1 ha).2]
    _ = (∑ x ∈ S.filter (fun x => k x = k a0), w x * ψ x) * θ (k a0) := by
        rw [← Finset.sum_mul]; field_simp
    _ = _ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [(Finset.mem_filter.1 ha).2]; ring


end L73

open L73

theorem solution :
    ∀ K₀ : ℝ, 0 < K₀ → ∃ K₁ : ℝ, 0 < K₁ ∧
    ∀ q : ℝ, 0 < q →
    ∀ (V : Fin 4 → Type) (X : ColoredComplex (Fin 4) V), FinDist.IsProb X →
      (X.setPairGraph {0} {1, 2}).IsExpander (K₀ * q ^ (-(1 / 2 : ℝ))) →
      FinDist.Same (X.pairGraph 1 2) (FinDist.uniform (X.pairGraph 1 2).supp) →
      ∀ F : Finset (V 1 × V 2), F ⊆ (X.pairGraph 1 2).supp → 0 < F.card →
        (FinDist.map X (fun x => x 0)).prob (fun s =>
            (FinDist.cond X (fun x => x 0 = s)).prob (fun x => (x 1, x 2) ∈ F) <
              ((F.card : ℝ) / (X.pairGraph 1 2).supp.card) / 2) ≤
          K₁ / (q * ((F.card : ℝ) / (X.pairGraph 1 2).supp.card)) := by
  intro K₀ hK₀
  refine ⟨4 * K₀ ^ 2, by positivity, ?_⟩
  intro q hq V X hX hexp hunif F hFsub hFpos
  set S := X.supp with hS
  set w := X.w with hw
  have hwpos : ∀ a ∈ S, 0 < w a := hX.1
  set E := (X.pairGraph 1 2).supp with hE
  have hEpos : (0 : ℝ) < E.card := by
    have := Finset.card_le_card hFsub; exact_mod_cast (lt_of_lt_of_le hFpos this)
  set μ : ℝ := (F.card : ℝ) / E.card with hμdef
  have hμpos : 0 < μ := div_pos (by exact_mod_cast hFpos) hEpos
  set ind : ((i : Fin 4) → V i) → ℝ := fun x => if (x 1, x 2) ∈ F then 1 else 0 with hind
  have hμ : ∑ x ∈ S, w x * ind x = μ := by
    have h1 := sum_map X (fun x => (x 1, x 2)) (fun e => if e ∈ F then (1:ℝ) else 0)
    have h2 : ∑ b ∈ (X.map (fun x => (x 1, x 2))).supp,
        (X.map (fun x => (x 1, x 2))).w b * (if b ∈ F then (1:ℝ) else 0) =
        ∑ b ∈ E, (1 / (E.card : ℝ)) * (if b ∈ F then (1:ℝ) else 0) := by
      refine Finset.sum_congr rfl fun b hb => ?_
      have := hunif.2 b hb
      exact congrArg (· * (if b ∈ F then (1:ℝ) else 0)) this
    rw [← h1, h2, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.inter_eq_right.2 hFsub]
    simp [hμdef]; ring
  set g : V 0 → ℝ := fun s => (∑ x ∈ S.filter (fun x => x 0 = s), w x * (ind x - μ)) /
      (∑ x ∈ S.filter (fun x => x 0 = s), w x) with hg
  set k12 := fun x : ((i : Fin 4) → V i) => ColoredComplex.restrictTo ({1, 2} : Finset (Fin 4)) x
    with hk12
  set A := fun r => (∑ x ∈ S.filter (fun x => k12 x = r), w x * g (x 0)) /
      (∑ x ∈ S.filter (fun x => k12 x = r), w x) with hA
  set G := X.setPairGraph {0} {1, 2} with hG
  set f : ((i : ({0} : Finset (Fin 4))) → V i) → ℝ := fun l => g (l ⟨0, by simp⟩) with hf
  have hleft : ∀ φ, G.left.expect φ =
      ∑ x ∈ S, w x * φ (ColoredComplex.restrictTo ({0} : Finset (Fin 4)) x) := by
    intro φ
    simp only [FinDist.expect, BipGraph.left, hG, ColoredComplex.setPairGraph]
    rw [sum_map, sum_map]
  have hright : ∀ φ, G.right.expect φ = ∑ x ∈ S, w x * φ (k12 x) := by
    intro φ
    simp only [FinDist.expect, BipGraph.right, hG, ColoredComplex.setPairGraph]
    rw [sum_map, sum_map]
  have havg : ∀ r, G.avg f r = A r := by
    intro r
    simp only [BipGraph.avg, BipGraph.right, hA]
    rw [map_w]
    have e1 := sum_map_filter X (fun x => (ColoredComplex.restrictTo ({0} : Finset (Fin 4)) x, k12 x))
      (fun e => e.2 = r) (fun e => f e.1)
    have e2 := sum_map_filter X (fun x => (ColoredComplex.restrictTo ({0} : Finset (Fin 4)) x, k12 x))
      (fun e => e.2 = r) (fun _ => 1)
    simp only [mul_one] at e2
    simp only [hG, ColoredComplex.setPairGraph]
    rw [e1, e2]
    congr 1
    exact Finset.sum_congr (by ext a; simp [S]) (fun _ _ => rfl)
  have hsumw : ∑ x ∈ S, w x = 1 := hX.2
  have hgx : ∀ a, g (a 0) = (∑ x ∈ S.filter (fun x => (fun y : ((i : Fin 4) → V i) => y 0) x =
      (fun y : ((i : Fin 4) → V i) => y 0) a), w x * (ind x - μ)) /
      (∑ x ∈ S.filter (fun x => (fun y : ((i : Fin 4) → V i) => y 0) x =
      (fun y : ((i : Fin 4) → V i) => y 0) a), w x) := fun a => rfl
  have hEf0 : G.left.expect f = 0 := by
    rw [hleft]
    have := L1 S w hwpos (fun y => y 0) (fun x => ind x - μ) (fun _ => 1)
    simp only [mul_one] at this
    have h' : ∑ x ∈ S, w x * f (ColoredComplex.restrictTo {0} x) = ∑ x ∈ S, w x * g (x 0) := rfl
    rw [h']
    simp only [hgx]
    rw [this]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ, hsumw]; ring
  set Q := ∑ x ∈ S, w x * g (x 0) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun x hx => mul_nonneg (hwpos x hx).le (sq_nonneg _)
  have hQ1 : G.left.expect (fun l => f l ^ 2) = Q := by rw [hleft]; exact hQ.symm
  have hQ2 : Q = ∑ x ∈ S, w x * ((ind x - μ) * g (x 0)) := by
    have := L1 S w hwpos (fun y => y 0) (fun x => ind x - μ) g
    rw [← this, hQ]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sq]
  set R := ∑ x ∈ S, w x * A (k12 x) ^ 2 with hR
  have hR1 : G.right.expect (fun r => G.avg f r ^ 2) = R := by
    rw [hright]; simp only [havg]; exact hR.symm
  set ht : ((i : ({1, 2} : Finset (Fin 4))) → V i) → ℝ :=
    fun r => (if (r ⟨1, by simp⟩, r ⟨2, by simp⟩) ∈ F then 1 else 0) - μ with hht
  have hQ3 : Q = ∑ x ∈ S, w x * A (k12 x) * ht (k12 x) := by
    have := L1 S w hwpos k12 (fun x => g (x 0)) ht
    rw [hQ2]
    have e : ∀ x, ind x - μ = ht (k12 x) := fun x => rfl
    simp only [e]
    rw [show (∑ x ∈ S, w x * (ht (k12 x) * g (x 0))) = ∑ a ∈ S, w a * (g (a 0) * ht (k12 a)) from
      Finset.sum_congr rfl fun _ _ => by ring, ← this]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hA]
    rw [mul_assoc]
    congr
  have hH : ∑ x ∈ S, w x * ht (k12 x) ^ 2 ≤ μ := by
    have e : ∀ x, ht (k12 x) ^ 2 = ind x - 2 * μ * ind x + μ ^ 2 := by
      intro x
      show (ind x - μ) ^ 2 = _
      by_cases h : (x 1, x 2) ∈ F <;> simp [hind, h] <;> ring
    simp only [e, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have e2 : ∑ x ∈ S, w x * (2 * μ * ind x) = 2 * μ * ∑ x ∈ S, w x * ind x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e2, hμ, ← Finset.sum_mul, hsumw]; nlinarith
  have hCS : Q ^ 2 ≤ R * μ := by
    rw [hQ3]
    calc (∑ x ∈ S, w x * A (k12 x) * ht (k12 x)) ^ 2
        ≤ (∑ x ∈ S, w x * A (k12 x) ^ 2) * ∑ x ∈ S, w x * ht (k12 x) ^ 2 := by
          apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
          · intro x hx; exact mul_nonneg (hwpos x hx).le (sq_nonneg _)
          · intro x hx; exact mul_nonneg (hwpos x hx).le (sq_nonneg _)
          · intro x _; apply le_of_eq; ring
      _ ≤ R * μ := by
          apply mul_le_mul_of_nonneg_left hH
          exact Finset.sum_nonneg fun x hx => mul_nonneg (hwpos x hx).le (sq_nonneg _)
  set lam := K₀ * q ^ (-(1 / 2 : ℝ)) with hlam
  have hlampos : 0 < lam := by positivity
  have hlam2 : lam ^ 2 = K₀ ^ 2 / q := by
    have : (q ^ (-(1 / 2 : ℝ))) ^ 2 = q⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]; norm_num [Real.rpow_neg_one]
    rw [hlam, mul_pow, this]; ring
  have hexp' := hexp f hEf0
  rw [hR1, hQ1] at hexp'
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun x hx => mul_nonneg (hwpos x hx).le (sq_nonneg _)
  have hRQ : R ≤ lam ^ 2 * Q := by
    have h2 : Real.sqrt R ^ 2 ≤ (lam * Real.sqrt Q) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hexp' 2
    rw [Real.sq_sqrt hR0, mul_pow, Real.sq_sqrt hQ0] at h2
    exact h2
  have hQb : Q ≤ lam ^ 2 * μ := by
    rcases hQ0.lt_or_eq with hQp | hQz
    · have : Q ^ 2 ≤ lam ^ 2 * Q * μ := le_trans hCS (mul_le_mul_of_nonneg_right hRQ hμpos.le)
      nlinarith
    · nlinarith [mul_pos (pow_pos hlampos 2) hμpos]
  have hcond : ∀ x ∈ S, (FinDist.cond X (fun y => y 0 = x 0)).prob (fun y => (y 1, y 2) ∈ F) =
      g (x 0) + μ := by
    intro x hx
    have hWpos : 0 < ∑ y ∈ S.filter (fun y => y 0 = x 0), w y :=
      Finset.sum_pos (fun y hy => hwpos y (Finset.mem_filter.1 hy).1) ⟨x, by simp [hx]⟩
    rw [cond_prob_eq' X _ _ ind (fun a h => by simp [hind, h]) (fun a h => by simp [hind, h])]
    have hpr : X.prob (fun y => y 0 = x 0) = ∑ y ∈ S.filter (fun y => y 0 = x 0), w y := rfl
    have e1 : ∑ a ∈ X.supp.filter (fun y => y 0 = x 0), X.w a * ind a =
        ∑ y ∈ S.filter (fun y => y 0 = x 0), w y * (ind y - μ) +
          μ * ∑ y ∈ S.filter (fun y => y 0 = x 0), w y := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    have hgx0 : g (x 0) = (∑ y ∈ S.filter (fun y => y 0 = x 0), w y * (ind y - μ)) /
        (∑ y ∈ S.filter (fun y => y 0 = x 0), w y) := rfl
    rw [hpr, e1, hgx0]
    generalize (∑ y ∈ S.filter (fun y => y 0 = x 0), w y * (ind y - μ)) = N at *
    generalize (∑ y ∈ S.filter (fun y => y 0 = x 0), w y) = W at *
    field_simp
  rw [prob_map]
  refine le_trans (filt_le X.supp _ X.w (fun x => w x * (4 / μ ^ 2 * g (x 0) ^ 2)) ?_ ?_) ?_
  · intro x hxS hP
    exact cheb μ (g (x 0)) (w x) hμpos (hwpos x hxS) (by rw [← hcond x hxS]; exact hP)
  · intro x hx; exact mul_nonneg (hwpos x hx).le (by positivity)
  calc ∑ x ∈ S, w x * (4 / μ ^ 2 * g (x 0) ^ 2) = 4 / μ ^ 2 * Q := by
        rw [hQ, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ 4 / μ ^ 2 * (lam ^ 2 * μ) := mul_le_mul_of_nonneg_left hQb (div_nonneg (by norm_num) (sq_nonneg μ))
    _ = 4 * K₀ ^ 2 / (q * μ) := by
      rw [hlam2]; exact fin_alg μ (K₀ ^ 2) q hμpos hq
