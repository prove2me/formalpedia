-- Prove2me | solution 1 for BuenoPerez2026.equality_iff
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T03:57:36.188214+00:00
-- url     : https://prove2.me/submissions/40dad016-d404-4f74-81a9-ea7b1cd91c64

import Definitions.hex_ae.hex_11.Def_BuenoPerez2026_Defs
import Mathlib

open BuenoPerez2026

open Matrix

open Finset
open scoped Classical
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {u v a b i j : Fin n} {f g : Fin n → ℝ}

private lemma tau_info (hn : 4 ≤ n) :
    0 < tau n ∧ tau n < 1 ∧ tau n * (n - tau n) = n - 2 := by
  have h : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have e := Real.sq_sqrt (show 0 ≤ ((n : ℝ) - 2) ^ 2 + 4 by positivity)
  have p := Real.sqrt_nonneg (((n : ℝ) - 2) ^ 2 + 4)
  unfold tau
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · linarith

private def L (G : SimpleGraph (Fin n)) := G.lapMatrix ℝ

private def N (G : SimpleGraph (Fin n)) (u : Fin n) := univ.filter (G.Adj u)

@[simp] private lemma memN : i ∈ N G u ↔ G.Adj u i := by simp [N]

private lemma lap (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (u : Fin n) :
    (L G *ᵥ x) u = ∑ i ∈ N G u, (x u - x i) := by
  have h : N G u = G.neighborFinset u := by ext; simp
  rw [L, SimpleGraph.lapMatrix_mulVec_apply, h, sum_sub_distrib]
  simp

private lemma symL (G : SimpleGraph (Fin n)) (x y : Fin n → ℝ) :
    x ⬝ᵥ (L G *ᵥ y) = (L G *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, L, (G.isSymm_lapMatrix ℝ).eq]

private lemma sumL (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) :
    ∑ i, (L G *ᵥ x) i = 0 := by
  simpa [L, dotProduct, SimpleGraph.lapMatrix_mulVec_const_eq_zero] using
    symL G (fun _ => 1) x

private lemma dpos (h : f ≠ 0) : 0 < f ⬝ᵥ f :=
  lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _) (fun e =>
    h (dotProduct_self_eq_zero.mp e.symm))

private lemma ray_le (G : SimpleGraph (Fin n)) (h : f ≠ 0) (hz : ∑ i, f i = 0) :
    algConn G ≤ (f ⬝ᵥ (L G *ᵥ f)) / (f ⬝ᵥ f) := by
  unfold algConn
  refine csInf_le ?_ ⟨f, ⟨h, hz⟩, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact div_nonneg ((G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg x) (dpos hx.1).le

-- Minimize on the unit sphere in the zero-sum hyperplane.
private lemma minimizer (hn : 4 ≤ n) (G : SimpleGraph (Fin n)) :
    ∃ x : Fin n → ℝ, ∑ i, x i = 0 ∧ x ⬝ᵥ x = 1 ∧
      x ⬝ᵥ (L G *ᵥ x) = algConn G := by
  let S := {x : Fin n → ℝ | ∑ i, x i = 0 ∧ x ⬝ᵥ x = 1}
  have hc : IsCompact S := by
    apply (isCompact_Icc (a := fun _ : Fin n => (-1 : ℝ)) (b := fun _ => 1)).of_isClosed_subset
    · exact (isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq (by unfold dotProduct; fun_prop) continuous_const)
    intro x hx
    have hb (i : Fin n) : x i * x i ≤ 1 :=
      hx.2 ▸ single_le_sum (f := fun j => x j * x j) (fun _ _ => mul_self_nonneg _) (mem_univ i)
    exact ⟨fun i => by dsimp; nlinarith [hb i], fun i => by dsimp; nlinarith [hb i]⟩
  have normed (y : Fin n → ℝ) (h : y ≠ 0) (hz : ∑ i, y i = 0) :
      ∃ z ∈ S, z ⬝ᵥ (L G *ᵥ z) = (y ⬝ᵥ (L G *ᵥ y)) / (y ⬝ᵥ y) := by
    have hp := dpos h
    let c := (Real.sqrt (y ⬝ᵥ y))⁻¹
    have he : c * c = (y ⬝ᵥ y)⁻¹ := by
      rw [← sq, show c = _ from rfl, inv_pow, Real.sq_sqrt hp.le]
    refine ⟨c • y, ⟨?_, ?_⟩, ?_⟩
    · simp [← mul_sum, hz]
    · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, he,
        inv_mul_cancel₀ hp.ne']
    · rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, he, div_eq_inv_mul]
  have hne : S.Nonempty := by
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i, j]
    let y := fun k => (if i = k then (1 : ℝ) else 0) - (if j = k then 1 else 0)
    have hy : y ≠ 0 := fun h => by simpa [y, Ne.symm hij] using congrFun h i
    obtain ⟨z, hz, _⟩ := normed y hy (by simp [y, sum_sub_distrib])
    exact ⟨z, hz⟩
  have cont : Continuous (fun x => x ⬝ᵥ (L G *ᵥ x)) := by
    simp only [mulVec, dotProduct]
    fun_prop
  obtain ⟨x, hx, hm⟩ := hc.exists_isMinOn hne cont.continuousOn
  have h : x ≠ 0 := fun h => by simpa [h] using hx.2
  refine ⟨x, hx.1, hx.2, le_antisymm ?_ (by simpa [hx.2] using ray_le G h hx.1)⟩
  apply le_csInf
  · exact ⟨_, x, ⟨h, hx.1⟩, rfl⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨z, hz, he⟩ := normed y hy.1 hy.2
  exact (hm hz).trans_eq he

private lemma eigen (hn : 4 ≤ n) (G : SimpleGraph (Fin n)) :
    ∃ x : Fin n → ℝ, ∑ i, x i = 0 ∧ x ≠ 0 ∧ L G *ᵥ x = algConn G • x := by
  obtain ⟨x, hz, hx, he⟩ := minimizer hn G
  refine ⟨x, hz, fun h => by simp [h] at hx, ?_⟩
  let r := algConn G
  let y := L G *ᵥ x - r • x
  have hy : ∑ i, y i = 0 := by simp [y, sum_sub_distrib, ← mul_sum, hz, sumL]
  have lb (z : Fin n → ℝ) (h : ∑ i, z i = 0) :
      0 ≤ z ⬝ᵥ (L G *ᵥ z) - r * (z ⬝ᵥ z) := by
    by_cases h0 : z = 0
    · simp [h0]
    exact sub_nonneg.mpr ((le_div_iff₀ (dpos h0)).mp (ray_le G h0 h))
  have q (t : ℝ) : 0 ≤ (y ⬝ᵥ (L G *ᵥ y) - r * (y ⬝ᵥ y)) * (t*t) +
      (2 * (y ⬝ᵥ y)) * t + 0 := by
    have ht := lb (x + t • y) (by simp [sum_add_distrib, ← mul_sum, hz, hy])
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hx, he, symL G x y, dotProduct_comm y x,
      dotProduct_comm y (L G *ᵥ x)] at ht
    have ey : y ⬝ᵥ y = (L G *ᵥ x) ⬝ᵥ y - r * (x ⬝ᵥ y) := by
      conv_lhs => lhs; unfold y
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
    change x ⬝ᵥ (L G *ᵥ x) = r at he
    unfold r at *
    linarith only [ht, congrArg (fun w => t * w) ey]
  have hd := discrim_le_zero q
  simp only [discrim, mul_zero, sub_zero] at hd
  have : y ⬝ᵥ y = 0 := by nlinarith
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp this)

private def far (G : SimpleGraph (Fin n)) (u : Fin n) :=
  (N Gᶜ u).filter fun j => ∀ i, G.Adj u i → ¬G.Adj j i

private lemma memFar : j ∈ far G u ↔ Gᶜ.Adj u j ∧ ∀ i, G.Adj u i → ¬G.Adj j i := by
  simp [far]

private lemma flipFar (h : j ∈ far G u) : u ∈ far G j :=
  memFar.mpr ⟨(memFar.mp h).1.symm, fun i hi hu => (memFar.mp h).2 i hu hi⟩

private lemma inG (h : i ∈ far Gᶜ b) : G.Adj b i := by
  simpa using (memFar.mp h).1

private lemma forceG (h : i ∈ far Gᶜ b) (hu : Gᶜ.Adj b u) : G.Adj u i := by
  have hn := (memFar.mp h).2 u hu
  by_contra hni
  have hi : i ≠ u := by rintro rfl; exact hu.2 (inG h)
  exact hn ⟨hi, fun e => hni e.symm⟩

private lemma dominates (h : i ∈ far Gᶜ b) (u : Fin n) : G.Adj u i ∨ G.Adj u b := by
  by_cases e : b = u
  · exact .inl (e ▸ inG h)
  by_cases h' : G.Adj b u
  · exact .inr h'.symm
  exact .inl (forceG h ⟨e, h'⟩)

private structure Peak (G : SimpleGraph (Fin n)) (f : Fin n → ℝ) (u v : Fin n) : Prop where
  small : algConn G ≤ tau n
  zero : ∑ i, f i = 0
  eqn : L G *ᵥ f = algConn G • f
  top : ∀ i, f i ≤ f u
  bot : ∀ i, f v ≤ f i
  pos : 0 < f u
  neg : f v < 0

private lemma peak_exists (hn : 4 ≤ n) (h : algConn G ≤ tau n) :
    ∃ f u v, Peak G f u v := by
  obtain ⟨x, hz, hx, he⟩ := eigen hn G
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨u, _, hu⟩ := exists_max_image _ x hne
  obtain ⟨v, _, hv⟩ := exists_min_image _ x hne
  have ht (i) := hu i (mem_univ i)
  have hb (i) := hv i (mem_univ i)
  refine ⟨x, u, v, h, hz, he, ht, hb, ?_, ?_⟩
  · by_contra! e
    exact hx (funext fun i => (sum_eq_zero_iff_of_nonpos
      (fun j _ => (ht j).trans e)).mp hz i (mem_univ _))
  · by_contra! e
    exact hx (funext fun i => (sum_eq_zero_iff_of_nonneg
      (fun j _ => e.trans (hb j))).mp hz i (mem_univ _))

private lemma Peak.rev (h : Peak G f u v) : Peak G (-f) v u :=
  ⟨h.small, by simp [h.zero], by rw [mulVec_neg, h.eqn, smul_neg],
   fun i => neg_le_neg (h.bot i), fun i => neg_le_neg (h.top i),
   neg_pos.mpr h.neg, neg_neg_of_pos h.pos⟩

private lemma Peak.sum (h : Peak G f u v) (j : Fin n) :
    ∑ i ∈ N G j, (f j - f i) = algConn G * f j := by
  rw [← lap, h.eqn]; rfl

private lemma Peak.drop (h : Peak G f u v) (hi : G.Adj u i) :
    f u - f i ≤ algConn G * f u := by
  rw [← h.sum]
  exact single_le_sum (fun j _ => sub_nonneg.mpr (h.top j)) (memN.mpr hi)

private lemma Peak.distant (h : Peak G f u v) (hn : 4 ≤ n) : v ∈ far G u := by
  have lt := h.small.trans_lt (tau_info hn).2.1
  have p := h.pos
  have m := h.neg
  refine memFar.mpr ⟨⟨fun e => by rw [e] at p; linarith, ?_⟩, ?_⟩
  · intro ha
    nlinarith [h.drop ha]
  · intro i hi hj
    have e := h.rev.drop hj
    simp only [Pi.neg_apply] at e
    nlinarith [h.drop hi]

private lemma Peak.minFar (h : Peak G f u v) (hn : 4 ≤ n) (hj : f j = f v) :
    j ∈ far G u :=
  Peak.distant (f := f) (v := j)
    { h with
      bot := by rw [hj]; exact h.bot
      neg := by rw [hj]; exact h.neg } hn

private structure Corners (G : SimpleGraph (Fin n)) (f g : Fin n → ℝ)
    (u v a b : Fin n) : Prop where
  x : Peak G f u v
  y : Peak Gᶜ g a b
  ua : G.Adj u a
  vb : G.Adj v b
  ub : Gᶜ.Adj u b
  va : Gᶜ.Adj v a

private lemma Corners.turn (h : Corners G f g u v a b) :
    Corners Gᶜ g (-f) a b v u :=
  ⟨h.y, by simpa using h.x.rev, h.va.symm, h.ub.symm,
    by simpa using h.ua.symm, by simpa using h.vb.symm⟩

private lemma Corners.rev (h : Corners G f g u v a b) :
    Corners G (-f) (-g) v u b a :=
  ⟨h.x.rev, h.y.rev, h.vb, h.ua, h.va, h.ub⟩

private lemma corners_of_adj (hn : 4 ≤ n) (x : Peak G f u v) (y : Peak Gᶜ g a b)
    (hua : G.Adj u a) : Corners G f g u v a b := by
  have hd := (memFar.mp (x.distant hn)).2
  have hvb := (dominates (y.distant hn) v).resolve_right (hd a hua)
  have hub : ¬ G.Adj u b := fun e => hd b e hvb
  exact ⟨x, y, hua, hvb, ⟨fun e => (memFar.mp (x.distant hn)).1.2 (e.symm ▸ hvb.symm), hub⟩,
    ⟨fun e => (memFar.mp (x.distant hn)).1.2 (e.symm ▸ hua), hd a hua⟩⟩

private lemma corners_exist (hn : 4 ≤ n) (h : beta G ≤ tau n) :
    ∃ f g u v a b, Corners G f g u v a b := by
  obtain ⟨hx, hy⟩ := max_le_iff.mp h
  obtain ⟨f, u, v, x⟩ := peak_exists hn hx
  obtain ⟨g, a, b, y⟩ := peak_exists hn hy
  rcases dominates (y.distant hn) u with e | e
  · exact ⟨_, _, _, _, _, _, corners_of_adj hn x y.rev e⟩
  · exact ⟨_, _, _, _, _, _, corners_of_adj hn x y e⟩

-- At a maximum u, split the vertices other than u into N and D (nonneighbors).
private lemma split_sum (G : SimpleGraph (Fin n)) (h : f u = 0) :
    ∑ i ∈ N G u, f i + ∑ i ∈ N Gᶜ u, f i = ∑ i, f i := by
  simp only [N, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases e : u = i
  · subst i; simp [h]
  by_cases ha : G.Adj u i <;> simp [ha, SimpleGraph.compl_adj, e]

private lemma Peak.other (h : Peak G f u v) :
    ∑ j ∈ N Gᶜ u, (f u - f j) = (n - algConn G) * f u := by
  have e := split_sum (u := u) (f := fun i => f u - f i) G (sub_self _)
  rw [h.sum, sum_sub_distrib (s := univ), h.zero, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at e
  linarith

private def col (G : SimpleGraph (Fin n)) (f : Fin n → ℝ) (u j : Fin n) : ℝ :=
  ∑ i ∈ N G u, if G.Adj j i then f u - f j else f u - f i

private lemma Peak.col_sum (h : Peak G f u v) :
    ∑ j ∈ N Gᶜ u, col G f u j = algConn G * ((n - algConn G) * f u) := by
  let d := fun j i => if G.Adj j i then f j - f i else 0
  have eq (j) (hj : j ∈ N Gᶜ u) :
      col G f u j = algConn G * (f u - f j) + ∑ i ∈ N Gᶜ u, d j i := by
    have e := split_sum (u := u) (f := d j) G (if_neg (show ¬G.Adj j u from
      (memN.mp hj).symm.2))
    have ej : ∑ i, d j i = algConn G * f j := by
      rw [← h.sum, N, sum_filter]
    have ec : col G f u j = ∑ i ∈ N G u, (f u - f i) - ∑ i ∈ N G u, d j i := by
      rw [_root_.col, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      unfold d
      split <;> ring
    rw [ec, h.sum]
    linarith
  have zero : ∑ j ∈ N Gᶜ u, ∑ i ∈ N Gᶜ u, d j i = 0 := by
    have e : ∑ j ∈ N Gᶜ u, ∑ i ∈ N Gᶜ u, d j i =
        -(∑ j ∈ N Gᶜ u, ∑ i ∈ N Gᶜ u, d j i) := by
      conv_lhs => rw [sum_comm]
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro j _
      by_cases h' : G.Adj i j <;> simp [d, G.adj_comm j i, h']
    linarith
  rw [sum_congr rfl eq, sum_add_distrib, zero, add_zero, ← mul_sum, h.other]

private lemma Peak.col_far (h : Peak G f u v) (hj : j ∈ far G u) :
    col G f u j = algConn G * f u := by
  rw [← h.sum, _root_.col]
  exact sum_congr rfl fun i hi => if_neg ((memFar.mp hj).2 i (memN.mp hi))

-- Any set of common neighbors contributes its cardinality times the drop to j.
private lemma Peak.col_ge (h : Peak G f u v) (s : Finset (Fin n))
    (hs : ∀ i ∈ s, G.Adj u i ∧ G.Adj j i) :
    (s.card : ℝ) * (f u - f j) ≤ col G f u j := by
  calc
    _ = ∑ i ∈ s, if G.Adj j i then f u - f j else f u - f i := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun i hi => (if_pos (hs i hi).2).symm
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg (fun i hi => memN.mpr (hs i hi).1)
      intro i _ _
      split <;> exact sub_nonneg.mpr (h.top _)

private lemma Peak.col_pos (h : Peak G f u v) (hj : Gᶜ.Adj u j) (hf : j ∉ far G u) :
    f u - f j ≤ col G f u j := by
  obtain ⟨i, hi, hi'⟩ : ∃ i, G.Adj u i ∧ G.Adj j i := by
    by_contra! hn
    exact hf (memFar.mpr ⟨hj, hn⟩)
  simpa using h.col_ge (j := j) {i} (by simpa using And.intro hi hi')

private lemma Corners.common (h : Corners G f g u v a b) :
    ∀ i ∈ far Gᶜ b, G.Adj u i ∧ G.Adj b i :=
  fun _ hi => ⟨forceG hi h.ub.symm, inG hi⟩

private def score (n : ℕ) (k : ℕ) : ℝ := tau n * k + (1 - tau n)

private lemma score_pos (hn : 4 ≤ n) (k : ℕ) : 0 < score n k :=
  add_pos_of_nonneg_of_pos (mul_nonneg (tau_info hn).1.le (Nat.cast_nonneg _))
    (sub_pos.mpr (tau_info hn).2.1)

private lemma score_inj (hn : 4 ≤ n) {k l : ℕ} (e : score n k = score n l) : k = l := by
  unfold score at e
  exact_mod_cast mul_left_cancel₀ (tau_info hn).1.ne' (add_right_cancel e)

private lemma endpoint_algebra (hn : 4 ≤ n) {l M m X : ℝ} {q r : ℕ}
    (hl : l ≤ tau n) (hp : 0 < M) (hq : q < n) (hr : 1 ≤ r)
    (hx : M + (1 - tau n) * m ≤ X)
    (hs : (n - l) * M + q * (l * M - (M + m)) + (r - 1 : ℝ) * X ≤
      l * ((n - l) * M)) :
    score n r * (M + (1 - tau n) * m) ≤ score n q * (m + (1 - tau n) * M) ∧
    (score n r * (M + (1 - tau n) * m) = score n q * (m + (1 - tau n) * M) →
      l = tau n ∧ (n - l) * M + q * (l * M - (M + m)) + (r - 1 : ℝ) * X =
        l * ((n - l) * M)) := by
  obtain ⟨pt, lt, et⟩ := tau_info hn
  have rq : (q : ℝ) + 1 ≤ n := by exact_mod_cast hq
  have rr : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have d : 0 < (n : ℝ) + 1 - q - l - tau n := by linarith
  let E := (n - l) * M + q * (l * M - (M + m)) + (r - 1 : ℝ) * X - l * ((n - l) * M)
  let D := score n r * (M + (1 - tau n) * m) - score n q * (m + (1 - tau n) * M)
  have id : tau n * E = D + tau n * ((tau n - l) * ((n : ℝ) + 1 - q - l - tau n) * M) +
      tau n * ((r - 1 : ℝ) * (X - (M + (1 - tau n) * m))) := by
    unfold E D score
    linear_combination -tau n * M * et
  have e : tau n * E ≤ 0 := mul_nonpos_of_nonneg_of_nonpos pt.le (sub_nonpos.mpr hs)
  have k := mul_nonneg pt.le (mul_nonneg (sub_nonneg.mpr rr) (sub_nonneg.mpr hx))
  have w := mul_nonneg pt.le (mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) d.le) hp.le)
  constructor
  · apply sub_nonpos.mp
    change D ≤ 0
    linarith only [e, id, k, w]
  intro he
  have dz : D = 0 := sub_eq_zero.mpr he
  constructor
  · by_contra hne
    have ww := mul_pos pt (mul_pos (mul_pos (sub_pos.mpr (hl.lt_of_ne hne)) d) hp)
    linarith only [e, id, k, ww, dz]
  · apply sub_eq_zero.mp
    apply mul_left_cancel₀ pt.ne'
    rw [mul_zero]
    change tau n * E = 0
    linarith only [e, id, k, w, dz]

private structure Tight (G : SimpleGraph (Fin n)) (f : Fin n → ℝ) (u v b : Fin n) : Prop where
  value : algConn G = tau n
  low : ∀ j ∈ far G u, f j = f v
  special : col G f u b = (far Gᶜ b).card * (f u - f b)
  other : ∀ j, Gᶜ.Adj u j → j ∉ far G u → j ≠ b → col G f u j = f u - f j

private def amp (f : Fin n → ℝ) (u v : Fin n) := f u + (1 - tau n) * -f v

private lemma Peak.amp_pos (h : Peak G f u v) (hn : 4 ≤ n) : 0 < amp f u v :=
  add_pos h.pos (mul_pos (sub_pos.mpr (tau_info hn).2.1) (neg_pos.mpr h.neg))

private def weight (G : SimpleGraph (Fin n)) (u : Fin n) := score n (far G u).card

private lemma Corners.endpoint (h : Corners G f g u v a b) (hn : 4 ≤ n) :
    weight Gᶜ b * amp f u v ≤ weight G u * amp (-f) v u ∧
    (weight Gᶜ b * amp f u v = weight G u * amp (-f) v u → Tight G f u v b) := by
  let q := (far G u).card
  let r := (far Gᶜ b).card
  have hf : b ∉ far G u := fun e =>
    (memFar.mp e).2 a h.ua (inG (flipFar (h.y.distant hn)))
  have hr : 1 ≤ r := card_pos.mpr ⟨a, flipFar (h.y.distant hn)⟩
  have hq : q < n := by
    rw [← Fintype.card_fin n, ← card_univ]
    exact card_lt_card ⟨subset_univ _, fun e =>
      (memFar.mp (e (mem_univ u))).1.ne rfl⟩
  let C := algConn G * f u - (f u + -f v)
  let B := ((r : ℝ) - 1) * (f u - f b)
  let bound := fun j => f u - f j + (if j ∈ far G u then C else 0) +
    (if j = b then B else 0)
  have point (j) (hj : j ∈ N Gᶜ u) : bound j ≤ col G f u j := by
    by_cases e : j = b
    · subst j
      simp only [bound, hf, ↓reduceIte, B, add_zero]
      linarith only [h.x.col_ge _ h.common]
    simp only [bound, e, ↓reduceIte, add_zero]
    split
    · next hj' =>
        rw [h.x.col_far hj']
        unfold C
        linarith only [h.x.bot j]
    · next hj' => simpa using h.x.col_pos (memN.mp hj) hj'
  have total : ∑ j ∈ N Gᶜ u, bound j =
      (n - algConn G) * f u + q * C + B := by
    have s : (N Gᶜ u).filter (fun j => j ∈ far G u) = far G u := by
      ext j
      exact mem_filter.trans ⟨And.right, fun e => ⟨memN.mpr (memFar.mp e).1, e⟩⟩
    simp only [bound, sum_add_distrib, h.x.other, ← sum_filter, s, sum_const, nsmul_eq_mul,
      filter_eq', memN, h.ub, ↓reduceIte, card_singleton, Nat.cast_one, one_mul, q]
  have hs := sum_le_sum point
  rw [total, h.x.col_sum] at hs
  have hx : f u + (1 - tau n) * -f v ≤ f u - f b := by
    have e := h.x.rev.drop h.vb
    simp only [Pi.neg_apply] at e
    nlinarith only [e, mul_le_mul_of_nonpos_right h.x.small h.x.neg.le]
  obtain ⟨le, eq⟩ := endpoint_algebra hn h.x.small h.x.pos hq hr hx hs
  have he : amp (-f) v u = -f v + (1 - tau n) * f u := by simp [amp]
  rw [he]
  refine ⟨le, fun e => ?_⟩
  obtain ⟨value, es⟩ := eq e
  have allEq := (sum_eq_sum_iff_of_le point).mp (by rw [total, h.x.col_sum]; exact es)
  refine ⟨value, ?_, ?_, ?_⟩
  · intro j hj
    have e' := allEq j (memN.mpr (memFar.mp hj).1)
    have ne : j ≠ b := by rintro rfl; contradiction
    simp only [bound, ne, hj, ↓reduceIte, h.x.col_far hj, C] at e'
    linarith
  · have e' := allEq b (memN.mpr h.ub)
    simp only [bound, hf, ↓reduceIte, B, r] at e'
    linarith
  · intro j hj hj' ne
    simpa [bound, ne, hj'] using (allEq j (memN.mpr hj)).symm

-- The two ends give a product inequality. Turning to the complement reverses it.
private lemma Corners.product_bound (h : Corners G f g u v a b) (hn : 4 ≤ n) :
    weight Gᶜ a * weight Gᶜ b ≤ weight G u * weight G v ∧
    (weight Gᶜ a * weight Gᶜ b = weight G u * weight G v → Tight G f u v b) := by
  have h₁ := h.endpoint hn
  have h₂ := (h.rev.endpoint hn).1
  rw [neg_neg] at h₂
  have px := h.x.amp_pos hn
  have py := h.x.rev.amp_pos hn
  have pa : 0 < weight Gᶜ a := score_pos hn _
  have pv : 0 < weight G v := score_pos hn _
  have first := mul_le_mul_of_nonneg_left h₁.1 pa.le
  have last := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ weight G u from (score_pos hn _).le)
  constructor
  · apply le_of_mul_le_mul_right _ px
    linarith only [first, last]
  · intro e
    apply h₁.2
    apply le_antisymm h₁.1
    apply le_of_mul_le_mul_left _ pa
    linarith only [last, congrArg (fun z => z * amp f u v) e]

private lemma Corners.balance (h : Corners G f g u v a b) (hn : 4 ≤ n) :
    weight Gᶜ a * weight Gᶜ b = weight G u * weight G v := by
  apply le_antisymm (h.product_bound hn).1
  simpa only [compl_compl, mul_comm (weight G v)] using (h.turn.product_bound hn).1

private lemma Corners.tight (h : Corners G f g u v a b) (hn : 4 ≤ n) :
    Tight G f u v b := (h.product_bound hn).2 (h.balance hn)

private lemma beta_eq (hn : 4 ≤ n) (h : beta G ≤ tau n) : beta G = tau n := by
  obtain ⟨_, _, _, _, _, _, w⟩ := corners_exist hn h
  exact le_antisymm h ((w.tight hn).value ▸ (le_max_left (algConn G) (algConn Gᶜ)))

private lemma Corners.high (h : Corners G f g u v a b) (hn : 4 ≤ n) :
    i ∈ far G v ↔ f i = f u := by
  constructor
  · intro hi
    simpa using (h.rev.tight hn).low i hi
  · exact fun hi => h.x.rev.minFar hn (by simp [hi])

private lemma Corners.star (h : Corners G f g u v a b) (hn : 4 ≤ n)
    (hr : 1 < (far Gᶜ b).card) : far Gᶜ a = {b} := by
  apply eq_singleton_iff_unique_mem.mpr
  refine ⟨h.y.distant hn, ?_⟩
  intro j hj
  have hj' := (h.turn.tight hn).low j hj
  have y : Peak Gᶜ g a j :=
    { h.y with
      bot := by rw [hj']; exact h.y.bot
      neg := by rw [hj']; exact h.y.neg }
  have w := corners_of_adj hn h.x y h.ua
  have common (i) (hi : i ∈ far Gᶜ b) : G.Adj u i ∧ G.Adj j i :=
    ⟨(h.common i hi).1, inG (y.rev.minFar hn (by simp [(h.turn.high hn).mp hi]))⟩
  have hf : j ∉ far G u := fun e =>
    (memFar.mp e).2 a h.ua (inG (flipFar hj))
  have drop : 0 < f u - f j := sub_pos.mpr ((h.x.top j).lt_of_ne fun e =>
    (memFar.mp ((h.high hn).mpr e)).1.2 w.vb)
  by_contra ne
  have ge := h.x.col_ge _ common
  rw [(h.tight hn).other j w.ub hf ne] at ge
  exact (lt_mul_of_one_lt_left drop (by exact_mod_cast hr)).not_ge ge

private lemma singleton_at {s : Finset (Fin n)} (hs : s.card = 1) (hi : i ∈ s) :
    s = {i} := by
  obtain ⟨j, rfl⟩ := card_eq_one.mp hs
  rw [mem_singleton.mp hi]

private lemma Corners.starX (h : Corners G f g u v a b) (hn : 4 ≤ n)
    (hp : 1 < (far G u).card) : far G v = {u} := by
  simpa using h.turn.star hn (by simpa using hp)

private lemma Corners.strict (h : Corners G f g u v a b) (hn : 4 ≤ n)
    (hp : far G v = {u}) (hi : u ≠ i) : 0 < f u - f i := by
  apply sub_pos.mpr
  apply (h.x.top i).lt_of_ne
  intro e
  have m := (h.high hn).mpr e
  rw [hp, mem_singleton] at m
  exact hi m.symm

-- With a unique maximum every summand of a column is strictly positive.
private lemma Corners.exhaust (h : Corners G f g u v a b) (hn : 4 ≤ n)
    (hp : far G v = {u}) (hj : Gᶜ.Adj u j) (s : Finset (Fin n))
    (hs : ∀ i ∈ s, G.Adj u i ∧ G.Adj j i)
    (he : col G f u j = s.card * (f u - f j)) : N G u = s := by
  have sub : s ⊆ N G u := fun i hi => memN.mpr (hs i hi).1
  let d := fun i => if G.Adj j i then f u - f j else f u - f i
  have e : ∑ i ∈ s, d i = ∑ i ∈ N G u, d i := by
    change _ = col G f u j
    rw [he, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun i hi => if_pos (hs i hi).2
  have ez : ∑ i ∈ N G u \ s, d i = 0 := by
    rw [sum_sdiff_eq_sub sub, e, sub_self]
  apply Subset.antisymm _ sub
  intro i hi
  by_contra ni
  have pos (k) (hk : k ∈ N G u \ s) : 0 < d k := by
    unfold d
    split
    · exact h.strict hn hp hj.ne
    · exact h.strict hn hp (memN.mp (mem_sdiff.mp hk).1).ne
  exact (sum_pos pos ⟨i, mem_sdiff.mpr ⟨hi, ni⟩⟩).ne' ez

private lemma Corners.neighbors (h : Corners G f g u v a b) (hn : 4 ≤ n)
    (hp : far G v = {u}) : N G u = far Gᶜ b :=
  h.exhaust hn hp h.ub _ h.common (h.tight hn).special

private lemma Corners.cover (h : Corners G f g u v a b) (hn : 4 ≤ n)
    (hp : far G v = {u}) (hr : 1 < (far Gᶜ b).card) (j : Fin n) :
    j ∈ far G u ∨ j = b ∨ j ∈ far Gᶜ b ∨ j = u := by
  by_contra! e
  obtain ⟨nf, nb, na, nu⟩ := e
  rw [← h.neighbors hn hp] at na
  have hj : Gᶜ.Adj u j := ⟨Ne.symm nu, fun ha => na (memN.mpr ha)⟩
  obtain ⟨i, hi, hi'⟩ : ∃ i, G.Adj u i ∧ G.Adj j i := by
    by_contra! no
    exact nf (memFar.mpr ⟨hj, no⟩)
  have one := h.exhaust hn hp hj {i} (by simpa using And.intro hi hi')
    (by simpa using (h.tight hn).other j hj nf nb)
  rw [← h.neighbors hn hp, one, card_singleton] at hr
  exact lt_irrefl _ hr

private lemma Corners.sameSize (h : Corners G f g u v a b) (hn : 4 ≤ n)
    (hp : far G v = {u}) (hs : far Gᶜ a = {b}) :
    (far G u).card = (far Gᶜ b).card := by
  have e := h.balance hn
  unfold weight at e
  rw [hp, hs, card_singleton, mul_comm (score n 1)] at e
  exact score_inj hn (mul_right_cancel₀ (score_pos hn _).ne' e.symm)

private lemma Corners.dandy (h : Corners G f g u v a b) (hn : 4 ≤ n)
    (hp : far G v = {u}) (hr : 1 < (far Gᶜ b).card) :
    ∃ k c, IsDandelion G k c := by
  let V := far G u
  let A := far Gᶜ b
  have vk : V.card = A.card := h.sameSize hn hp (h.star hn hr)
  have vb (i) (hi : i ∈ V) : G.Adj i b :=
    (dominates (h.y.distant hn) i).resolve_right ((memFar.mp hi).2 a h.ua)
  have vu (i) (hi : i ∈ V) : ¬G.Adj i u := (memFar.mp hi).1.symm.2
  have va (i j) (hi : i ∈ V) (hj : j ∈ A) : ¬G.Adj i j :=
    (memFar.mp hi).2 j (h.common j hj).1
  have ba (j) (hj : j ∈ A) := (h.common j hj).2
  have au (j) (hj : j ∈ A) := (h.common j hj).1.symm
  let c : Fin n → Fin 4 := fun j => if j ∈ V then 0 else if j = b then 1
    else if j ∈ A then 2 else 3
  have classes (j) : (c j = 0 ↔ j ∈ V) ∧ (c j = 1 ↔ j = b) ∧
      (c j = 2 ↔ j ∈ A) ∧ (c j = 3 ↔ j = u) := by
    rcases h.cover hn hp hr j with hj | hj | hj | hj
    · have no : j ∉ A := fun e => vu j hj (au j e)
      simp [c, show j ∈ V from hj, (vb j hj).ne, no, (memFar.mp hj).1.symm.ne]
    · subst j
      have nv : b ∉ V := fun e => (vb b e).ne rfl
      have na : b ∉ A := fun e => (ba b e).ne rfl
      simp [c, nv, na, h.ub.symm.ne]
    · have no : j ∉ V := fun e => vu j e (au j hj)
      simp [c, no, (ba j hj).symm.ne, show j ∈ A from hj, (au j hj).ne]
    · subst j
      have nv : u ∉ V := fun e => (memFar.mp e).1.ne rfl
      have na : u ∉ A := fun e => (au u e).ne rfl
      simp [c, nv, na, h.ub.ne]
  have c0 (j) := (classes j).1
  have c1 (j) := (classes j).2.1
  have c2 (j) := (classes j).2.2.1
  have c3 (j) := (classes j).2.2.2
  refine ⟨A.card, c, hr.le, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show univ.filter (fun i => c i = 0) = V by ext; simp [c0], vk]
  · rw [show univ.filter (fun i => c i = 1) = {b} by ext; simp [c1], card_singleton]
  · rw [show univ.filter (fun i => c i = 2) = A by ext; simp [c2]]
  · rw [show univ.filter (fun i => c i = 3) = {u} by ext; simp [c3], card_singleton]
  intro i j ne
  have ord (x y) (lt : c x < c y) :
      G.Adj x y ↔ (c x : ℕ) + 1 = c y ∨ (c y : ℕ) + 1 = c x := by
    generalize hx : c x = l at lt ⊢
    generalize hy : c y = m at lt ⊢
    fin_cases l <;> fin_cases m <;> try exact absurd lt (by decide)
    · simpa [(c1 y).mp hy] using vb x ((c0 x).mp hx)
    · simpa using va x y ((c0 x).mp hx) ((c2 y).mp hy)
    · simpa [(c3 y).mp hy] using vu x ((c0 x).mp hx)
    · simpa [(c1 x).mp hx] using ba y ((c2 y).mp hy)
    · simpa [(c1 x).mp hx, (c3 y).mp hy] using h.ub.symm.2
    · simpa [(c3 y).mp hy] using au x ((c2 x).mp hx)
  rcases ne.lt_or_gt with e | e
  · exact ord i j e
  · rw [G.adj_comm, or_comm]; exact ord j i e

private lemma Corners.bull (h : Corners G f g u v a b) (hn : 4 ≤ n)
    (hp : far G v = {u}) (hq : far G u = {v})
    (hr : far Gᶜ b = {a}) (hs : far Gᶜ a = {b}) :
    IsGenBull G u a b v := by
  have hu := (h.neighbors hn hp).trans hr
  have hv := (h.rev.neighbors hn hq).trans hs
  have ha : N Gᶜ a = {v} := by simpa [hq] using h.turn.neighbors hn hr
  have hb : N Gᶜ b = {u} := by simpa [hp] using h.turn.rev.neighbors hn hs
  have ab := inG (h.y.distant hn)
  have uv := (memFar.mp (h.x.distant hn)).1
  refine ⟨?_, h.ua, ab, h.vb.symm, h.ub.2, uv.2, h.va.symm.2, ?_⟩
  · simp [h.ua.ne, h.ub.ne, uv.ne, ab.ne, h.va.symm.ne, h.vb.symm.ne]
  intro i iu ia ib iv
  have ea : i ∉ N Gᶜ a := by simp [ha, iv]
  have eb : i ∉ N Gᶜ b := by simp [hb, iu]
  have eu : i ∉ N G u := by simp [hu, ia]
  have ev : i ∉ N G v := by simp [hv, ib]
  refine ⟨?_, ?_, fun e => eu (memN.mpr e.symm), fun e => ev (memN.mpr e.symm)⟩
  · by_contra e
    exact ea (memN.mpr ⟨ia.symm, fun p => e p.symm⟩)
  · by_contra e
    exact eb (memN.mpr ⟨ib.symm, fun p => e p.symm⟩)

private lemma Corners.large (h : Corners G f g u v a b) (hn : 4 ≤ n)
    (hr : 1 < (far Gᶜ b).card) :
    (∃ k c, IsDandelion G k c) ∨ (∃ k c, IsDandelion Gᶜ k c) := by
  have hp : 1 ≤ (far G v).card := card_pos.mpr ⟨u, flipFar (h.x.distant hn)⟩
  rcases hp.eq_or_lt with e | e
  · exact .inl (h.dandy hn (singleton_at e.symm (flipFar (h.x.distant hn))) hr)
  · exact .inr (h.turn.rev.dandy hn (h.star hn hr) (by simpa using e))

private lemma Corners.classify (h : Corners G f g u v a b) (hn : 4 ≤ n) :
    (∃ u a b v, IsGenBull G u a b v) ∨
    (∃ k c, IsDandelion G k c) ∨ (∃ k c, IsDandelion Gᶜ k c) := by
  have hr : 1 ≤ (far Gᶜ b).card := card_pos.mpr ⟨a, flipFar (h.y.distant hn)⟩
  have hs : 1 ≤ (far Gᶜ a).card := card_pos.mpr ⟨b, h.y.distant hn⟩
  rcases hr.eq_or_lt with r | r
  case inr => exact .inr (h.large hn r)
  rcases hs.eq_or_lt with s | s
  case inr => exact .inr (h.rev.large hn s)
  have e := h.balance hn
  unfold weight at e
  rw [← r, ← s] at e
  have hp : 1 ≤ (far G v).card := card_pos.mpr ⟨u, flipFar (h.x.distant hn)⟩
  have p : (far G v).card = 1 := by
    rcases hp.eq_or_lt with p | p
    · exact p.symm
    rw [h.rev.starX hn p, card_singleton] at e
    exact score_inj hn (mul_left_cancel₀ (score_pos hn _).ne' e.symm)
  rw [p] at e
  have q := score_inj hn (mul_right_cancel₀ (score_pos hn _).ne' e.symm)
  exact .inl ⟨_, _, _, _, h.bull hn (singleton_at p (flipFar (h.x.distant hn)))
    (singleton_at q (h.x.distant hn)) (singleton_at r.symm (flipFar (h.y.distant hn)))
    (singleton_at s.symm (h.y.distant hn))⟩

private lemma lap_pair (G : SimpleGraph (Fin n)) (hz : ∑ i, f i = 0) (u : Fin n) :
    (L G *ᵥ f) u + (L Gᶜ *ᵥ f) u = n * f u := by
  rw [lap, lap, split_sum (u := u) (f := fun i => f u - f i) G (sub_self _),
    sum_sub_distrib, hz, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sub_zero]

private lemma eigen_upper {t : ℝ} (hf : f ≠ 0) (hz : ∑ i, f i = 0)
    (he : ∀ i, (L G *ᵥ f) i = t * f i) : algConn G ≤ t := by
  have eq : L G *ᵥ f = t • f := funext he
  have e := ray_le G hf hz
  rwa [eq, dotProduct_smul, smul_eq_mul, mul_div_cancel_right₀ _ (dpos hf).ne'] at e

private lemma attain (hn : 4 ≤ n)
    (root : ∀ t : ℝ, t * (n - t) = n - 2 → ∃ x : Fin n → ℝ,
      x ≠ 0 ∧ ∑ i, x i = 0 ∧ ∀ i, (L G *ᵥ x) i = t * x i) :
    beta G = tau n := by
  have eq := (tau_info hn).2.2
  apply beta_eq hn
  apply max_le
  · obtain ⟨_, h, z, e⟩ := root _ eq
    exact eigen_upper h z e
  · obtain ⟨x, h, z, e⟩ := root (n - tau n) (by linarith)
    apply eigen_upper h z
    intro i
    linarith only [lap_pair G z i, e i]

private lemma bull_attain (hn : 4 ≤ n) (h : IsGenBull G u a b v) :
    beta G = tau n := by
  obtain ⟨nd, ua, ab, bv, ub, uv, av, rest⟩ := h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, List.nodup_nil, not_false_eq_true, and_true] at nd
  obtain ⟨⟨nu, nub, nuv⟩, ⟨nab, nav⟩, nbv⟩ := nd
  have hu : N G u = {a} := by
    ext i
    rw [memN, mem_singleton]
    refine ⟨fun e => ?_, fun e => e.symm ▸ ua⟩
    by_contra ne
    exact (rest i e.symm.ne ne (by rintro rfl; contradiction)
      (by rintro rfl; contradiction)).2.2.1 e.symm
  have hv : N G v = {b} := by
    ext i
    rw [memN, mem_singleton]
    refine ⟨fun e => ?_, fun e => e.symm ▸ bv.symm⟩
    by_contra ne
    exact (rest i (by rintro rfl; exact uv e.symm) (by rintro rfl; exact av e.symm)
      ne e.symm.ne).2.2.2 e.symm
  have ha : N Gᶜ a = {v} := by
    ext i
    rw [memN, mem_singleton, SimpleGraph.compl_adj]
    refine ⟨fun e => ?_, by rintro rfl; exact ⟨nav, av⟩⟩
    by_contra ne
    exact e.2 (rest i (by rintro rfl; exact e.2 ua.symm) e.1.symm
      (by rintro rfl; exact e.2 ab) ne).1.symm
  have hb : N Gᶜ b = {u} := by
    ext i
    rw [memN, mem_singleton, SimpleGraph.compl_adj]
    refine ⟨fun e => ?_, by rintro rfl; exact ⟨Ne.symm nub, fun e => ub e.symm⟩⟩
    by_contra ne
    exact e.2 (rest i ne (by rintro rfl; exact e.2 ab.symm) e.1.symm
      (by rintro rfl; exact e.2 bv)).2.1.symm
  apply attain hn
  intro t ht
  let x := fun i => (if i = u then (1 : ℝ) else 0) - (if i = v then 1 else 0) +
    (if i = a then 1 - t else 0) - (if i = b then 1 - t else 0)
  have xu : x u = 1 := by simp [x, nu, nub, nuv]
  have xv : x v = -1 := by simp [x, Ne.symm nuv, Ne.symm nav, Ne.symm nbv]
  have xa : x a = 1 - t := by simp [x, Ne.symm nu, nav, nab]
  have xb : x b = -(1 - t) := by simp [x, Ne.symm nub, nbv, Ne.symm nab]
  have hz : ∑ i, x i = 0 := by simp [x, sum_sub_distrib, sum_add_distrib]
  refine ⟨x, fun e => by simp [e] at xu, hz, ?_⟩
  intro i
  by_cases iu : i = u
  · rw [iu, lap, hu, sum_singleton, xu, xa]; ring
  by_cases iv : i = v
  · rw [iv, lap, hv, sum_singleton, xv, xb]; ring
  by_cases ia : i = a
  · have e := lap_pair G hz a
    rw [lap Gᶜ, ha, sum_singleton, xa, xv] at e
    rw [ia, xa]
    linarith
  by_cases ib : i = b
  · have e := lap_pair G hz b
    rw [lap Gᶜ, hb, sum_singleton, xb, xu] at e
    rw [ib, xb]
    linarith
  obtain ⟨p, q, r, s⟩ := rest i iu ia ib iv
  have xi : x i = 0 := by simp [x, iu, ia, ib, iv]
  rw [lap, xi, sum_sub_distrib]
  simp [x, sum_add_distrib, sum_sub_distrib, p, q, r, s]

private lemma dandy_attain (hn : 4 ≤ n) {k : ℕ} {c : Fin n → Fin 4}
    (h : IsDandelion G k c) : beta G = tau n := by
  obtain ⟨hk, h0, h1, h2, h3, edges⟩ := h
  have cells (z : Fin 4 → ℝ) :
      ∑ i, z (c i) = k * z 0 + z 1 + k * z 2 + z 3 := by
    rw [← sum_fiberwise univ c]
    have block (j : Fin 4) : ∑ i ∈ univ with c i = j, z (c i) =
        ((univ.filter fun i => c i = j).card : ℝ) * z j := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun _ hi => congrArg z (mem_filter.mp hi).2
    simp only [block, Fin.sum_univ_four, h0, h1, h2, h3, Nat.cast_one, one_mul]
  have nk : (n : ℝ) = 2 * k + 2 := by
    have e := cells (fun _ => 1)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at e
    linarith
  apply attain hn
  intro t ht
  let z : Fin 4 → ℝ := ![(n : ℝ) - t, 2 - t, 2 - (n - t), -(n - t)]
  let x := fun i => z (c i)
  have hx : x ≠ 0 := by
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (univ.filter fun i => c i = 0).card by omega)
    intro e
    have ez := congrFun e i
    simp [x, (mem_filter.mp hi).2, z] at ez
    have rn : (4 : ℝ) ≤ n := by exact_mod_cast hn
    rw [ez, mul_zero] at ht
    linarith
  refine ⟨x, hx, ?_, ?_⟩
  · unfold x
    rw [cells]
    simp [z]
    linarith
  intro i
  let d (j : Fin 4) := if (c i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = c i then
    z (c i) - z j else 0
  have lapx : (L G *ᵥ x) i = ∑ j, d (c j) := by
    rw [lap, N, sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases e : c i = c j
    · simp [x, d, e]
    · simp only [d, x, edges i j e]
  rw [lapx, cells]
  unfold d x
  generalize c i = l
  rw [nk] at ht
  have z2 : z 2 = 2 - (n - t) := rfl
  have z3 : z 3 = -(n - t) := rfl
  simp only [z2, z3]
  fin_cases l <;> norm_num [z, nk] <;> linarith only [ht]

end

theorem solution(n : ℕ) (hn : 4 ≤ n) (G : SimpleGraph (Fin n)) :
    beta G = tau n ↔ (∃ u a b v : Fin n, IsGenBull G u a b v) ∨
      (∃ (k : ℕ) (c : Fin n → Fin 4), IsDandelion G k c) ∨
      (∃ (k : ℕ) (c : Fin n → Fin 4), IsDandelion Gᶜ k c) := by
  constructor
  · intro h
    obtain ⟨_, _, _, _, _, _, w⟩ := corners_exist hn h.le
    exact w.classify hn
  rintro (⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩)
  · exact bull_attain hn h
  · exact dandy_attain hn h
  · simpa only [beta, compl_compl, max_comm] using dandy_attain hn h
