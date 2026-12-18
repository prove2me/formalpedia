-- Prove2me | solution 1 for BuenoPerez2026.lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T04:02:08.777943+00:00
-- url     : https://prove2.me/submissions/4c96ff60-2cd4-4475-b0da-d7a62d3ac025

import Definitions.hex_ae.hex_11.Def_BuenoPerez2026_Defs
import Mathlib

open BuenoPerez2026

open Matrix

namespace BPBound
noncomputable section
open scoped Classical
open Finset SimpleGraph

variable {V : Type} [Fintype V] {G : SimpleGraph V} {i j a b : V}

private def L (G : SimpleGraph V) := G.lapMatrix ℝ

private lemma Lsym (G : SimpleGraph V) (x y : V → ℝ) :
    x ⬝ᵥ (L G *ᵥ y) = (L G *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, show (L G)ᵀ = L G from G.isSymm_lapMatrix ℝ]

private lemma Lrow (G : SimpleGraph V) (x : V → ℝ) (i : V) :
    (L G *ᵥ x) i = ∑ j, if G.Adj i j then x i - x j else 0 := by
  rw [L, lapMatrix, sub_mulVec, Pi.sub_apply, degMatrix_mulVec_apply,
    degree_eq_sum_if_adj, sum_mul]
  simp [mulVec, dotProduct, adjMatrix_apply, ← sum_sub_distrib, ite_mul]
  refine sum_congr rfl fun j _ => ?_
  split <;> simp

private lemma Lconst (G : SimpleGraph V) (c : ℝ) :
    L G *ᵥ (fun _ => c) = 0 := by
  ext i
  simp [Lrow]

private lemma Lsum (G : SimpleGraph V) (x : V → ℝ) : ∑ i, (L G *ᵥ x) i = 0 := by
  simpa [Lconst, dotProduct] using Lsym G (fun _ => 1) x

private lemma Ladd (G : SimpleGraph V) (x : V → ℝ) :
    L G *ᵥ x + L Gᶜ *ᵥ x =
      (Fintype.card V : ℝ) • x - (fun _ => ∑ i, x i) := by
  ext i
  rw [Pi.add_apply, Lrow, Lrow, ← sum_add_distrib]
  calc
    _ = ∑ j, (x i - x j) := by
      refine sum_congr rfl fun j _ => ?_
      by_cases h : i = j
      · simp [h]
      by_cases e : G.Adj i j <;> simp [compl_adj, h, e]
    _ = _ := by simp [sum_sub_distrib]

private lemma Lcompl {x : V → ℝ} (h : ∑ i, x i = 0) (G : SimpleGraph V) :
    L Gᶜ *ᵥ x = (Fintype.card V : ℝ) • x - L G *ᵥ x := by
  rw [eq_sub_iff_add_eq, add_comm, Ladd, h]
  exact sub_zero _

private lemma Lcomm (G : SimpleGraph V) : L G * L Gᶜ = L Gᶜ * L G := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, ← mulVec_mulVec, Lcompl (Lsum G _) G]
  have h := congrArg (L G *ᵥ ·) (Ladd G (Pi.single i (1 : ℝ)))
  rw [mulVec_add, mulVec_sub, mulVec_smul, Lconst, sub_zero] at h
  exact eq_sub_of_add_eq' h

-- A missing edge without a common neighbor. Its endpoints dominate in the complement.
private def Far (G : SimpleGraph V) (i j : V) : Prop :=
  i ≠ j ∧ ¬G.Adj i j ∧ ∀ k, G.Adj i k → ¬G.Adj j k

omit [Fintype V] in
private lemma Far.rev (h : Far G i j) : Far G j i :=
  ⟨h.1.symm, fun e => h.2.1 e.symm, fun k e f => h.2.2 k f e⟩

private def Hit (G : SimpleGraph V) (i j k : V) : Prop :=
  (¬G.Adj i j ∧ G.Adj i k ∧ G.Adj j k) ∨
  (G.Adj i j ∧ Gᶜ.Adj i k ∧ Gᶜ.Adj j k)

private def w (G : SimpleGraph V) (i j : V) : ℝ :=
  ∑ k, if Hit G i j k then (1 : ℝ) else 0

private lemma ws (G : SimpleGraph V) (i j : V) : w G i j = w G j i := by
  have h : ∀ k, Hit G i j k ↔ Hit G j i k := by
    intro k
    unfold Hit
    rw [G.adj_comm j i]
    tauto
  simp only [w, h]

private lemma wc (G : SimpleGraph V) (h : i ≠ j) : w Gᶜ i j = w G i j := by
  have e : ∀ k, Hit Gᶜ i j k ↔ Hit G i j k := by
    intro k
    simp only [Hit, compl_compl, G.compl_adj i j]
    tauto
  simp only [w, e]

private lemma wn (G : SimpleGraph V) (i j : V) : 0 ≤ w G i j := by
  unfold w
  exact sum_nonneg fun k _ => by split <;> norm_num

private lemma off_aux (h : ¬G.Adj i j) (ne : i ≠ j) :
    (L G * L Gᶜ) i j = -w G i j := by
  have hij : L G i j = 0 := by
    simp [L, lapMatrix, degMatrix, adjMatrix_apply, h, ne]
  have hc : L G + L Gᶜ =
      (Fintype.card V : ℝ) • (1 : Matrix V V ℝ) - Matrix.of (fun _ _ => 1) := by
    apply Matrix.ext_of_mulVec_single
    intro k
    rw [add_mulVec, Ladd, sub_mulVec, smul_mulVec, one_mulVec]
    simp
    rfl
  have hz : L G * Matrix.of (fun _ _ => (1 : ℝ)) = (0 : Matrix V V ℝ) := by
    ext r s
    exact congrFun (Lconst G 1) r
  rw [show L Gᶜ = _ from eq_sub_of_add_eq' hc, mul_sub, mul_sub, Matrix.mul_smul,
    Matrix.mul_one, hz, sub_zero, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hij, mul_zero,
    zero_sub, Matrix.mul_apply]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  by_cases hik : i = k
  · subst k
    simp [hij, Hit, h]
  by_cases hkj : k = j
  · subst k
    simp [hij, Hit, h]
  simp only [L, lapMatrix, degMatrix, Matrix.sub_apply, diagonal_apply_ne _ hik,
    diagonal_apply_ne _ hkj, adjMatrix_apply, Hit, h, G.adj_comm k j]
  by_cases e : G.Adj i k <;> by_cases d : G.Adj j k <;> simp [e, d]

private lemma off (G : SimpleGraph V) (ne : i ≠ j) :
    (L G * L Gᶜ) i j = -w G i j := by
  by_cases h : G.Adj i j
  · have hh := off_aux (G := Gᶜ) (fun e => (G.compl_adj _ _ |>.mp e).2 h) ne
    rw [compl_compl, wc G ne, ← Lcomm] at hh
    exact hh
  exact off_aux h ne

private lemma Krow (G : SimpleGraph V) (x : V → ℝ) (i : V) :
    (L G *ᵥ (L Gᶜ *ᵥ x)) i = ∑ j, w G i j * (x i - x j) := by
  rw [mulVec_mulVec]
  have hz : ((L G * L Gᶜ) *ᵥ (fun _ => x i)) i = 0 := by
    rw [← mulVec_mulVec, Lconst, mulVec_zero, Pi.zero_apply]
  rw [← sub_zero (((L G * L Gᶜ) *ᵥ x) i), ← hz]
  simp only [mulVec, dotProduct, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [h]
  rw [off G h]
  ring

private def E (G : SimpleGraph V) (x : V → ℝ) (i j : V) :=
  (w G i j - 1) * (x i - x j)^2

private def Q (G : SimpleGraph V) (x : V → ℝ) :=
  2 * (x ⬝ᵥ x) + (∑ i, ∑ j, E G x i j) / 2

private lemma Es (G : SimpleGraph V) (x : V → ℝ) (i j : V) :
    E G x i j = E G x j i := by rw [E, E, ws G i, sub_sq_comm]

private lemma Qc (G : SimpleGraph V) (x : V → ℝ) : Q Gᶜ x = Q G x := by
  have h : ∀ i j, E Gᶜ x i j = E G x i j := by
    intro i j
    by_cases e : i = j
    · simp [E, e]
    rw [E, E, wc G e]
  simp only [Q, h]

private lemma Qeq (G : SimpleGraph V) {x : V → ℝ} (h : ∑ i, x i = 0) :
    Q G x = x ⬝ᵥ (L G *ᵥ (L Gᶜ *ᵥ x)) - (Fintype.card V - 2 : ℝ) * (x ⬝ᵥ x) := by
  let f := fun i j => x i * ((w G i j - 1) * (x i - x j))
  have hE : ∀ i j, E G x i j = f i j + f j i := by
    intro i j
    unfold E f
    rw [ws G j i]
    ring
  have hr : ∀ i, ∑ j, f i j =
      x i * (L G *ᵥ (L Gᶜ *ᵥ x)) i - Fintype.card V * (x i * x i) := by
    intro i
    unfold f
    rw [← mul_sum, Krow]
    simp only [sub_mul, one_mul, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, h]
    ring
  simp only [Q, hE, sum_add_distrib]
  rw [sum_comm (f := fun i j => f j i)]
  simp only [hr, sum_sub_distrib, ← mul_sum, dotProduct]
  ring

private lemma root (n : ℕ) : tau n < 1 ∧ tau n * (n - tau n) = (n : ℝ) - 2 := by
  have hs := Real.sq_sqrt (show 0 ≤ ((n : ℝ) - 2)^2 + 4 by positivity)
  unfold tau
  constructor
  · nlinarith [Real.sqrt_nonneg (((n : ℝ) - 2)^2 + 4)]
  · nlinarith

private lemma small {n : ℕ} (hn : 4 ≤ n) {t : ℝ} (ht : t < tau n) :
    t * (n - t) < (n : ℝ) - 2 := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [(root n).2, mul_pos (sub_pos.mpr ht)
    (show 0 < (n : ℝ) - tau n - t by linarith [(root n).1])]

private def Low (G : SimpleGraph V) :=
  ∃ (x : V → ℝ) (t : ℝ), x ≠ 0 ∧ ∑ i, x i = 0 ∧ L G *ᵥ x = t • x ∧
    t < tau (Fintype.card V)

private def Two (G : SimpleGraph V) :=
  ∀ f : (V → ℝ) →ₗ[ℝ] ℝ, ∃ x, f x = 0 ∧ Q G x < 0

private lemma Two.rev (h : Two G) : Two Gᶜ := by
  intro f
  obtain ⟨x, h1, h2⟩ := h f
  exact ⟨x, h1, by rwa [Qc]⟩

private lemma selfPos {x : V → ℝ} (h : x ≠ 0) : 0 < x ⬝ᵥ x :=
  lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg (x i))
    (Ne.symm (mt dotProduct_self_eq_zero.mp h))

-- Shifting the constant eigenvalue removes the constraint on the Rayleigh quotient.
private lemma bound (hn : 4 ≤ Fintype.card V) (hl : ¬Low G)
    (x : V → ℝ) (hx : ∑ i, x i = 0) :
    tau (Fintype.card V) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (L G *ᵥ x) := by
  let t := tau (Fintype.card V)
  let M : Matrix V V ℝ := L G + Matrix.of (fun _ _ => 1) - t • (1 : Matrix V V ℝ)
  have hm : M.IsHermitian := by
    apply isHermitian_iff_isSymm.mpr
    unfold M Matrix.IsSymm
    rw [transpose_sub, transpose_add, transpose_smul, transpose_one,
      show (L G)ᵀ = L G from G.isSymm_lapMatrix ℝ]
    rfl
  have he (y : V → ℝ) :
      M *ᵥ y = L G *ᵥ y + (fun _ => ∑ i, y i) - t • y := by
    unfold M
    rw [sub_mulVec, add_mulVec, smul_mulVec, one_mulVec]
    ext i
    simp [mulVec, dotProduct]
  have hp : M.PosSemidef := by
    apply hm.posSemidef_iff_eigenvalues_nonneg.mpr
    intro i
    change 0 ≤ hm.eigenvalues i
    by_contra! hneg
    let y := (hm.eigenvectorBasis i).ofLp
    have hy : y ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.mpr (hm.eigenvectorBasis.orthonormal.ne_zero i)
    have hmy : M *ᵥ y = hm.eigenvalues i • y := hm.mulVec_eigenvectorBasis i
    rw [he] at hmy
    have hs := congrArg (fun z : V → ℝ => ∑ j, z j) hmy
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib,
      sum_add_distrib, Lsum, sum_const, nsmul_eq_mul, card_univ, ← mul_sum] at hs
    have hn' : (4 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    have hy0 : ∑ j, y j = 0 := by
      have hpos : 0 < (Fintype.card V : ℝ) - t - hm.eigenvalues i := by
        unfold t
        linarith [(root (Fintype.card V)).1]
      apply (mul_eq_zero.mp (show ((Fintype.card V : ℝ) - t - hm.eigenvalues i) *
        (∑ j, y j) = 0 by linarith)).resolve_left hpos.ne'
    refine hl ⟨y, hm.eigenvalues i + t, hy, hy0, ?_, by unfold t; linarith⟩
    rw [hy0, show (fun _ : V => (0 : ℝ)) = 0 from rfl, add_zero] at hmy
    rw [add_smul, ← hmy, sub_add_cancel]
  have hh := hp.dotProduct_mulVec_nonneg x
  rw [star_trivial, he, hx, show (fun _ : V => (0 : ℝ)) = 0 from rfl, add_zero,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at hh
  exact sub_nonneg.mp hh

private lemma two_of_low (hn : 4 ≤ Fintype.card V) (h : Low G) (h' : Low Gᶜ) :
    Two G := by
  obtain ⟨x,t,hx,hz,he,ht⟩ := h
  obtain ⟨y,s,hy,hw,hf,hs⟩ := h'
  let n : ℝ := Fintype.card V
  have hn' : (4 : ℝ) ≤ n := by unfold n; exact_mod_cast hn
  have hc : L G *ᵥ y = (n-s) • y := by
    rw [Lcompl hw] at hf
    rw [sub_smul, ← hf, sub_sub_cancel]
  have hd : x ⬝ᵥ y = 0 := by
    have hh := Lsym G x y
    rw [hc, he, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hh
    have hpos : 0 < n-s-t := by linarith [(root (Fintype.card V)).1]
    exact (mul_eq_zero.mp (show (n-s-t)*(x ⬝ᵥ y) = 0 by linarith)).resolve_left hpos.ne'
  intro f
  obtain ⟨a,b,hab,hne⟩ : ∃ a b : ℝ, a * f x + b * f y = 0 ∧ (a ≠ 0 ∨ b ≠ 0) := by
    by_cases hf0 : f x = 0
    · exact ⟨1,0,by simp [hf0], Or.inl one_ne_zero⟩
    exact ⟨f y,-f x,by ring,Or.inr (neg_ne_zero.mpr hf0)⟩
  refine ⟨a • x + b • y, by simp [hab], ?_⟩
  have hz' : ∑ i, (a • x + b • y) i = 0 := by
    simp [sum_add_distrib, ← mul_sum, hz, hw]
  have hk : L Gᶜ *ᵥ x = (n-t) • x := by rw [Lcompl hz, he, sub_smul]
  have h1 : 0 < (n - 2 - t*(n-t)) * (x ⬝ᵥ x) := mul_pos (sub_pos.mpr (small hn ht)) (selfPos hx)
  have h2 : 0 < (n - 2 - s*(n-s)) * (y ⬝ᵥ y) := mul_pos (sub_pos.mpr (small hn hs)) (selfPos hy)
  have hh : 0 < a^2 * ((n - 2 - t*(n-t)) * (x ⬝ᵥ x)) +
      b^2 * ((n - 2 - s*(n-s)) * (y ⬝ᵥ y)) := by
    rcases hne with hne | hne <;> positivity
  rw [Qeq G hz']
  simp only [mulVec_add, mulVec_smul, hk, hf, he, hc, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm y x, hd]
  change _ - (n - 2) * _ < 0
  linarith only [hh]

section
omit [Fintype V]

private lemma Far.edge (h : Far Gᶜ a b) : G.Adj a b :=
  by_contra fun e => h.2.1 ⟨h.1, e⟩

private lemma Far.dom (h : Far Gᶜ a b) (k : V) : G.Adj a k ∨ G.Adj b k := by
  by_cases ha : a = k
  · exact Or.inr (ha ▸ h.edge.symm)
  by_cases hb : b = k
  · exact Or.inl (hb ▸ h.edge)
  by_contra! e
  exact h.2.2 k ⟨ha,e.1⟩ ⟨hb,e.2⟩

private lemma Far.sep (h : Far G i j) (d : Far Gᶜ a b) : i ≠ a := by
  rintro rfl
  exact (d.dom j).elim h.2.1 (fun e => h.2.2 b d.edge e.symm)

private lemma Far.flip (h : Far G i j) (d : Far Gᶜ a b) :
    G.Adj i a ↔ ¬G.Adj j a := by
  refine ⟨h.2.2 a, fun e => ?_⟩
  have ej := (d.dom j).resolve_left (fun f => e f.symm)
  exact ((d.dom i).resolve_right (fun f => h.2.2 b f.symm ej.symm)).symm

private lemma Far.other (h : Far G i j) (d : Far Gᶜ a b) :
    G.Adj i a ↔ ¬G.Adj i b := by
  refine ⟨fun e f => (d.dom j).elim (fun g => h.2.2 a e g.symm)
    (fun g => h.2.2 b f g.symm), fun e => ?_⟩
  exact ((d.dom i).resolve_right (fun f => e f.symm)).symm

end

private lemma four (h : Far G i j) (d : Far Gᶜ a b) : 4 ≤ Fintype.card V := by
  have hc := card_le_univ ({i,j,a,b} : Finset V)
  simpa [h.1, d.1, h.sep d, h.sep d.rev, h.rev.sep d, h.rev.sep d.rev] using hc

private lemma directed {T : Type} (s : Finset T) (f p : T → T → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, p i j + p j i ≤ f i j) :
    (∑ i ∈ s, ∑ j ∈ s, p i j) ≤ (∑ i ∈ s, ∑ j ∈ s, f i j) / 2 := by
  have hh := sum_le_sum (s := s) fun i hi => sum_le_sum (s := s) (h i hi)
  simp only [sum_add_distrib] at hh
  rw [sum_comm (f := fun i j => p j i)] at hh
  linarith

private lemma dominate (d : Far Gᶜ a b) (z : V → ℝ) (hz : ∑ i, z i = 0)
    (he : z a = z b) : z ⬝ᵥ z ≤ z ⬝ᵥ (L G *ᵥ z) := by
  let p := fun i j => if (i = a ∨ i = b) ∧ G.Adj i j then (z j - z a)^2 else 0
  have hh : ∀ i j, p i j + p j i ≤ if G.Adj i j then (z i - z j)^2 else 0 := by
    intro i j
    have ht (k : V) (e : k = a ∨ k = b) : z k = z a := by rcases e with rfl|rfl <;> simp [he]
    unfold p
    rw [G.adj_comm j i]
    by_cases h : G.Adj i j
    · simp only [h, and_true, ↓reduceIte]
      by_cases hi : i = a ∨ i = b <;> by_cases hj : j = a ∨ j = b
      · simp [hi, hj, ht i hi, ht j hj]
      · simp [hi, hj, ht i hi, sub_sq_comm (z a) (z j)]
      · simp [hi, hj, ht j hj]
      · simp [hi, hj, sq_nonneg]
    · simp [h]
  change _ ≤ z ⬝ᵥ (G.lapMatrix ℝ *ᵥ z)
  rw [← toLinearMap₂'_apply', lapMatrix_toLinearMap₂']
  refine le_trans ?_ (directed univ _ p (fun i _ j _ => hh i j))
  rw [sum_comm]
  calc
    _ ≤ ∑ i, (z i - z a)^2 := by
      simp only [dotProduct, sq, sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum,
        sum_const, nsmul_eq_mul, card_univ, hz]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card V)) (mul_self_nonneg (z a))]
    _ ≤ _ := by
      refine sum_le_sum fun i _ => ?_
      have hp (j : V) (_ : j ∈ (univ : Finset V)) : 0 ≤ p j i := by
        unfold p
        split <;> positivity
      rcases d.dom i with e|e
      · simpa [p, e] using single_le_sum hp (mem_univ a)
      · simpa [p, e] using single_le_sum hp (mem_univ b)

-- Every hyperplane meeting the negative cone forces a small eigenvalue on
-- each side. Test the shifted vector at the ends of a dominating edge.
private lemma getLow (hn : 4 ≤ Fintype.card V) (h : Two G) (d : Far G i j) :
    Low G := by
  by_contra hl
  let n : ℝ := Fintype.card V
  let t := tau (Fintype.card V)
  have hn' : 4 ≤ n := by unfold n; exact_mod_cast hn
  have ht : t < 1 := (root _).1
  let A := fun x : V → ℝ => L G *ᵥ x - t • x
  let f : (V → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => A x i - A x j
      map_add' := by intros; simp [A, mulVec_add, mul_add]; ring
      map_smul' := by intros; simp [A, mulVec_smul]; ring }
  obtain ⟨r,hr,hrq⟩ := h f
  let m := (∑ i, r i) / n
  let x := fun i => r i - m
  have hm : n * m = ∑ i, r i := mul_div_cancel₀ _ (by linarith : n ≠ 0)
  have hx : ∑ i, x i = 0 := by
    simp only [x, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    exact sub_eq_zero.mpr hm.symm
  have hq : Q G x < 0 := by
    have he : ∀ i j, E G x i j = E G r i j := by
      intros
      simp [E, x]
    have hxx : x ⬝ᵥ x ≤ r ⬝ᵥ r := by
      simp only [dotProduct, x, sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum,
        sum_const, nsmul_eq_mul, card_univ]
      nlinarith [mul_nonneg (show 0 ≤ n by linarith) (sq_nonneg m), congrArg (· * m) hm]
    unfold Q at hrq ⊢
    simp only [he]
    linarith
  let z := A x
  let y := L Gᶜ *ᵥ x - t • x
  have hz : ∑ k, z k = 0 := by simp [z, A, sum_sub_distrib, Lsum, ← mul_sum, hx]
  have hy : ∑ k, y k = 0 := by simp [y, sum_sub_distrib, Lsum, ← mul_sum, hx]
  have he : z i = z j := by
    change A r i - A r j = 0 at hr
    have hx' : x = r - (fun _ => m) := rfl
    simp only [z, A, hx', mulVec_sub, Lconst, sub_zero, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at hr ⊢
    linarith
  have hd := dominate (G := Gᶜ) (a := i) (b := j) (by rwa [compl_compl]) z hz he
  have hneg : z ⬝ᵥ y < 0 := by
    rw [Qeq G hx] at hq
    have hh : t * (n-t) = n - 2 := (root _).2
    change _ - (n - 2) * _ < 0 at hq
    rw [← hh, Lsym, Lcompl hx] at hq
    unfold z A y
    rw [Lcompl hx]
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      Lsym G x x] at hq ⊢
    unfold n at *
    linarith only [hq]
  have hc : L Gᶜ *ᵥ z - t • z = A y := by
    unfold z A y
    rw [mulVec_sub, mulVec_sub, mulVec_smul, mulVec_smul, mulVec_mulVec,
      mulVec_mulVec, Lcomm, smul_sub, smul_sub]
    abel
  have hzy : z + y = (n - 2*t) • x := by
    unfold z A y
    rw [Lcompl hx, sub_smul, mul_smul, two_smul]
    unfold n
    abel
  have hny : 0 ≤ y ⬝ᵥ (A y) := by
    unfold A
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    exact sub_nonneg.mpr (bound hn hl y hy)
  have hnz : 0 ≤ z ⬝ᵥ (A y) := by
    rw [← hc, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hp : 0 ≤ z ⬝ᵥ z := sum_nonneg fun k _ => mul_self_nonneg (z k)
    nlinarith
  have hp := add_nonneg hnz hny
  rw [← add_dotProduct, hzy, smul_dotProduct, smul_eq_mul,
    show x ⬝ᵥ A y = z ⬝ᵥ y by
      simp only [z, A, dotProduct_sub, sub_dotProduct, Lsym, smul_dotProduct, dotProduct_smul]] at hp
  exact (mul_neg_of_pos_of_neg (by linarith : 0 < n - 2*t) hneg).not_ge hp

private def Supp (G : SimpleGraph V) (i : V) := ∃ j, Far G i j
private def Leaf (G : SimpleGraph V) (i j : V) :=
  Far G i j ∧ ∀ k, Far G i k → k = j
private def Center (G : SimpleGraph V) (i : V) :=
  ∀ ⦃j k⦄, Far G j k → j = i ∨ k = i

section
omit [Fintype V]
private lemma Supp.disjoint (h : Supp G i) (h' : Supp Gᶜ a) : i ≠ a := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,h'⟩ := h'
  exact h.sep h'

private lemma Supp.cross (h : Supp G i) (d : Far Gᶜ a b) (e : ¬G.Adj i a) :
    Hit G i a b :=
  Or.inl ⟨e, (h.choose_spec.other d.rev).mpr e, d.edge⟩

private lemma Far.cross (h : Far G i j) (d : Supp Gᶜ a) (e : G.Adj i a) :
    Hit G i a j :=
  Or.inr ⟨e, ⟨h.1,h.2.1⟩, ⟨(h.rev.sep d.choose_spec).symm,
    fun g => h.2.2 a e g.symm⟩⟩
end

private lemma wone (ne : i ≠ j) (h : ¬Far G i j) (d : ¬Far Gᶜ i j) :
    1 ≤ w G i j := by
  obtain ⟨k,hk⟩ : ∃ k, Hit G i j k := by
    by_contra! hh
    by_cases e : G.Adj i j
    · exact d ⟨ne,fun f => f.2 e, fun k f g => hh k (.inr ⟨e,f,g⟩)⟩
    exact h ⟨ne,e,fun k f g => hh k (.inl ⟨e,f,g⟩)⟩
  unfold w
  apply le_trans _ (single_le_sum (f := fun k => if Hit G i j k then (1 : ℝ) else 0)
    (fun _ _ => by split <;> norm_num) (mem_univ k))
  simp [hk]

private lemma hits (s : Finset V) (h : ∀ k ∈ s, Hit G i j k) :
    (s.card : ℝ) ≤ w G i j := by
  unfold w
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun k => if Hit G i j k then (1 : ℝ) else 0)
    (subset_univ s) (fun _ _ _ => by split <;> norm_num)
  simpa [sum_congr (s₁ := s) (s₂ := s) (f := fun k => if Hit G i j k then (1 : ℝ) else 0)
    (g := fun _ => (1 : ℝ)) rfl (fun k hk => if_pos (h k hk))] using hh

private lemma wtwo (ne : a ≠ b) (h : Hit G i j a) (d : Hit G i j b) :
    2 ≤ w G i j := by
  have hh := hits (G := G) (i := i) (j := j) {a,b} (by simp [h,d])
  simpa [ne] using hh

private lemma extreme (hn : 4 ≤ Fintype.card V) (l : Low G) :
    ∃ (u v : V) (x : V → ℝ), Far G u v ∧ x v < x u ∧
      (∀ k, x v ≤ x k ∧ x k ≤ x u) ∧
      (∑ k, (w G u k * (x u - x k) + w G v k * (x k - x v))) <
        (Fintype.card V - 2 : ℝ) * (x u - x v) := by
  obtain ⟨x,t,hx,hz,he,ht⟩ := l
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u,_,hu⟩ := exists_max_image univ x univ_nonempty
  obtain ⟨v,_,hv⟩ := exists_min_image univ x univ_nonempty
  have hr (k : V) := And.intro (hv k (mem_univ k)) (hu k (mem_univ k))
  have hlt : x v < x u := by
    by_contra! e
    have hc : x = fun _ => x v := funext fun k => le_antisymm ((hr k).2.trans e) (hr k).1
    rw [hc, sum_const, nsmul_eq_mul, card_univ] at hz
    have hp : (0 : ℝ) < Fintype.card V := by positivity
    exact hx (hc.trans (funext fun _ => (mul_eq_zero.mp hz).resolve_left hp.ne'))
  have hp : t * (x u - x v) < x u - x v :=
    mul_lt_of_lt_one_left (sub_pos.mpr hlt) (ht.trans (root _).1)
  have h1 (k : V) (e : G.Adj u k) : x u - x k ≤ t * x u := by
    have hh := congrFun he u
    rw [Lrow, Pi.smul_apply, smul_eq_mul] at hh
    rw [← hh]
    apply le_trans _ (single_le_sum (fun j _ => ite_nonneg (sub_nonneg.mpr (hr j).2) le_rfl)
      (mem_univ k))
    simp [e]
  have h2 (k : V) (e : G.Adj v k) : t * x v ≤ x v - x k := by
    have hh := congrFun he v
    rw [Lrow, Pi.smul_apply, smul_eq_mul] at hh
    rw [← hh]
    rw [← sum_erase_add _ _ (mem_univ k), if_pos e]
    exact add_le_of_nonpos_left (sum_nonpos fun j _ => by
      split
      · exact sub_nonpos.mpr (hr j).1
      exact le_rfl)
  have hf : Far G u v := by
    refine ⟨fun e => hlt.ne (congrArg x e.symm), fun e => ?_, fun k f g => ?_⟩
    · linarith [h1 v e, h2 u e.symm]
    · linarith [h1 k f, h2 k g]
  refine ⟨u,v,x,hf,hlt,hr,?_⟩
  have hk (i : V) := Krow G x i
  have hk' (i : V) : ∑ k, w G i k * (x i - x k) =
      (Fintype.card V - t : ℝ) * (t * x i) := by
    rw [← hk, Lcompl hz, he, ← sub_smul, mulVec_smul, he]
    rfl
  simp_rw [show ∀ k, w G v k * (x k - x v) = -(w G v k * (x v - x k)) by intro; ring]
  rw [sum_add_distrib, sum_neg_distrib, hk', hk']
  linarith only [mul_lt_mul_of_pos_right (small hn ht) (sub_pos.mpr hlt)]

private def Many (G : SimpleGraph V) :=
  ∀ i j, Far G i j → ∃ k, k ≠ j ∧ Far G i k

private lemma Many.cross (m : Many G) (m' : Many Gᶜ) (s : Supp G i) (d : Supp Gᶜ a) :
    2 ≤ w G i a := by
  by_cases e : G.Adj i a
  · obtain ⟨j,h⟩ := s
    obtain ⟨k,ne,hk⟩ := m i j h
    exact wtwo ne (hk.cross d e) (h.cross d e)
  obtain ⟨b,h⟩ := d
  obtain ⟨k,ne,hk⟩ := m' a b h
  exact wtwo ne (s.cross hk e) (s.cross h e)

private def size (G : SimpleGraph V) : ℝ := ∑ i, if Supp G i then 1 else 0

private lemma size_lt (hn : 4 ≤ Fintype.card V) (l : Low G) (m : Many G) (m' : Many Gᶜ) :
    size Gᶜ < size G := by
  obtain ⟨u,v,x,h,hlt,hr,hk⟩ := extreme hn l
  let D := x u - x v
  let c := fun k => (1 : ℝ) - (if Supp G k then 1 else 0) + (if Supp Gᶜ k then 1 else 0)
  have aux {i j k : V} (f : Far G i j) : c k ≤ w G i k := by
    have s : Supp G i := ⟨j,f⟩
    by_cases e : Supp Gᶜ k
    · have en : ¬Supp G k := fun a => a.disjoint e rfl
      simpa [c,e,en,one_add_one_eq_two] using m.cross m' s e
    by_cases d : Supp G k
    · simpa [c,e,d] using wn G i k
    simpa [c,e,d] using wone (G := G) (i := i) (j := k)
      (fun eq => d (eq ▸ s)) (fun a => d ⟨i,a.rev⟩) (fun a => e ⟨i,a.rev⟩)
  have hsum : (∑ k, c k * D) < (Fintype.card V - 2 : ℝ) * D := by
    refine lt_of_le_of_lt (sum_le_sum fun k _ => ?_) hk
    have ha := mul_le_mul_of_nonneg_right (aux (k := k) h) (sub_nonneg.mpr (hr k).2)
    have hb := mul_le_mul_of_nonneg_right (aux (k := k) h.rev) (sub_nonneg.mpr (hr k).1)
    unfold D
    linarith
  rw [← sum_mul] at hsum
  have hh := lt_of_mul_lt_mul_right hsum (sub_nonneg.mpr hlt.le)
  simp only [c, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, mul_one] at hh
  unfold size
  linarith

private lemma more (hn : 4 ≤ Fintype.card V) (l : Low G) (h : Far G i j) :
    ∃ k, Supp G k ∧ k ≠ i ∧ k ≠ j := by
  by_contra! ha
  obtain ⟨u,v,x,hf,hlt,hr,hk⟩ := extreme hn l
  have hh {r s k : V} (f : Far G r s) (e : k ≠ i) (d : k ≠ j) : 1 ≤ w G r k := by
    have ns : ¬Supp G k := fun g => d (ha k g e)
    exact wone (fun eq => ns ⟨s,eq ▸ f⟩) (fun a => ns ⟨r,a.rev⟩) (fun a => f.sep a rfl)
  have he : (∑ k, ((x u - x v) - (if i = k then x u - x v else 0) -
      (if j = k then x u - x v else 0))) < (Fintype.card V - 2 : ℝ) * (x u - x v) := by
    refine lt_of_le_of_lt (sum_le_sum fun k _ => ?_) hk
    have hp := sub_nonneg.mpr (hr k).2
    have hq := sub_nonneg.mpr (hr k).1
    by_cases e : k = i ∨ k = j
    · have hu := mul_nonneg (wn G u k) hp
      have hv := mul_nonneg (wn G v k) hq
      rcases e with rfl|rfl <;> simp [h.1,h.1.symm] <;> linarith
    push Not at e
    simp only [if_neg e.1.symm, if_neg e.2.symm]
    linarith [mul_le_mul_of_nonneg_right (hh hf e.1 e.2) hp,
      mul_le_mul_of_nonneg_right (hh hf.rev e.1 e.2) hq]
  simp [sum_sub_distrib] at he
  linarith

-- Split off the vertices D. For retained pairs, only the witnesses in D
-- disappear from the weight.
private def subG (G : SimpleGraph V) (S : Finset V) : SimpleGraph S :=
  G.comap Subtype.val

omit [Fintype V] in
private lemma resFar (h : Far G i j) {S : Finset V} (hi : i ∈ S) (hj : j ∈ S) :
    Far (subG G S) ⟨i,hi⟩ ⟨j,hj⟩ :=
  ⟨fun e => h.1 (congrArg Subtype.val e),h.2.1,fun k => h.2.2 k.val⟩

omit [Fintype V] in
private lemma subGc (G : SimpleGraph V) (S : Finset V) :
    subG Gᶜ S = (subG G S)ᶜ := by
  ext u v
  simp only [subG, comap_adj, compl_adj, ne_eq, Subtype.ext_iff]

private def loss (G : SimpleGraph V) (D : Finset V) (x : V → ℝ) (i j : V) :=
  (∑ k ∈ D, if Hit G i j k then (1 : ℝ) else 0) * (x i - x j)^2

private lemma restrictQ (G : SimpleGraph V) (D : Finset V) (x : V → ℝ) :
    Q G x = Q (subG G Dᶜ) (fun k => x k.val) +
      (2 * (∑ i ∈ D, x i * x i) + (∑ i ∈ D, ∑ j ∈ D, E G x i j) / 2 +
       (∑ i ∈ D, ∑ j ∈ Dᶜ, E G x i j) +
       (∑ i ∈ Dᶜ, ∑ j ∈ Dᶜ, loss G D x i j) / 2) := by
  have sr (f : V → ℝ) : ∑ i : ↥(Dᶜ : Finset V), f i.val = ∑ i ∈ Dᶜ, f i :=
    (sum_subtype _ (fun _ => Iff.rfl) f).symm
  have he (i j : ↥(Dᶜ : Finset V)) :
      E (subG G Dᶜ) (fun k => x k.val) i j = E G x i j - loss G D x i j := by
    have hw : w (subG G Dᶜ) i j =
        ∑ k ∈ Dᶜ, if Hit G i j k then (1 : ℝ) else 0 := by
      rw [← sr]
      unfold w
      refine sum_congr rfl fun k _ => ?_
      simp only [Hit, subG, comap_adj, compl_adj, ne_eq, Subtype.ext_iff]
    rw [E, hw, E, loss, w, ← sum_add_sum_compl D]
    ring
  have hsum :
      (∑ i, ∑ j, E (subG G Dᶜ) (fun k => x k.val) i j) =
      ∑ i ∈ Dᶜ, ∑ j ∈ Dᶜ, (E G x i j - loss G D x i j) := by
    rw [← sr]
    exact sum_congr rfl fun i _ => by rw [← sr]; exact sum_congr rfl fun j _ => he i j
  have hx : (∑ i ∈ Dᶜ, ∑ j ∈ D, E G x i j) = ∑ i ∈ D, ∑ j ∈ Dᶜ, E G x i j := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => Es G x i j
  have hd : (∑ i, ∑ j, E G x i j) = (∑ i ∈ D, ∑ j ∈ D, E G x i j) +
      2 * (∑ i ∈ D, ∑ j ∈ Dᶜ, E G x i j) + (∑ i ∈ Dᶜ, ∑ j ∈ Dᶜ, E G x i j) := by
    rw [← sum_add_sum_compl D]
    simp_rw [← sum_add_sum_compl D (E G x _), sum_add_distrib, hx]
    ring
  unfold Q dotProduct
  rw [hd, hsum, sr (fun i => x i * x i), ← sum_add_sum_compl D (fun i => x i * x i)]
  simp only [sum_sub_distrib]
  ring

private structure Minimal (G : SimpleGraph V) : Prop where
  two : Two G
  has : ∃ i j, Far G i j
  opp : ∃ a b, Far Gᶜ a b
  ih : ∀ {W : Type} [Fintype W] (H : SimpleGraph W), Fintype.card W < Fintype.card V →
    (∃ i j, Far H i j) → (∃ a b, Far Hᶜ a b) → ¬Two H

private lemma Minimal.rev (m : Minimal G) : Minimal Gᶜ :=
  ⟨m.two.rev,m.opp,by rw [compl_compl]; exact m.has,m.ih⟩

private lemma Minimal.order (m : Minimal G) : 4 ≤ Fintype.card V := by
  obtain ⟨_,_,h⟩ := m.has
  obtain ⟨_,_,d⟩ := m.opp
  exact four h d

private lemma Minimal.low (m : Minimal G) : Low G := by
  obtain ⟨_,_,h⟩ := m.has
  exact getLow m.order m.two h

private lemma Minimal.shrink (m : Minimal G) (D : Finset V) (hd : D.Nonempty)
    (hs : ∀ k ∈ D, Supp G k)
    (hf : ∃ i j, Far G i j ∧ i ∉ D ∧ j ∉ D)
    (hq : ∀ x : V → ℝ, 0 ≤ 2 * (∑ i ∈ D, x i * x i) +
      (∑ i ∈ D, ∑ j ∈ D, E G x i j) / 2 + (∑ i ∈ D, ∑ j ∈ Dᶜ, E G x i j) +
      (∑ i ∈ Dᶜ, ∑ j ∈ Dᶜ, loss G D x i j) / 2) : False := by
  obtain ⟨i,j,h,hi,hj⟩ := hf
  obtain ⟨a,b,d⟩ := m.opp
  obtain ⟨k,hk⟩ := hd
  have hc : Fintype.card ↥(Dᶜ : Finset V) < Fintype.card V :=
    Fintype.card_subtype_lt (x := k) (by simpa using hk)
  apply m.ih (subG G Dᶜ) hc
  · exact ⟨_,_,resFar h (mem_compl.mpr hi) (mem_compl.mpr hj)⟩
  · rw [← subGc]
    exact ⟨_,_,resFar d (mem_compl.mpr (fun e => (hs a e).disjoint ⟨b,d⟩ rfl))
      (mem_compl.mpr (fun e => (hs b e).disjoint ⟨a,d.rev⟩ rfl))⟩
  intro f
  let r : (V → ℝ) →ₗ[ℝ] (↥(Dᶜ : Finset V) → ℝ) :=
    { toFun := fun x i => x i.val, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  obtain ⟨x,hx,hn⟩ := m.two (f.comp r)
  rw [restrictQ G D] at hn
  exact ⟨fun k => x k.val,hx,by linarith only [hn,hq x]⟩

private lemma Leaf.nonneg (h : Leaf G i j) (x : V → ℝ) {k : V} (e : k ≠ j) :
    0 ≤ E G x i k := by
  by_cases d : i = k
  · simp [E,d]
  exact mul_nonneg (sub_nonneg.mpr (wone d (fun f => e (h.2 k f))
    (fun f => h.1.sep f rfl))) (sq_nonneg _)

private lemma Emin (G : SimpleGraph V) (x : V → ℝ) (i j : V) :
    -(x i - x j)^2 ≤ E G x i j := by
  unfold E
  linarith only [mul_nonneg (wn G i j) (sq_nonneg (x i - x j))]

private lemma Minimal.noPair (m : Minimal G) (h : Leaf G i j) (h' : Leaf G j i) :
    False := by
  obtain ⟨k,⟨l,hkl⟩,ki,kj⟩ := more m.order m.low h.1
  have li : l ≠ i := by rintro rfl; exact kj (h.2 k hkl.rev)
  have lj : l ≠ j := by rintro rfl; exact ki (h'.2 k hkl.rev)
  apply m.shrink {i,j} (by simp)
  · intro r hr
    simp at hr
    rcases hr with rfl|rfl
    · exact ⟨_,h.1⟩
    exact ⟨_,h'.1⟩
  · exact ⟨k,l,hkl,by simp [ki,kj],by simp [li,lj]⟩
  intro x
  have hc : 0 ≤ ∑ r ∈ ({i,j} : Finset V), ∑ s ∈ ({i,j} : Finset V)ᶜ, E G x r s := by
    refine sum_nonneg fun r hr => sum_nonneg fun s hs => ?_
    simp at hr hs
    rcases hr with rfl|rfl
    · exact h.nonneg x hs.2
    exact h'.nonneg x hs.1
  refine add_nonneg (add_nonneg ?_ hc) (div_nonneg (sum_nonneg fun r _ =>
    sum_nonneg fun s _ => mul_nonneg (sum_nonneg fun k _ => by split <;> norm_num)
      (sq_nonneg _)) (by norm_num))
  have he (k : V) : E G x k k = 0 := by simp [E]
  simp only [sum_pair h.1.1, he]
  nlinarith only [Emin G x i j,Emin G x j i,sq_nonneg (x i + x j)]

private def Bridge (G : SimpleGraph V) (i j a : V) :=
  G.Adj j a ∧ ¬G.Adj i a ∧ 2 ≤ w G i a

private lemma Minimal.unique (m : Minimal G) (h : Leaf G i j)
    (p : Bridge G i j a) (q : Bridge G i j b) : a = b := by
  by_contra ne
  have ia : i ≠ a := by rintro rfl; exact h.1.2.1 p.1.symm
  have ib : i ≠ b := by rintro rfl; exact h.1.2.1 q.1.symm
  have ja := p.1.ne
  have jb := q.1.ne
  have ij := h.1.1
  apply m.shrink {i} (by simp)
  · simpa using (show Supp G i from ⟨_,h.1⟩)
  · obtain ⟨r,⟨s,hs⟩,ri,rj⟩ := more m.order m.low h.1
    have si : s ≠ i := by rintro rfl; exact rj (h.2 r hs.rev)
    exact ⟨r,s,hs,by simp [ri],by simp [si]⟩
  intro x
  let S : Finset V := ({i} : Finset V)ᶜ
  have hj : j ∈ S := by simp [S,ij.symm]
  have ha : a ∈ S := by simp [S,ia.symm]
  have hb : b ∈ S := by simp [S,ib.symm]
  have hu : -(x i - x j)^2 + (x i - x a)^2 + (x i - x b)^2 ≤ ∑ k ∈ S, E G x i k := by
    have hs : ({j,a,b} : Finset V) ⊆ S := by
      intro k hk
      simp at hk
      rcases hk with rfl|rfl|rfl <;> assumption
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
      (fun k _ e => h.nonneg x (fun eq => e (by simp [eq]))))
    rw [sum_insert (by simp [ja,jb]), sum_pair ne]
    have aux {k : V} (e : Bridge G i j k) : (x i - x k)^2 ≤ E G x i k := by
      unfold E
      exact le_mul_of_one_le_left (sq_nonneg _) (by linarith [e.2.2])
    linarith only [aux p,aux q,Emin G x i j]
  let f := fun r s => if r = j then
    (if s = a then (x j - x a)^2 else 0) + (if s = b then (x j - x b)^2 else 0) else 0
  have hf : ∀ r ∈ S, ∀ s ∈ S, f r s + f s r ≤ loss G {i} x r s := by
    have hi {k : V} (e : Bridge G i j k) (en : i ≠ k) : Hit G j k i ∧ Hit G k j i := by
      have d : Gᶜ.Adj k i := ⟨en.symm,fun g => e.2.1 g.symm⟩
      have c : Gᶜ.Adj j i := ⟨ij.symm,h.1.rev.2.1⟩
      exact ⟨Or.inr ⟨e.1,c,d⟩, Or.inr ⟨e.1.symm,d,c⟩⟩
    have hp := hi p ia
    have hq := hi q ib
    have hn (r s : V) : 0 ≤ loss G {i} x r s := by
      simp only [loss, sum_singleton]
      split <;> positivity
    intro r _ s _
    by_cases er : r = j
    · subst r
      by_cases es : s = a ∨ s = b
      · rcases es with rfl|rfl <;> rw [loss, sum_singleton] <;>
          simp [f,hp.1,hq.1,ja.symm,jb.symm,ne,Ne.symm ne]
      push Not at es
      simpa [f,es.1,es.2,ja,jb] using hn j s
    by_cases es : s = j
    · subst s
      by_cases e : r = a ∨ r = b
      · rcases e with rfl|rfl <;> rw [loss, sum_singleton] <;>
          simp [f,hp.2,hq.2,er,ne,Ne.symm ne,sub_sq_comm (x j)]
      push Not at e
      simpa [f,er,e.1,e.2] using hn r j
    simpa [f,er,es] using hn r s
  have hl := directed S _ f hf
  have hs : (∑ r ∈ S, ∑ s ∈ S, f r s) = (x j - x a)^2 + (x j - x b)^2 := by
    rw [sum_eq_single_of_mem j hj (fun r _ e => by simp [f,e])]
    simp [f,sum_add_distrib,ha,hb]
  rw [hs] at hl
  simp only [sum_singleton, show E G x i i = 0 by simp [E]]
  change 0 ≤ 2 * _ + _ + (∑ k ∈ S, E G x i k) + (∑ r ∈ S, ∑ s ∈ S, loss G {i} x r s) / 2
  nlinarith only [hu,hl,sq_nonneg (x i),sq_nonneg (x i + x j - 2*x a),
    sq_nonneg (x i + x j - 2*x b)]

-- A light pair has just one common neighbor. Its second endpoint is
-- necessarily a leaf of the opposite distance graph.
private def Light (G : SimpleGraph V) (i b : V) :=
  Supp G i ∧ Supp Gᶜ b ∧ ¬G.Adj i b ∧ w G i b < 2

private lemma Light.leaf (p : Light G i b) (d : Far Gᶜ b a) : Leaf Gᶜ b a := by
  refine ⟨d,fun k f => ?_⟩
  by_contra e
  exact p.2.2.2.not_ge (wtwo e (p.1.cross f p.2.2.1) (p.1.cross d p.2.2.1))

private lemma Light.only (p : Light G i b) (d : Far Gᶜ b a) {v : V}
    (e : G.Adj b v) (ne : v ≠ a) : ¬G.Adj i v := by
  intro g
  exact p.2.2.2.not_ge (wtwo ne (Or.inl ⟨p.2.2.1,g,e⟩) (p.1.cross d p.2.2.1))

private lemma Minimal.light (m : Minimal G) (h : Leaf G i j)
    (nc : ¬∃ b, Center Gᶜ b) : ∃ b, Light G i b := by
  by_contra! hl
  have aux {b : V} (d : Supp Gᶜ b) (e : ¬G.Adj i b) : Bridge G i j b := by
    refine ⟨by_contra fun f => e ((h.1.flip d.choose_spec).mpr f),e,?_⟩
    exact le_of_not_gt fun g => hl b ⟨⟨_,h.1⟩,d,e,g⟩
  have pick {a b : V} (d : Far Gᶜ a b) : Bridge G i j a ∨ Bridge G i j b := by
    by_cases e : G.Adj i a
    · exact Or.inr (aux ⟨_,d.rev⟩ ((h.1.other d).mp e))
    exact Or.inl (aux ⟨_,d⟩ e)
  obtain ⟨a,b,d⟩ := m.opp
  obtain ⟨k,hk⟩ : ∃ k, Bridge G i j k := (pick d).elim (fun g => ⟨_,g⟩) (fun g => ⟨_,g⟩)
  refine nc ⟨k,fun r s f => ?_⟩
  exact (pick f).imp (fun g => m.unique h g hk) (fun g => m.unique h g hk)

-- Two successive light pairs would make the first leaf and its partner
-- an isolated edge. Hence all edges on that side have a common endpoint.
private lemma Minimal.center (m : Minimal G) (h : Leaf G i j) (p : Light G i b) :
    Center G j := by
  obtain ⟨a,d⟩ := p.2.1
  have hb := p.leaf d
  have aux {v : V} (s : Supp G v) (e : G.Adj v b) : Bridge Gᶜ b a v := by
    have vb := s.disjoint p.2.1
    have va := s.disjoint ⟨_,d.rev⟩
    have iv : i ≠ v := fun eq => p.2.2.1 (eq.symm ▸ e)
    have ni := p.only d e.symm va
    refine ⟨⟨va.symm,fun g => (s.choose_spec.other d).mp e g.symm⟩,
      fun g => g.2 e.symm,?_⟩
    rw [wc G vb.symm, ws]
    obtain ⟨u,f⟩ := s
    by_cases eq : i = u
    · subst u
      have ev := h.2 v f.rev
      subst v
      by_contra! hw
      apply m.noPair h
      refine ⟨f,fun k g => ?_⟩
      by_contra ne
      exact hw.not_ge (wtwo ne (g.cross p.2.1 e) (f.cross p.2.1 e))
    exact wtwo eq (Or.inr ⟨e,⟨iv.symm,fun g => ni g.symm⟩,
      ⟨(h.1.sep d).symm,fun g => p.2.2.1 g.symm⟩⟩) (f.cross p.2.1 e)
  have hj := aux (v := j) ⟨_,h.1.rev⟩ ((h.1.rev.flip d).mpr p.2.2.1)
  intro r s f
  by_cases e : G.Adj r b
  · exact Or.inl (m.rev.unique hb (aux ⟨_,f⟩ e) hj)
  exact Or.inr (m.rev.unique hb (aux ⟨_,f.rev⟩ ((f.rev.flip d).mpr e)) hj)

private lemma Minimal.oneStar (m : Minimal G) : ∃ a, Center G a ∨ Center Gᶜ a := by
  have aux {W : Type} [Fintype W] {H : SimpleGraph W} (n : Minimal H)
      (h : ¬Many H) : ∃ a, Center H a ∨ Center Hᶜ a := by
    unfold Many at h
    push Not at h
    obtain ⟨i,j,f,h⟩ := h
    have hh : Leaf H i j := ⟨f,fun k e => by_contra fun g => h k g e⟩
    by_cases hc : ∃ b, Center Hᶜ b
    · exact ⟨_,.inr hc.choose_spec⟩
    obtain ⟨b,p⟩ := n.light hh hc
    exact ⟨_,.inl (n.center hh p)⟩
  by_cases h : Many G
  · have h' : ¬Many Gᶜ := by
      intro d
      have hh := size_lt m.rev.order m.rev.low d (by rwa [compl_compl])
      rw [compl_compl] at hh
      exact hh.not_ge (size_lt m.order m.low h d).le
    obtain ⟨a,d⟩ := aux m.rev h'
    rw [compl_compl] at d
    exact ⟨a,d.symm⟩
  exact aux m h

-- A star on one side forces a star on the other.
private lemma Minimal.otherStar (m : Minimal G) (ca : Center Gᶜ a) : ∃ u, Center G u := by
  by_contra nc
  obtain ⟨r,s,hrs⟩ := m.opp
  obtain ⟨b,d⟩ : ∃ b, Far Gᶜ b a := by
    rcases ca hrs with rfl|rfl
    · exact ⟨_,hrs.rev⟩
    exact ⟨_,hrs⟩
  have hb : Leaf Gᶜ b a := ⟨d,fun k e => (ca e).resolve_left d.1⟩
  obtain ⟨c,dc,cb⟩ : ∃ c, Far Gᶜ c a ∧ c ≠ b := by
    by_contra! e
    exact m.rev.noPair hb ⟨d.rev,fun k g => e k g.rev⟩
  obtain ⟨v,hv⟩ := m.rev.light hb (by rwa [compl_compl])
  obtain ⟨u,f⟩ := hv.2.1
  have lv := hv.leaf f
  rw [compl_compl] at f lv
  have vb := f.sep d
  have ev : G.Adj v b := by_contra fun e => hv.2.2.1 ⟨vb.symm,fun g => e g.symm⟩
  have na := (f.other d).mp ev
  have eb := (f.other dc).mpr na
  have ha : Bridge G v u a :=
    ⟨(f.rev.flip d.rev).mpr na,na,wtwo cb
      (Or.inl ⟨na,eb,dc.edge.symm⟩) (Or.inl ⟨na,ev,d.edge.symm⟩)⟩
  have un {t : V} (st : Supp G t) (et : G.Adj t b) : ¬G.Adj u t := by
    intro g
    have nt : ¬G.Adj v t := fun e => f.2.2 t e g
    have ect := (st.choose_spec.other dc).mpr ((st.choose_spec.other d).mp et)
    have ht : Bridge G v u t :=
      ⟨g,nt,wtwo cb (Or.inl ⟨nt,eb,ect⟩) (Or.inl ⟨nt,ev,et⟩)⟩
    exact st.disjoint ⟨_,d.rev⟩ (m.unique lv ht ha)
  have ex : ∃ r t, Far G r t ∧ ¬G.Adj r b ∧ r ≠ u := by
    by_contra! e
    apply nc
    refine ⟨u,fun r t g => ?_⟩
    by_cases er : G.Adj r b
    · exact Or.inr (e t r g.rev ((g.flip d).mp er))
    exact Or.inl (e r t g er)
  obtain ⟨r,t,g,nr,ru⟩ := ex
  have rv : G.Adj r v := by
    by_contra e
    have ne : r ≠ v := fun eq => nr (eq.symm ▸ ev)
    exact hv.only (by rwa [compl_compl]) ⟨ne.symm,fun q => e q.symm⟩ ru
      ⟨(g.sep d).symm,fun q => nr q.symm⟩
  have aux {k : V} (h : Far G r k) : Bridge Gᶜ b a k := by
    have ek := (h.rev.flip d).mpr nr
    have nu := un ⟨_,h.rev⟩ ek
    have nb := (f.flip d).mp ev
    refine ⟨⟨(h.rev.sep d.rev).symm,fun e => (h.rev.other d).mp ek e.symm⟩,
      fun e => e.2 ek.symm,?_⟩
    rw [wc G (h.rev.sep d).symm, ws]
    exact wtwo ru (h.rev.cross ⟨_,d⟩ ek)
      (Or.inr ⟨ek,⟨fun eq => nb (eq ▸ ek),fun e => nu e.symm⟩,
        ⟨(f.rev.sep d).symm,fun e => nb e.symm⟩⟩)
  have lr : Leaf G r t := ⟨g,fun k h => m.rev.unique hb (aux h) (aux g)⟩
  have br {z : V} (dz : Far Gᶜ z a) (ez : G.Adj v z) : Bridge G r t z := by
    have nz := (g.other dz.rev).mp ((g.other d.rev).mpr nr)
    exact ⟨(g.rev.flip dz).mpr nz,nz,wtwo (f.sep d.rev)
      (Or.inl ⟨nz,rv,ez.symm⟩) (Supp.cross ⟨_,g⟩ dz nz)⟩
  exact cb (m.unique lr (br dc eb) (br d ev))

-- When the two distance graphs are stars, retain the rows at their
-- centers. All entries off these two rows and columns contribute squares.
private lemma starRows {u : V} (cu : Center G u) (ca : Center Gᶜ a)
    (ua : u ≠ a) (x : V → ℝ) :
    2 * (x u * x u + x a * x a) + E G x u a +
      (∑ i ∈ ({u,a} : Finset V)ᶜ, (2 * (x i * x i) + E G x u i + E G x a i)) ≤
      Q G x := by
  let D : Finset V := {u,a}
  have hn : 0 ≤ ∑ i ∈ Dᶜ, ∑ j ∈ Dᶜ, E G x i j := by
    refine sum_nonneg fun i hi => sum_nonneg fun j hj => ?_
    by_cases e : i = j
    · simp [E,e]
    simp [D] at hi hj
    exact mul_nonneg (sub_nonneg.mpr (wone e
      (fun h => (cu h).elim hi.1 hj.1) (fun h => (ca h).elim hi.2 hj.2))) (sq_nonneg _)
  have hd : (∑ i, ∑ j, E G x i j) =
      (∑ i ∈ D, ∑ j ∈ D, E G x i j) + 2 * (∑ i ∈ D, ∑ j ∈ Dᶜ, E G x i j) +
      (∑ i ∈ Dᶜ, ∑ j ∈ Dᶜ, E G x i j) := by
    have he : (∑ i ∈ Dᶜ, ∑ j ∈ D, E G x i j) = ∑ i ∈ D, ∑ j ∈ Dᶜ, E G x i j := by
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => Es G x i j
    rw [← sum_add_sum_compl D]
    simp_rw [← sum_add_sum_compl D (E G x _), sum_add_distrib, he]
    ring
  have he (i : V) : E G x i i = 0 := by simp [E]
  unfold Q dotProduct
  rw [hd, ← sum_add_sum_compl D (fun i => x i * x i)]
  simp only [D, sum_pair ua, he, Es G x a u, sum_add_distrib, ← mul_sum] at hn ⊢
  linarith only [hn]

private lemma Minimal.notStars (m : Minimal G) {u : V}
    (cu : Center G u) (ca : Center Gᶜ a) (edge : G.Adj u a) : False := by
  let S : Finset V := ({u,a} : Finset V)ᶜ
  let P := S.filter (Far G u)
  let R := S.filter (Far Gᶜ a)
  let k : ℝ := P.card
  let l : ℝ := R.card
  have su : Supp G u := by
    obtain ⟨i,j,h⟩ := m.has
    rcases cu h with e|e
    · exact ⟨j,e ▸ h⟩
    exact ⟨i,e ▸ h.rev⟩
  have sa : Supp Gᶜ a := by
    obtain ⟨i,j,h⟩ := m.opp
    rcases ca h with e|e
    · exact ⟨j,e ▸ h⟩
    exact ⟨i,e ▸ h.rev⟩
  have hl : 0 < l := by
    obtain ⟨b,d⟩ := sa
    have hb : b ∈ R := mem_filter.mpr ⟨by simp [S,d.1.symm,(su.disjoint ⟨_,d.rev⟩).symm],d⟩
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨_,hb⟩)
  have hu : k ≤ w G u a :=
    hits P fun i hi => (mem_filter.mp hi).2.cross sa edge
  have hv {v : V} (h : Far G u v) : l ≤ w G a v := by
    rw [ws]
    exact hits R fun b hb => Supp.cross ⟨_,h.rev⟩ (mem_filter.mp hb).2
      ((h.flip sa.choose_spec).mp edge)
  -- Eliminate the leaf coordinates by completing squares; choose the
  -- hyperplane according to which star is larger.
  let ev (i : V) : (V → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  let f : (V → ℝ) →ₗ[ℝ] ℝ :=
    if k ≤ l then ev a else ev u + ev a
  obtain ⟨x,hx,hq⟩ := m.two f
  let X := x u
  let Y := x a
  let C := -(l+1)*X^2 + 2*(l-1)*X*Y + (l-1)*Y^2
  have hp : 0 ≤ (l-k) * ((X+Y)^2 - 2*l*Y^2) := by
    by_cases e : k ≤ l
    · have hy : Y = 0 := by simpa [f,ev,e,Y] using hx
      rw [hy]
      simp only [add_zero, zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero]
      exact mul_nonneg (sub_nonneg.mpr e) (sq_nonneg _)
    have hxy : X+Y = 0 := by simpa [f,ev,e,X,Y] using hx
    rw [hxy]
    apply mul_nonneg_of_nonpos_of_nonpos (by linarith)
    simp only [zero_pow (by decide : 2 ≠ 0),zero_sub]
    exact neg_nonpos.mpr (by positivity)
  have hc {i : V} (hi : i ∈ S) :
      (if Far G u i then C else 0) + (if Far Gᶜ a i then -(2*l*Y^2) else 0) ≤
      l * (2 * (x i * x i) + E G x u i + E G x a i) := by
    simp [S] at hi
    have un (h : ¬Far G u i) : 0 ≤ E G x u i :=
      mul_nonneg (sub_nonneg.mpr (wone (Ne.symm hi.1) h (fun g => su.disjoint ⟨_,g⟩ rfl)))
        (sq_nonneg _)
    have an (h : ¬Far Gᶜ a i) : 0 ≤ E G x a i :=
      mul_nonneg (sub_nonneg.mpr (wone (Ne.symm hi.2)
        (fun g => g.sep sa.choose_spec rfl) h)) (sq_nonneg _)
    by_cases h : Far G u i
    · have d : ¬Far Gᶜ a i := fun g => h.rev.sep g.rev rfl
      rw [if_pos h,if_neg d,add_zero]
      have hh : (l-1)*(Y-x i)^2 ≤ E G x a i :=
        mul_le_mul_of_nonneg_right (sub_le_sub_right (hv h) 1) (sq_nonneg _)
      have he := mul_le_mul_of_nonneg_left (add_le_add (Emin G x u i) hh) hl.le
      unfold C X Y
      unfold Y at he
      linarith only [he, sq_nonneg (l*x i + x u - (l-1)*x a)]
    rw [if_neg h,zero_add]
    by_cases d : Far Gᶜ a i
    · rw [if_pos d]
      have he : -(2*Y^2) ≤ 2*(x i*x i) + E G x u i + E G x a i := by
        unfold Y
        linarith only [Emin G x a i,un h,sq_nonneg (x i + x a)]
      linarith only [mul_le_mul_of_nonneg_left he hl.le]
    rw [if_neg d]
    exact mul_nonneg hl.le (add_nonneg (add_nonneg
      (mul_nonneg (by norm_num) (mul_self_nonneg _)) (un h)) (an d))
  have hs := sum_le_sum (s := S) fun i hi => hc hi
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, ← mul_sum] at hs
  have ht : (k-1)*(X-Y)^2 ≤ E G x u a :=
    mul_le_mul_of_nonneg_right (sub_le_sub_right hu 1) (sq_nonneg _)
  have hh := mul_neg_of_pos_of_neg hl ((starRows cu ca edge.ne x).trans_lt hq)
  unfold C at hs
  simp only [k,l,X,Y,P,R,S] at hs ht hh hp hl
  linarith only [hs, mul_le_mul_of_nonneg_left ht hl.le, hh, hp]

private lemma Minimal.impossible (m : Minimal G) : False := by
  obtain ⟨u,cu⟩ : ∃ u, Center G u := by
    obtain ⟨z,h|h⟩ := m.oneStar
    · exact ⟨z,h⟩
    exact m.otherStar h
  obtain ⟨a,ca⟩ := m.rev.otherStar (by rwa [compl_compl] : Center Gᶜᶜ u)
  by_cases e : G.Adj u a
  · exact m.notStars cu ca e
  obtain ⟨i,j,h⟩ := m.has
  obtain ⟨r,s,d⟩ := m.opp
  have ua : u ≠ a := by
    rcases cu h with rfl|rfl <;> rcases ca d with rfl|rfl
    · exact h.sep d
    · exact h.sep d.rev
    · exact h.rev.sep d
    · exact h.rev.sep d.rev
  exact m.rev.notStars ca (a := u) (by rwa [compl_compl]) ⟨ua.symm,fun g => e g.symm⟩

private lemma noTwo (n : ℕ) : ∀ {W : Type} [Fintype W] (H : SimpleGraph W),
    Fintype.card W = n → (∃ i j, Far H i j) → (∃ a b, Far Hᶜ a b) → ¬Two H := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ H hn hf hd ht
    apply Minimal.impossible (G := H)
    refine ⟨ht,hf,hd,?_⟩
    intro U _ F hu
    exact ih (Fintype.card U) (hu.trans_eq hn) F rfl

private lemma low_of_lt {n : ℕ} (hn : 4 ≤ n) {G : SimpleGraph (Fin n)}
    (h : algConn G < tau n) : Low G := by
  by_contra hl
  apply h.not_ge
  unfold algConn
  apply le_csInf
  · let i : Fin n := ⟨0,by omega⟩
    let j : Fin n := ⟨1,by omega⟩
    have ij : i ≠ j := by simp [i,j]
    apply Set.Nonempty.image
    refine ⟨fun k => (if i = k then (1 : ℝ) else 0) - (if j = k then 1 else 0), ?_, ?_⟩
    · intro he
      simpa [Ne.symm ij] using congrFun he i
    · simp [sum_sub_distrib]
  rintro _ ⟨x,⟨hx,hz⟩,rfl⟩
  apply (le_div_iff₀ (selfPos hx)).mpr
  have hh := bound (by simpa using hn : 4 ≤ Fintype.card (Fin n)) hl x hz
  rw [Fintype.card_fin] at hh
  have hL : L G = G.lapMatrix ℝ := by
    unfold L
    congr 1 <;> exact Subsingleton.elim _ _
  rw [hL] at hh
  exact hh

end
end BPBound

theorem solution(n : ℕ) (hn : 4 ≤ n) (G : SimpleGraph (Fin n)) : tau n ≤ beta G := by
  by_contra! h
  obtain ⟨e,d⟩ := max_lt_iff.mp h
  have l := BPBound.low_of_lt hn e
  have r := BPBound.low_of_lt hn d
  have nc : 4 ≤ Fintype.card (Fin n) := by simpa using hn
  obtain ⟨u,v,_,hu,_⟩ := BPBound.extreme nc l
  obtain ⟨a,b,_,ha,_⟩ := BPBound.extreme nc r
  exact BPBound.noTwo n G (Fintype.card_fin n) ⟨u,v,hu⟩ ⟨a,b,ha⟩
    (BPBound.two_of_low nc l r)
