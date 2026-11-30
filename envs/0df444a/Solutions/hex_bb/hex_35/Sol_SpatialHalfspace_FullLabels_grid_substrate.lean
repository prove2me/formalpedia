-- Prove2me | solution 1 for SpatialHalfspace.FullLabels.grid_substrate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:10:43.040738+00:00
-- url     : https://prove2.me/submissions/38a19bce-b63d-42fa-96cf-7897725fa477

import Definitions.hex_ae.hex_72.Def_SpatialHalfspace_FullLabels_Substrate

namespace GRIDAux
open SpatialHalfspace.FullLabels

lemma one_le_abs_sub (a b : ℕ) (h : a ≠ b) : 1 ≤ |(a : ℝ) - b| := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]; linarith

/-- The grid point of a digit vector. -/
noncomputable def gpt {p m : ℕ} (f : Fin p → Fin m) : Phys p :=
  WithLp.toLp 2 (fun i => ((f i : ℕ) : ℝ))

lemma gpt_norm {p m : ℕ} (f : Fin p → Fin m) : ‖gpt f‖ ≤ (p : ℝ) * m := by
  rw [EuclideanSpace.norm_eq]
  have h1 : ∑ i, ‖(gpt f) i‖ ^ 2 ≤ ∑ _i : Fin p, (m : ℝ) ^ 2 := by
    apply Finset.sum_le_sum; intro i _
    simp only [gpt, PiLp.toLp_apply, Real.norm_natCast]
    have : ((f i : ℕ) : ℝ) ≤ m := by exact_mod_cast (f i).isLt.le
    have h0 : (0 : ℝ) ≤ ((f i : ℕ) : ℝ) := by positivity
    nlinarith
  have h2 : ∑ _i : Fin p, (m : ℝ) ^ 2 ≤ ((p : ℝ) * m) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos p with hp | hp
    · subst hp; simp
    · have : (1 : ℝ) ≤ p := by exact_mod_cast hp
      have : (0 : ℝ) ≤ (m : ℝ) ^ 2 := by positivity
      nlinarith
  calc Real.sqrt (∑ i, ‖(gpt f) i‖ ^ 2) ≤ Real.sqrt (((p : ℝ) * m) ^ 2) :=
        Real.sqrt_le_sqrt (h1.trans h2)
    _ = (p : ℝ) * m := Real.sqrt_sq (by positivity)

lemma gpt_sep {p m : ℕ} (f g : Fin p → Fin m) (h : f ≠ g) : 1 ≤ dist (gpt f) (gpt g) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have hi' : (f i : ℕ) ≠ (g i : ℕ) := fun e => hi (Fin.ext e)
  rw [EuclideanSpace.dist_eq]
  have h1 : dist ((gpt f) i) ((gpt g) i) ^ 2 ≤ ∑ j, dist ((gpt f) j) ((gpt g) j) ^ 2 :=
    Finset.single_le_sum (f := fun j => dist ((gpt f) j) ((gpt g) j) ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i)
  have h2 : 1 ≤ dist ((gpt f) i) ((gpt g) i) := by
    simp only [gpt, PiLp.toLp_apply, Real.dist_eq]
    exact one_le_abs_sub _ _ hi'
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (∑ j, dist ((gpt f) j) ((gpt g) j) ^ 2) := by
        apply Real.sqrt_le_sqrt; nlinarith

end GRIDAux

open SpatialHalfspace.FullLabels GRIDAux in
theorem solution (p : ℕ) (hp : 1 ≤ p) : ∃ Cg : ℝ, 0 < Cg ∧ ∀ (U : Type) [Fintype U],
    ∃ S : Substrate p U, (∀ u, S.ι u ≠ S.root) ∧ (∀ u, S.graph.Adj (S.ι u) S.root) ∧
      ∑ e, S.edgeLength e ≤ Cg * (Fintype.card U : ℝ) ^ (1 + 1 / (p : ℝ)) := by
  refine ⟨4 * p + 1, by positivity, fun U _ => ?_⟩
  set n := Fintype.card U with hn
  set m := ⌈(n : ℝ) ^ (1 / (p : ℝ))⌉₊ with hm
  have hp0 : p ≠ 0 := by omega
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hroot : ((n : ℝ) ^ (1 / (p : ℝ))) ^ p = n := by
    rw [one_div]; exact Real.rpow_inv_natCast_pow hn0 hp0
  have hmp : n ≤ m ^ p := by
    have : (n : ℝ) ≤ (m : ℝ) ^ p := by
      rw [← hroot]
      exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) p
    exact_mod_cast this
  obtain ⟨emb⟩ : Nonempty (Fin n ↪ (Fin p → Fin m)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hmp)
  let pos : Fin (n + 1) → Phys p := fun v =>
    if h : (v : ℕ) < n then gpt (emb ⟨v, h⟩) else 0
  have hpos : ∀ v, ‖pos v‖ ≤ (p : ℝ) * m := by
    intro v; simp only [pos]; split_ifs
    · exact gpt_norm _
    · simp; positivity
  let G : SimpleGraph (Fin (n + 1)) := SimpleGraph.fromRel fun _ y => y = Fin.last n
  have hadj : ∀ v : Fin (n + 1), v ≠ Fin.last n → G.Adj v (Fin.last n) := by
    intro v hv; simp [G, SimpleGraph.fromRel_adj, hv]
  have hconn : G.Connected := by
    refine SimpleGraph.Connected.mk (fun u v => ?_)
    have hr : ∀ w, G.Reachable w (Fin.last n) := by
      intro w; by_cases hw : w = Fin.last n
      · subst hw; rfl
      · exact (hadj w hw).reachable
    exact (hr u).trans (hr v).symm
  let ι : U → Fin (n + 1) := fun u => Fin.castSucc (Fintype.equivFin U u)
  have hιne : ∀ u, ι u ≠ Fin.last n := fun u => Fin.castSucc_ne_last _
  have hιpos : ∀ u, pos (ι u) = gpt (emb (Fintype.equivFin U u)) := by
    intro u
    simp only [pos, ι, Fin.val_castSucc, Fin.is_lt, dite_true]
    rfl
  let S : Substrate p U :=
    { N := n + 1
      graph := G
      connected := hconn
      ι := ι
      ι_injective := fun a b h => (Fintype.equivFin U).injective (Fin.castSucc_injective _ h)
      root := Fin.last n
      φ := pos
      ℓ := fun x y => dist (pos x) (pos y) + 1
      ℓ_symm := fun x y => by simp only [dist_comm]
      ℓ_pos := fun x y _ => by positivity
      dist_le_ℓ := fun x y _ => by linarith
      unit_sep := fun u v huv => by
        simp only [hιpos]
        apply gpt_sep
        intro h
        exact huv ((Fintype.equivFin U).injective (emb.injective h)) }
  refine ⟨S, hιne, fun u => hadj _ (hιne u), ?_⟩
  -- edge count
  have hcard : Fintype.card S.Edge ≤ n := by
    have hlt : ∀ e : S.Edge, ((e.1.1 : Fin (n + 1)) : ℕ) < n := by
      intro e
      have h1 := e.2.1
      have h2 : ((e.1.2 : Fin (n + 1)) : ℕ) ≤ n := Nat.lt_succ_iff.mp e.1.2.isLt
      exact lt_of_lt_of_le h1 h2
    let f : S.Edge → Fin n := fun e => ⟨e.1.1, hlt e⟩
    have hf : Function.Injective f := by
      intro a b hab
      have h1 : a.1.1 = b.1.1 := Fin.ext (by simpa [f] using congrArg Fin.val hab)
      have hsec : ∀ e : S.Edge, e.1.2 = Fin.last n := by
        intro e
        have hA := e.2.2
        have hne : e.1.1 ≠ Fin.last n := by
          intro h; have := hlt e; rw [h] at this; simp at this
        have : G.Adj e.1.1 e.1.2 := hA
        simp [G, SimpleGraph.fromRel_adj] at this
        rcases this with ⟨_, h | h⟩
        · exact h
        · exact absurd h hne
      apply Subtype.ext
      exact Prod.ext h1 ((hsec a).trans (hsec b).symm)
    simpa using Fintype.card_le_of_injective f hf
  have hlen : ∀ e : S.Edge, S.edgeLength e ≤ 2 * p * m + 1 := by
    intro e
    show dist (pos e.1.1) (pos e.1.2) + 1 ≤ _
    have := dist_le_norm_add_norm (pos e.1.1) (pos e.1.2)
    have := hpos e.1.1; have := hpos e.1.2
    linarith
  have hsum : ∑ e, S.edgeLength e ≤ (n : ℝ) * (2 * p * m + 1) := by
    calc ∑ e, S.edgeLength e ≤ ∑ _e : S.Edge, ((2 * p * m + 1 : ℝ)) :=
          Finset.sum_le_sum fun e _ => hlen e
      _ = (Fintype.card S.Edge : ℝ) * (2 * p * m + 1) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ (n : ℝ) * (2 * p * m + 1) := by
          apply mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  refine hsum.trans ?_
  have hsplit : (n : ℝ) ^ (1 + 1 / (p : ℝ)) = n * (n : ℝ) ^ (1 / (p : ℝ)) := by
    rw [Real.rpow_add' hn0 (by positivity), Real.rpow_one]
  rw [hsplit]
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · rw [h0]; simp
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h0
    have hr1 : 1 ≤ (n : ℝ) ^ (1 / (p : ℝ)) := Real.one_le_rpow h1 (by positivity)
    have hmle : (m : ℝ) ≤ (n : ℝ) ^ (1 / (p : ℝ)) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hpr : (0 : ℝ) ≤ p := by positivity
    have : 2 * (p : ℝ) * m + 1 ≤ (4 * p + 1) * (n : ℝ) ^ (1 / (p : ℝ)) := by nlinarith
    nlinarith
