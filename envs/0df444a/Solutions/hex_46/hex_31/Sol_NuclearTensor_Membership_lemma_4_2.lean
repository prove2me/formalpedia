-- Prove2me | solution 1 for NuclearTensor.Membership.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T13:45:38.089999+00:00
-- url     : https://prove2.me/submissions/8ad2f41b-68d0-45c7-a8bb-2e0ba08189e8

import Definitions.hex_a6.hex_d3.Def_NuclearTensor_Membership_Optimization

set_option autoImplicit false
noncomputable section
open scoped BigOperators ENNReal

namespace NuclearTensor.Membership

theorem nt42_outer_sub {a b : ℕ} (z p : Vec a) (x : Vec b) :
    outer z x - outer p x = outer (z - p) x := by
  ext i
  simp only [outer, PiLp.sub_apply, PiLp.toLp_apply, entry]
  split_ifs <;> simp [sub_mul]

theorem nt42_mtv_sub {a r : ℕ} (U : Mat a r) (v w : Vec a) :
    mtv U v - mtv U w = mtv U (v - w) := by
  ext t
  simp only [mtv, PiLp.sub_apply, PiLp.toLp_apply, ← Finset.sum_sub_distrib, mul_sub]

theorem nt42_norm_outer {a b : ℕ} (p : Vec a) (x : Vec b) :
    ‖outer p x‖ ≤ ‖p‖ * ‖x‖ := by
  have h : ‖outer p x‖ ^ 2 = (‖p‖ * ‖x‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Finset.sum_mul_sum,
      ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) t.2
    have h1 : (finProdFinEquiv (s, t) : ℕ) / b = s := by
      simp only [finProdFinEquiv_apply_val]
      rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt t.2, zero_add]
    have h2 : (finProdFinEquiv (s, t) : ℕ) % b = t := by
      simp only [finProdFinEquiv_apply_val]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.2]
    simp only [outer, PiLp.toLp_apply, h1, h2, entry, s.2, t.2, dif_pos, Fin.eta,
      Real.norm_eq_abs, sq_abs]
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h |>.le

theorem nt42_norm_mtv {a r : ℕ} (U : Mat a r) (hU : orthonormalColumns U) (v : Vec a) :
    ‖mtv U v‖ ≤ ‖v‖ := by
  let u : Fin r → Vec a := fun t => WithLp.toLp 2 (fun i => U i t)
  have hu : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro s t
    rw [← hU s t]
    simp [u, PiLp.inner_apply, mul_comm]
  have hb := hu.sum_inner_products_le v (s := Finset.univ)
  have h : ‖mtv U v‖ ^ 2 = ∑ t, ‖inner ℝ (u t) v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [mtv, u, PiLp.inner_apply, mul_comm]
  rw [← h] at hb
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hb

theorem nt42_orth (σ : Spectral) {ds : List ℕ} (η : ℝ) (M : Tensor ds)
    (C : PrefixData ds) (hC : algorithm1 σ η M C) (j : ℕ) (hj : j + 1 < ds.length) :
    orthonormalColumns (C.embedding j) := by
  obtain ⟨hr, he, -⟩ := hC.2.2 j hj
  set D := σ _ _ (cutMatrix C j) with hD
  have hnd : (kept D η).Nodup := Finset.sort_nodup _ _
  intro s t
  have hs : s.val < (kept D η).length := hr ▸ s.2
  have ht : t.val < (kept D η).length := hr ▸ t.2
  have key : ∀ (i : Fin (C.rank j * ds.getD j 0)) (t : Fin (C.rank (j + 1)))
      (ht : t.val < (kept D η).length),
      C.embedding j i t = D.left i ⟨((kept D η)[t.val]'ht).val,
        lt_of_lt_of_le ((kept D η)[t.val]'ht).2 (min_le_left _ _)⟩ := by
    intro i t ht
    rw [he i t]
    simp only [selectedEntry, ht, dif_pos, matEntry, i.2, true_and]
    rw [dif_pos (lt_of_lt_of_le ((kept D η)[t.val]'ht).2 (min_le_left _ _))]
  simp only [key _ s hs, key _ t ht]
  rw [D.left_orthogonal]
  congr 1
  apply propext
  constructor
  · intro h
    have h' : (kept D η)[s.val]'hs = (kept D η)[t.val]'ht := Fin.ext (Fin.mk.inj_iff.1 h)
    exact Fin.ext ((hnd.getElem_inj_iff).1 h')
  · rintro rfl; rfl

end NuclearTensor.Membership

open NuclearTensor.Membership in
theorem solution (σ : Spectral) (ds : List ℕ) (hk : ds ≠ [])
    (M : Tensor ds) (hM : ‖M‖ ≤ 1) (η : ℝ) (hη : 0 < η)
    (C : PrefixData ds) (hC : algorithm1 σ η M C)
    (K : (j : ℕ) → Set (Vec (ds.getD j 0)))
    (hK : ∀ j < ds.length, K j ⊆ unitBall (ds.getD j 0))
    (δ : ℝ) (hδ : 0 < δ) (S : CoverData C) (hS : isCover C K δ S) :
    ∀ j < ds.length, ∀ p ∈ reachable C K j, ∃ z ∈ S.points j, ‖z - p‖ ≤ j * δ := by
  intro j
  induction j with
  | zero =>
    intro _ p hp
    simp only [reachable, Set.mem_singleton_iff] at hp
    refine ⟨p, ?_, by simp⟩
    rw [hS.1, hp]; rfl
  | succ j ih =>
    intro hj q hq
    obtain ⟨p, hp, x, hx, rfl⟩ := hq
    obtain ⟨z, hz, hzp⟩ := ih (by omega) p hp
    obtain ⟨z', hz', hz'z⟩ := (hS.2 j hj).2 z hz x hx
    refine ⟨z', hz', ?_⟩
    have hxn : ‖x‖ ≤ 1 := hK j (by omega) hx
    have hm : ‖mtv (C.embedding j) (outer z x) - mtv (C.embedding j) (outer p x)‖ ≤ ‖z - p‖ := by
      rw [nt42_mtv_sub, nt42_outer_sub]
      refine (nt42_norm_mtv _ (nt42_orth σ η M C hC j hj) _).trans ?_
      refine (nt42_norm_outer _ _).trans ?_
      exact mul_le_of_le_one_right (norm_nonneg _) hxn
    calc ‖z' - mtv (C.embedding j) (outer p x)‖
        ≤ ‖z' - mtv (C.embedding j) (outer z x)‖ +
          ‖mtv (C.embedding j) (outer z x) - mtv (C.embedding j) (outer p x)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ δ + j * δ := add_le_add hz'z (hm.trans hzp)
      _ = ((j + 1 : ℕ) : ℝ) * δ := by push_cast; ring

#print axioms solution
