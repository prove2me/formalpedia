-- Prove2me | solution 1 for TwoOptAllExp.TSP.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:32:11.291819+00:00
-- url     : https://prove2.me/submissions/f2aeed64-e394-4bbd-983e-5d1991451d04

import Mathlib
import Definitions.hex_ac.hex_e0.Def_TwoOptAllExp_TSP_Construction
import Theorems.hex_2a.hex_75.Thm_TwoOptAllExp_TSP_completion_restriction
import Theorems.hex_7f.hex_5f.Thm_TwoOptAllExp_TSP_corollary_14
import Definitions.hex_70.hex_7c.Def_TwoOptAllExp_TSP_OA_Basic
import Definitions.hex_e2.hex_b3.Def_TwoOptAllExp_TSP_KOpt

namespace TwoOptAllExp.TSP

open Pt

theorem mainS_foldr_le (l : List ℕ) (B : ℕ) (h : ∀ x ∈ l, x ≤ B) : l.foldr max 0 ≤ B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem mainS_le_foldr (l : List ℕ) (x : ℕ) (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hx with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem mainS_edge_le (n : ℕ) (t : WEdge) (ht : t ∈ edgeList n) : t.2.2 ≤ aConst n * 2 ^ n := by
  have h8 : 4 ≤ 2 ^ (n + 2) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have ha : 7 ≤ aConst n := by unfold aConst; omega
  have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h11 : 7 ≤ aConst n * 2 ^ n := by
    calc 7 = 7 * 1 := by norm_num
      _ ≤ aConst n * 2 ^ n := Nat.mul_le_mul ha hp
  have hA : aConst n ≤ aConst n * 2 ^ n := Nat.le_mul_of_pos_right _ (by omega)
  unfold edgeList at ht
  simp only [List.mem_append, List.mem_flatMap, List.mem_range'] at ht
  rcases ht with ((ht | ht) | ⟨i, ⟨hi1, hi2⟩, ht⟩) | ht
  · simp [interfaceEdges, pathTwo] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> simp
  · simp [edgesF0] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp <;> omega
  · have hin : i + 1 ≤ n := by omega
    have h2i : aConst n * 2 ^ i * 2 ≤ aConst n * 2 ^ n := by
      rw [mul_assoc, ← pow_succ]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hin)
    have hc : 2 ^ (n + 1 - i) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hc2 : 2 ^ n ≤ aConst n * 2 ^ n := Nat.le_mul_of_pos_left _ (by omega)
    simp only [edgesInterior, interfaceEdges, pathTwo, edgesUpper, edgesLower, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with ((((((ht | ht) | ht) | ht) | ht) | ht) | ht) <;>
      (repeat' (rcases ht with rfl | ht)) <;> simp <;> omega
  · simp [edgesFn] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> simp

theorem mainS_maxWeight_le (n : ℕ) : maxWeight n ≤ aConst n * 2 ^ n := by
  unfold maxWeight
  apply mainS_foldr_le
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  exact mainS_edge_le n t ht

theorem mainS_weight_le (n : ℕ) (e : Sym2 (Vtx n)) : weight n e ≤ 2 * maxWeight n + 1 := by
  unfold weight edgeWeight?
  cases h : (edgeList n).find? (fun t => decide (s(t.1, t.2.1) = e.map Subtype.val)) with
  | none => simp
  | some t =>
    simp only [Option.map_some, Option.getD_some]
    have hm := List.mem_of_find?_eq_some h
    have := mainS_le_foldr ((edgeList n).map (fun t => t.2.2)) t.2.2 (List.mem_map_of_mem hm)
    unfold maxWeight; omega


theorem mainS_aconst_le (n : ℕ) : aConst n * 2 ^ n ≤ 2 ^ (2 * n + 3) := by
  have h3 : 3 ≤ 2 ^ (n + 2) := by
    calc 3 ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have ha : aConst n ≤ 2 ^ (n + 3) := by
    have : 2 ^ (n + 3) = 2 * 2 ^ (n + 2) := by rw [pow_succ]; ring
    unfold aConst; omega
  calc aConst n * 2 ^ n ≤ 2 ^ (n + 3) * 2 ^ n := Nat.mul_le_mul_right _ ha
    _ = 2 ^ (2 * n + 3) := by rw [← pow_add]; ring_nf

theorem mainS_size_term (n : ℕ) (w : ℕ) (hw : w ≤ 2 * maxWeight n + 1) : Nat.size w ≤ 2 * n + 5 := by
  rw [Nat.size_le]
  have h1 := mainS_maxWeight_le n
  have h2 := mainS_aconst_le n
  have : 2 ^ (2 * n + 5) = 4 * 2 ^ (2 * n + 3) := by rw [show 2 * n + 5 = 2 * n + 3 + 2 by omega, pow_add]; ring
  have := Nat.one_le_two_pow (n := 2 * n + 3)
  omega

theorem mainS_poly (n : ℕ) (hn : 1 ≤ n) : 13 * n + (13 * n + 1) ^ 2 * (2 * n + 6) ≤ (n + 3) ^ 6 := by
  have h1 : (13 * n + 1) ^ 2 ≤ (14 * n) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : 2 * n + 6 ≤ 8 * n := by omega
  have h3 : (13 * n + 1) ^ 2 * (2 * n + 6) ≤ (14 * n) ^ 2 * (8 * n) := Nat.mul_le_mul h1 h2
  have h4 : 12 * n ≤ (n + 3) ^ 2 := by
    have : (12 * n : ℤ) ≤ ((n : ℤ) + 3) ^ 2 := by nlinarith [sq_nonneg ((n : ℤ) - 3)]
    exact_mod_cast this
  have h5 : (12 * n) ^ 3 ≤ ((n + 3) ^ 2) ^ 3 := Nat.pow_le_pow_left h4 3
  have h6 : n ≤ n ^ 3 := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ 3 := Nat.pow_le_pow_right hn (by norm_num)
  have e1 : (14 * n) ^ 2 * (8 * n) = 1568 * n ^ 3 := by ring
  have e2 : (12 * n) ^ 3 = 1728 * n ^ 3 := by ring
  have e3 : ((n + 3) ^ 2) ^ 3 = (n + 3) ^ 6 := by ring
  omega

/-- Size bound for an instance on `N ≤ 13 n` vertices with weights at most `2M + 1`. -/
theorem mainS_size_le (n : ℕ) (hn : 1 ≤ n) (N : ℕ) (hN : N ≤ 13 * n) (c' : Sym2 (Fin N) → ℕ)
    (hc : ∀ x, c' x ≤ 2 * maxWeight n + 1) :
    TSPInstance.size ⟨N, c'⟩ ≤ (n + 3) ^ 6 := by
  unfold TSPInstance.size
  simp only
  have hsum : ∑ e ∈ (Finset.univ : Finset (Sym2 (Fin N))).filter (fun e => ¬ e.IsDiag),
      (Nat.size (c' e) + 1) ≤ ∑ _e ∈ (Finset.univ : Finset (Sym2 (Fin N))), (2 * n + 6) := by
    calc _ ≤ ∑ e ∈ (Finset.univ : Finset (Sym2 (Fin N))), (Nat.size (c' e) + 1) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ _ := Finset.sum_le_sum fun e _ => by have := mainS_size_term n _ (hc e); omega
  rw [Finset.sum_const, Finset.card_univ, Sym2.card, Fintype.card_fin, smul_eq_mul] at hsum
  have hch : (N + 1).choose 2 ≤ (N + 1) ^ 2 := Nat.choose_le_pow _ _
  have hN2 : (N + 1) ^ 2 ≤ (13 * n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have := mainS_poly n hn
  have h7 : (N + 1).choose 2 * (2 * n + 6) ≤ (13 * n + 1) ^ 2 * (2 * n + 6) :=
    Nat.mul_le_mul_right _ (le_trans hch hN2)
  omega

end TwoOptAllExp.TSP

namespace TwoOptAllExp.TSP

/-! ### Transfer of maximal sequences along a surjective morphism of search spaces -/

theorem mainT_improving {S T : SearchSpace} (Φ : S.Sol → T.Sol) (hmin : S.minimize = T.minimize)
    (hobj : ∀ x, T.obj (Φ x) = S.obj x) (hnbr : ∀ x y, Φ y ∈ T.Nbr (Φ x) ↔ y ∈ S.Nbr x)
    (x y : S.Sol) : T.IsImprovingMove (Φ x) (Φ y) ↔ S.IsImprovingMove x y := by
  unfold SearchSpace.IsImprovingMove SearchSpace.gain
  rw [hnbr, hobj, hobj, hmin]

theorem mainT_maximal {S T : SearchSpace} (Φ : S.Sol → T.Sol) (hmin : S.minimize = T.minimize)
    (hobj : ∀ x, T.obj (Φ x) = S.obj x) (hnbr : ∀ x y, Φ y ∈ T.Nbr (Φ x) ↔ y ∈ S.Nbr x)
    (hsurj : Function.Surjective Φ) (ℓ : ℕ) (t : ℕ → S.Sol) :
    T.IsMaximalSeq ℓ (Φ ∘ t) ↔ S.IsMaximalSeq ℓ t := by
  unfold SearchSpace.IsMaximalSeq SearchSpace.IsImprovingSeq SearchSpace.IsLocalOpt
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j hj => (mainT_improving Φ hmin hobj hnbr _ _).1 (h1 j hj), fun σ hσ => ?_⟩
    have := h2 (Φ σ) ((hnbr _ _).2 hσ)
    unfold SearchSpace.gain at this ⊢
    simpa [hobj, hmin] using this
  · rintro ⟨h1, h2⟩
    refine ⟨fun j hj => (mainT_improving Φ hmin hobj hnbr _ _).2 (h1 j hj), fun σ' hσ' => ?_⟩
    obtain ⟨σ, rfl⟩ := hsurj σ'
    have := h2 σ ((hnbr _ _).1 hσ')
    unfold SearchSpace.gain at this ⊢
    simpa [hobj, hmin] using this

section Equiv

set_option linter.unusedSectionVars false

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem mainT_tour_map (e : V ≃ W) {H : Finset (Sym2 V)} (h : IsTourOf (⊤ : SimpleGraph V) H) :
    IsTourOf (⊤ : SimpleGraph W) (H.image (Sym2.map e)) := by
  obtain ⟨v, w, hw, hE⟩ := h
  let φ : (⊤ : SimpleGraph V) →g (⊤ : SimpleGraph W) :=
    ⟨e, fun {a b} hab => by simpa using e.injective.ne hab⟩
  refine ⟨e v, w.map φ, hw.map (f := φ) e.bijective, ?_⟩
  rw [SimpleGraph.Walk.edges_map, ← hE]
  ext x; simp [φ]

theorem mainT_image_image (e : V ≃ W) (H : Finset (Sym2 V)) :
    (H.image (Sym2.map e)).image (Sym2.map e.symm) = H := by
  rw [Finset.image_image]
  have : (Sym2.map e.symm ∘ Sym2.map e) = id := by
    funext x; simp [Sym2.map_map]
  rw [this, Finset.image_id]

theorem mainT_inj (e : V ≃ W) : Function.Injective (Sym2.map e) := Sym2.map.injective e.injective

theorem mainT_kswap_map (e : V ≃ W) (k : ℕ) {τ σ : Finset (Sym2 V)} (h : IsKSwap k τ σ) :
    IsKSwap k (τ.image (Sym2.map e)) (σ.image (Sym2.map e)) := by
  obtain ⟨E₁, E₂, h1, h2, h3, h4⟩ := h
  refine ⟨E₁.image (Sym2.map e), E₂.image (Sym2.map e), ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (mainT_inj e), Finset.card_image_of_injective _ (mainT_inj e), h1]
  · rw [Finset.card_image_of_injective _ (mainT_inj e)]; exact h2
  · exact Finset.image_subset_image h3
  · rw [h4, Finset.image_union, Finset.image_sdiff_of_injOn ((mainT_inj e).injOn) h3]

theorem mainT_kswap_iff (e : V ≃ W) (k : ℕ) (τ σ : Finset (Sym2 V)) :
    IsKSwap k (τ.image (Sym2.map e)) (σ.image (Sym2.map e)) ↔ IsKSwap k τ σ := by
  refine ⟨fun h => ?_, mainT_kswap_map e k⟩
  have := mainT_kswap_map e.symm k h
  rwa [mainT_image_image, mainT_image_image] at this

/-- The search spaces of TSP on `⊤` over `V` and over `W` correspond along `e`. -/
def mainT_Phi (e : V ≃ W) (k : ℕ) (c : Sym2 V → ℕ) (c' : Sym2 W → ℕ) :
    (tspSpace k (⊤ : SimpleGraph V) c).Sol → (tspSpace k (⊤ : SimpleGraph W) c').Sol :=
  fun x => ⟨x.1.image (Sym2.map e), mainT_tour_map e x.2⟩

theorem mainT_Phi_props (e : V ≃ W) (k : ℕ) (c : Sym2 V → ℕ) (c' : Sym2 W → ℕ)
    (hc : ∀ x, c' (Sym2.map e x) = c x) :
    (∀ x, (tspSpace k (⊤ : SimpleGraph W) c').obj (mainT_Phi e k c c' x) =
      (tspSpace k (⊤ : SimpleGraph V) c).obj x) ∧
    (∀ x y, mainT_Phi e k c c' y ∈ (tspSpace k (⊤ : SimpleGraph W) c').Nbr (mainT_Phi e k c c' x) ↔
      y ∈ (tspSpace k (⊤ : SimpleGraph V) c).Nbr x) ∧
    Function.Surjective (mainT_Phi e k c c') := by
  refine ⟨fun x => ?_, fun x y => ?_, fun y => ?_⟩
  · simp only [tspSpace, mainT_Phi, edgeSetWeight]
    rw [Finset.sum_image (fun a _ b _ hab => mainT_inj e hab)]
    simp [hc]
  · simp only [tspSpace, mainT_Phi]
    exact mainT_kswap_iff e k _ _
  · have hy : IsTourOf (⊤ : SimpleGraph V) (y.1.image (Sym2.map e.symm)) := mainT_tour_map e.symm y.2
    refine ⟨⟨_, hy⟩, Subtype.ext ?_⟩
    show (y.1.image (Sym2.map e.symm)).image (Sym2.map e) = y.1
    have := mainT_image_image e.symm y.1
    simpa using this

end Equiv

theorem mainA_real (n ℓ : ℕ) (hn : 1 ≤ n) (sz : ℕ) (hsz : sz ≤ (n + 3) ^ 6) (hℓ : 2 ^ (n - 1) ≤ ℓ) :
    (1 / 32 : ℝ) * (2 : ℝ) ^ ((sz : ℝ) ^ ((6 : ℝ)⁻¹)) ≤ (ℓ : ℝ) := by
  have h1 : (sz : ℝ) ^ ((6 : ℝ)⁻¹) ≤ (n : ℝ) + 3 := by
    have hs : (sz : ℝ) ≤ ((n : ℝ) + 3) ^ (6 : ℕ) := by exact_mod_cast hsz
    calc (sz : ℝ) ^ ((6 : ℝ)⁻¹) ≤ (((n : ℝ) + 3) ^ (6 : ℕ)) ^ ((6 : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) hs (by norm_num)
      _ = (n : ℝ) + 3 := by
          have := Real.pow_rpow_inv_natCast (x := (n : ℝ) + 3) (n := 6) (by positivity) (by norm_num)
          simpa using this
  have h2 : (2 : ℝ) ^ ((sz : ℝ) ^ ((6 : ℝ)⁻¹)) ≤ (2 : ℝ) ^ ((n : ℝ) + 3) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
  have h3 : (2 : ℝ) ^ ((n : ℝ) + 3) = 2 ^ (n - 1) * 16 := by
    rw [show ((n : ℝ) + 3) = ((n + 3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [show n + 3 = (n - 1) + 4 by omega, pow_add]; norm_num
  have h4 : ((2 ^ (n - 1) : ℕ) : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  push_cast at h4
  rw [h3] at h2
  nlinarith

/-- **Theorem 1** (milestone statement). -/
theorem theorem_1_proof : HasAllExpProperty (tspKOpt 2) := by
  refine ⟨(6 : ℝ)⁻¹, by norm_num, 1 / 32, by norm_num, fun m => ?_⟩
  set n := m + 1 with hn_def
  have hn : 1 ≤ n := by omega
  set N := Fintype.card (Vtx n) with hN
  have hNc : N = 13 * n - 3 := card_Vtx n hn
  let e : Vtx n ≃ Fin N := Fintype.equivFin _
  let c' : Sym2 (Fin N) → ℕ := fun x => weight n (Sym2.map e.symm x)
  have hc : ∀ x, c' (Sym2.map e x) = weight n x := by
    intro x; simp [c', Sym2.map_map]
  let I : TSPInstance := ⟨N, c'⟩
  let Φ := mainT_Phi e 2 (weight n) c'
  obtain ⟨hobj, hnbr, hsurj⟩ := mainT_Phi_props e 2 (weight n) c' hc
  have hmin : (completedSpace n).minimize = ((tspKOpt 2).space I).minimize := rfl
  have hΦinj : Function.Injective Φ := by
    intro x y hxy
    apply Subtype.ext
    have := congrArg Subtype.val hxy
    exact Finset.image_injective (mainT_inj e) this
  obtain ⟨hCR1, hCR2, hCR3, hCR4⟩ := completion_restriction n hn
  obtain ⟨hC1, hC2⟩ := corollary_14 n hn
  -- the initial tour as a solution of the completed instance
  obtain ⟨t0', ht0', ht0'e⟩ := hCR3 0 (fun _ => ⟨tau0 n, hCR1⟩) (fun j hj => absurd hj (by omega))
  let s0 : (completedSpace n).Sol := t0' 0
  have hs0 : s0.1 = tau0 n := ht0'e 0 le_rfl
  refine ⟨I, Φ s0, ?_, ?_, ?_⟩
  · -- size
    show m ≤ TSPInstance.size ⟨N, c'⟩
    have : n ≤ N := by omega
    unfold TSPInstance.size; simp only; omega
  · obtain ⟨t, ht0, htmax, -⟩ := hC1
    obtain ⟨t', ht'imp, ht'e⟩ := hCR3 _ t htmax.1
    have ht'max : (completedSpace n).IsMaximalSeq (P n).length t' :=
      ⟨ht'imp, (hCR4 _ _ (ht'e _ le_rfl).symm).1 htmax.2⟩
    refine ⟨(P n).length, Φ ∘ t', ?_, (mainT_maximal Φ hmin hobj hnbr hsurj _ _).2 ht'max⟩
    show Φ (t' 0) = Φ s0
    congr 1
    apply Subtype.ext
    rw [ht'e 0 (Nat.zero_le _), ht0, hs0]
  · intro ℓ t ht0 htmax
    choose t1 ht1 using fun j => hsurj (t j)
    have hcomp : Φ ∘ t1 = t := funext ht1
    have ht1max : (completedSpace n).IsMaximalSeq ℓ t1 := by
      rw [← mainT_maximal Φ hmin hobj hnbr hsurj, hcomp]; exact htmax
    have ht10 : t1 0 = s0 := hΦinj (by rw [← ht0]; exact ht1 0)
    obtain ⟨t2, ht2imp, ht2e⟩ := hCR2 ℓ t1 (by rw [ht10]; exact hs0) ht1max.1
    have ht2max : (space n).IsMaximalSeq ℓ t2 :=
      ⟨ht2imp, (hCR4 _ _ (ht2e _ le_rfl)).2 ht1max.2⟩
    have ht20 : (t2 0).1 = tau0 n := by rw [ht2e 0 (Nat.zero_le _), ht10, hs0]
    obtain ⟨-, hlen1, hlen2⟩ := hC2 ℓ t2 ht20 ht2max
    have hℓ : 2 ^ (n - 1) ≤ ℓ := by
      rcases Nat.lt_or_ge n 2 with h | h
      · have h1 : n = 1 := by omega
        rw [hlen1 h1, h1]; norm_num
      · rw [hlen2 h]
        have : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
        omega
    have hsz : TSPInstance.size I ≤ (n + 3) ^ 6 :=
      mainS_size_le n hn N (by omega) c' (fun x => mainS_weight_le n _)
    exact mainA_real n ℓ hn _ hsz hℓ

end TwoOptAllExp.TSP

open TwoOptAllExp.TSP in
theorem solution : HasAllExpProperty (tspKOpt 2) := by
  apply TwoOptAllExp.TSP.theorem_1_proof <;> assumption
