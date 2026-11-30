-- Prove2me | solution 1 for RecGaussColoring.Main.DN.two_color_none
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:33:27.238383+00:00
-- url     : https://prove2.me/submissions/bbacdfaa-f9a2-40d4-8c82-b50ef4b70ec6

import Definitions.hex_b0.hex_23.Def_RecGaussColoring_Main_DN_Alg

open scoped Classical
noncomputable section

namespace RecGaussColoring.Main.DN1

open RecGaussColoring.Main RecGaussColoring.Main.DN

variable {I : Graph3}

lemma bfs_succ' (W : Finset (Fin I.n)) (v : Fin I.n) (i : ℕ) :
    bfs I W v (i+1) = bfsStep I W (bfs I W v i) :=
  Function.iterate_succ_apply' _ _ _

lemma layer_zero (W : Finset (Fin I.n)) (v : Fin I.n) : layer I W v 0 = {v} := rfl
lemma ball_zero (W : Finset (Fin I.n)) (v : Fin I.n) : ball I W v 0 = {v} := rfl

lemma layer_succ (W : Finset (Fin I.n)) (v : Fin I.n) (i : ℕ) :
    layer I W v (i+1) = nbSetIn I W (layer I W v i) \ ball I W v i := by
  simp only [layer, ball, bfs_succ', bfsStep]

lemma ball_succ (W : Finset (Fin I.n)) (v : Fin I.n) (i : ℕ) :
    ball I W v (i+1) = ball I W v i ∪ layer I W v (i+1) := by
  rw [layer_succ]; simp only [ball, layer, bfs_succ', bfsStep]

lemma layer_sub_ball (W : Finset (Fin I.n)) (v : Fin I.n) (i : ℕ) :
    layer I W v i ⊆ ball I W v i := by
  cases i with
  | zero => exact le_rfl
  | succ i => rw [ball_succ]; exact Finset.subset_union_right

lemma ball_mono (W : Finset (Fin I.n)) (v : Fin I.n) : Monotone (ball I W v) := by
  apply monotone_nat_of_le_succ
  intro i; rw [ball_succ]; exact Finset.subset_union_left

lemma ball_sub (W : Finset (Fin I.n)) (v : Fin I.n) (hv : v ∈ W) (i : ℕ) :
    ball I W v i ⊆ W := by
  induction i with
  | zero => rw [ball_zero]; simpa using hv
  | succ i ih =>
    rw [ball_succ, layer_succ]
    refine Finset.union_subset ih ?_
    intro x hx
    exact (Finset.mem_filter.1 (Finset.mem_sdiff.1 hx).1).1

lemma ball_cover (W : Finset (Fin I.n)) (v : Fin I.n) (i : ℕ) (x : Fin I.n)
    (hx : x ∈ ball I W v i) : ∃ j ≤ i, x ∈ layer I W v j := by
  induction i with
  | zero => exact ⟨0, le_rfl, hx⟩
  | succ i ih =>
    rw [ball_succ] at hx
    rcases Finset.mem_union.1 hx with h | h
    · obtain ⟨j, hj, hj'⟩ := ih h; exact ⟨j, by omega, hj'⟩
    · exact ⟨i+1, le_rfl, h⟩

lemma layer_parity (W : Finset (Fin I.n)) (v : Fin I.n) (hv : v ∈ W) (σ : Fin I.n → Bool)
    (hσ : ∀ x ∈ W, ∀ y ∈ W, I.G.Adj x y → σ x ≠ σ y) (i : ℕ) (x : Fin I.n)
    (hx : x ∈ layer I W v i) : (σ x = σ v ↔ i % 2 = 0) := by
  induction i generalizing x with
  | zero =>
    rw [layer_zero, Finset.mem_singleton] at hx; subst hx; simp
  | succ i ih =>
    rw [layer_succ] at hx
    obtain ⟨hxW, y, hy, hyx⟩ := Finset.mem_filter.1 (Finset.mem_sdiff.1 hx).1
    have hyW : y ∈ W := ball_sub W v hv i (layer_sub_ball W v i hy)
    have h1 := hσ y hyW x hxW hyx
    have h2 := ih y hy
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · have : (i+1) % 2 = 1 := by omega
      rw [this]
      cases hσx : σ x <;> cases hσy : σ y <;> cases hσv : σ v <;> simp_all
    · have : (i+1) % 2 = 0 := by omega
      rw [this]
      cases hσx : σ x <;> cases hσy : σ y <;> cases hσv : σ v <;> simp_all

lemma layer_empty_succ (W : Finset (Fin I.n)) (v : Fin I.n) (i : ℕ)
    (h : layer I W v i = ∅) : layer I W v (i+1) = ∅ := by
  rw [layer_succ, h]
  ext x; simp [nbSetIn]

lemma card_ball_ge (W : Finset (Fin I.n)) (v : Fin I.n) (i : ℕ)
    (h : (layer I W v i).Nonempty) : i + 1 ≤ (ball I W v i).card := by
  induction i with
  | zero => simp [ball_zero]
  | succ i ih =>
    have hi : (layer I W v i).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      rw [layer_empty_succ W v i he] at h
      exact Finset.not_nonempty_empty h
    have hd : Disjoint (ball I W v i) (layer I W v (i+1)) := by
      rw [layer_succ]; exact Finset.disjoint_sdiff
    rw [ball_succ, Finset.card_union_of_disjoint hd]
    have := ih hi
    have := h.card_pos
    omega

lemma layer_n_empty (W : Finset (Fin I.n)) (v : Fin I.n) :
    ¬ (layer I W v I.n).Nonempty := by
  intro h
  have h1 := card_ball_ge W v I.n h
  have h2 := Finset.card_le_univ (ball I W v I.n)
  simp only [Fintype.card_fin] at h2
  omega

lemma ball_closed (W : Finset (Fin I.n)) (v : Fin I.n) (x y : Fin I.n)
    (hx : x ∈ ball I W v I.n) (hy : y ∈ W) (hxy : I.G.Adj x y) : y ∈ ball I W v I.n := by
  obtain ⟨j, hj, hxj⟩ := ball_cover W v I.n x hx
  have hjn : j ≠ I.n := by
    rintro rfl; exact layer_n_empty W v ⟨x, hxj⟩
  have hy' : y ∈ ball I W v (j+1) := by
    rw [ball_succ, layer_succ]
    by_cases hb : y ∈ ball I W v j
    · exact Finset.mem_union_left _ hb
    · refine Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨?_, hb⟩)
      exact Finset.mem_filter.2 ⟨hy, x, hxj, hxy⟩
  exact ball_mono W v (by omega) hy'

lemma mem_evenLayers (W : Finset (Fin I.n)) (v : Fin I.n) (hv : v ∈ W) (σ : Fin I.n → Bool)
    (hσ : ∀ x ∈ W, ∀ y ∈ W, I.G.Adj x y → σ x ≠ σ y) (x : Fin I.n) :
    x ∈ evenLayers I W v ↔ x ∈ ball I W v I.n ∧ σ x = σ v := by
  unfold evenLayers
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨i, hi, hx⟩
    rw [Finset.mem_filter, Finset.mem_range] at hi
    refine ⟨ball_mono W v (by omega) (layer_sub_ball W v i hx), ?_⟩
    exact (layer_parity W v hv σ hσ i x hx).2 hi.2
  · rintro ⟨hx, hσx⟩
    obtain ⟨j, hj, hxj⟩ := ball_cover W v I.n x hx
    refine ⟨j, ?_, hxj⟩
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, (layer_parity W v hv σ hσ j x hxj).1 hσx⟩

/-- Invariant of the component-by-component parity colouring. -/
def Inv (W : Finset (Fin I.n)) (R A : Finset (Fin I.n)) : Prop :=
  R ⊆ W ∧ (∀ x ∈ A, x ∉ R) ∧ (∀ x ∈ R, ∀ y ∈ W, I.G.Adj x y → y ∈ R) ∧
    (∀ x ∈ W, x ∉ R → ∀ y ∈ W, y ∉ R → I.G.Adj x y → (x ∈ A ↔ y ∉ A))

lemma inv_step (W : Finset (Fin I.n)) (σ : Fin I.n → Bool)
    (hσ : ∀ x ∈ W, ∀ y ∈ W, I.G.Adj x y → σ x ≠ σ y) (R A : Finset (Fin I.n))
    (hI : Inv W R A) (v : Fin I.n) (hv : v ∈ R) :
    Inv W (R \ ball I R v I.n) (A ∪ evenLayers I R v) := by
  obtain ⟨hRW, hAR, hRc, hP⟩ := hI
  have hσR : ∀ x ∈ R, ∀ y ∈ R, I.G.Adj x y → σ x ≠ σ y :=
    fun x hx y hy h => hσ x (hRW hx) y (hRW hy) h
  have hBR : ball I R v I.n ⊆ R := ball_sub R v hv I.n
  have hE : ∀ x, x ∈ evenLayers I R v ↔ x ∈ ball I R v I.n ∧ σ x = σ v :=
    mem_evenLayers R v hv σ hσR
  refine ⟨fun x hx => hRW (Finset.mem_sdiff.1 hx).1, ?_, ?_, ?_⟩
  · intro x hx hx'
    rw [Finset.mem_sdiff] at hx'
    rcases Finset.mem_union.1 hx with h | h
    · exact hAR x h hx'.1
    · exact hx'.2 ((hE x).1 h).1
  · intro x hx y hy hxy
    rw [Finset.mem_sdiff] at hx ⊢
    refine ⟨hRc x hx.1 y hy hxy, fun hyB => hx.2 ?_⟩
    exact ball_closed R v y x hyB hx.1 hxy.symm
  · intro x hx hxR y hy hyR hxy
    rw [Finset.mem_sdiff, not_and, not_not] at hxR hyR
    by_cases hxR0 : x ∈ R
    · have hyR0 : y ∈ R := hRc x hxR0 y hy hxy
      have hxB := hxR hxR0
      have hyB := hyR hyR0
      have hxA : x ∉ A := fun h => hAR x h hxR0
      have hyA : y ∉ A := fun h => hAR y h hyR0
      have hne := hσR x hxR0 y hyR0 hxy
      simp only [Finset.mem_union, hxA, hyA, false_or, hE, hxB, hyB, true_and]
      cases hσx : σ x <;> cases hσy : σ y <;> cases hσv : σ v <;> simp_all
    · have hyR0 : y ∉ R := fun h => hxR0 (hRc y h x hx hxy.symm)
      have hxE : x ∉ evenLayers I R v := fun h => hxR0 (hBR ((hE x).1 h).1)
      have hyE : y ∉ evenLayers I R v := fun h => hyR0 (hBR ((hE y).1 h).1)
      simp only [Finset.mem_union, hxE, hyE, or_false]
      exact hP x hx hxR0 y hy hyR0 hxy

lemma inv_aux (W : Finset (Fin I.n)) (σ : Fin I.n → Bool)
    (hσ : ∀ x ∈ W, ∀ y ∈ W, I.G.Adj x y → σ x ≠ σ y) (f : ℕ) :
    ∀ R A : Finset (Fin I.n), Inv W R A → R.card ≤ f →
      ∀ x ∈ W, ∀ y ∈ W, I.G.Adj x y → (x ∈ twoColorAux I f R A ↔ y ∉ twoColorAux I f R A) := by
  induction f with
  | zero =>
    intro R A hI hc x hx y hy hxy
    have hR : R = ∅ := Finset.card_eq_zero.1 (by omega)
    subst hR
    simp only [twoColorAux]
    exact hI.2.2.2 x hx (Finset.notMem_empty x) y hy (Finset.notMem_empty y) hxy
  | succ f ih =>
    intro R A hI hc x hx y hy hxy
    by_cases h : R.Nonempty
    · simp only [twoColorAux, dif_pos h]
      have hv := R.min'_mem h
      refine ih _ _ (inv_step W σ hσ R A hI _ hv) ?_ x hx y hy hxy
      have : R \ ball I R (R.min' h) I.n ⊂ R := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.sdiff_subset, fun he => ?_⟩
        have hm : R.min' h ∈ R \ ball I R (R.min' h) I.n := by rw [he]; exact hv
        exact (Finset.mem_sdiff.1 hm).2 (ball_mono R _ (Nat.zero_le I.n) (by rw [ball_zero]; exact Finset.mem_singleton_self _))
      have := Finset.card_lt_card this
      omega
    · simp only [twoColorAux, dif_neg h]
      rw [Finset.not_nonempty_iff_eq_empty] at h
      subst h
      exact hI.2.2.2 x hx (Finset.notMem_empty x) y hy (Finset.notMem_empty y) hxy

theorem two_color_none' (I : Graph3) (W : Finset (Fin I.n)) (h : twoColorSide I W = none) :
    ¬ ∃ A : Finset (Fin I.n), Independent I A ∧ Independent I (W \ A) := by
  rintro ⟨A0, hA0, hWA0⟩
  let σ : Fin I.n → Bool := fun x => decide (x ∈ A0)
  have hσ : ∀ x ∈ W, ∀ y ∈ W, I.G.Adj x y → σ x ≠ σ y := by
    intro x hx y hy hxy
    by_cases hxA : x ∈ A0 <;> by_cases hyA : y ∈ A0
    · exact absurd hxy (hA0 x hxA y hyA)
    · simp [σ, hxA, hyA]
    · simp [σ, hxA, hyA]
    · exact absurd hxy (hWA0 x (Finset.mem_sdiff.2 ⟨hx, hxA⟩) y (Finset.mem_sdiff.2 ⟨hy, hyA⟩))
  have hI0 : Inv W W ∅ := by
    refine ⟨le_rfl, by simp, fun x _ y hy _ => hy, ?_⟩
    intro x hx hxW; exact absurd hx hxW
  have key := inv_aux W σ hσ (W.card + 1) W ∅ hI0 (by omega)
  have hT1 : Independent I (twoColorSet I W) := by
    intro x hx y hy hxy
    rw [twoColorSet, Finset.mem_inter] at hx hy
    exact ((key x hx.2 y hy.2 hxy).1 hx.1) hy.1
  have hT2 : Independent I (W \ twoColorSet I W) := by
    intro x hx y hy hxy
    rw [Finset.mem_sdiff, twoColorSet, Finset.mem_inter, not_and] at hx hy
    have hxA := fun h => hx.2 h hx.1
    have hyA := fun h => hy.2 h hy.1
    exact hyA (not_not.1 (mt (key x hx.1 y hy.1 hxy).2 hxA))
  unfold twoColorSide at h
  rw [if_pos ⟨hT1, hT2⟩] at h
  cases h

end RecGaussColoring.Main.DN1

open RecGaussColoring.Main RecGaussColoring.Main.DN

theorem solution (I : Graph3) (W : Finset (Fin I.n)) (h : twoColorSide I W = none) :
    ¬ ∃ A : Finset (Fin I.n), Independent I A ∧ Independent I (W \ A) :=
  RecGaussColoring.Main.DN1.two_color_none' I W h
