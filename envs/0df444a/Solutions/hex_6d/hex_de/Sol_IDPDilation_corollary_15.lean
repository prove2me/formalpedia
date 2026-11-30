-- Prove2me | solution 1 for IDPDilation.corollary_15
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:52:26.212888+00:00
-- url     : https://prove2.me/submissions/be8b9f40-6822-4595-9f60-a81f397a7b16

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra
import Definitions.hex_4a.hex_1c.Def_IDPDilation_DualTreedepth
import Theorems.hex_c4.hex_2d.Thm_IDPDilation_lemma_14
import Theorems.hex_33.hex_9d.Thm_IDPDilation_klein_reuter_graver_bound
import Theorems.hex_05.hex_52.Thm_IDPDilation_few_columns_idp
import Theorems.hex_64.hex_b0.Thm_IDPDilation_lemma_8

open Matrix
open scoped Pointwise

namespace IDPDilation.C15Aux

open FourBlockIP.FPT

def IDPInt {σ τ : Type*} [Fintype τ] (D : Matrix σ τ ℤ) (N : ℕ) : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (b : σ → ℤ) (x : τ → ℤ), 0 ≤ x → D *ᵥ x = ((k * N : ℕ) : ℤ) • b →
    ∃ xs : Fin k → τ → ℤ, (∀ i, 0 ≤ xs i ∧ D *ᵥ xs i = (N : ℤ) • b) ∧ ∑ i, xs i = x

theorem idp_mul {σ τ : Type*} [Fintype τ] (D : Matrix σ τ ℤ) (N c : ℕ) (hc : 0 < c)
    (h : IDPInt D N) : IDPInt D (c * N) := by
  intro k hk b x hx hDx
  obtain ⟨xs, hxs, hsum⟩ := h (k * c) (Nat.mul_pos hk hc) b x hx (by
    rw [hDx]; congr 2; ring)
  refine ⟨fun l => ∑ j : Fin c, xs (finProdFinEquiv (l, j)), fun l => ⟨?_, ?_⟩, ?_⟩
  · exact Finset.sum_nonneg fun j _ => (hxs _).1
  · rw [Matrix.mulVec_sum]
    simp_rw [fun j => (hxs (finProdFinEquiv (l, j))).2]
    ext i; simp [Finset.sum_apply]; ring
  · rw [← hsum, ← Fintype.sum_prod_type', ← Equiv.sum_comp finProdFinEquiv]

theorem idp_reindex {ρ τ ρ' τ' : Type*} [Fintype τ] [Fintype τ'] (A : Matrix ρ τ ℤ) (N : ℕ)
    (h : IDPInt A N) (e : ρ' ≃ ρ) (φ : τ' → τ) (hφ : Function.Injective φ) :
    IDPInt (A.submatrix e φ) N := by
  classical
  have key : ∀ y : τ' → ℤ, ∀ i, (A.submatrix e φ *ᵥ y) i =
      (A *ᵥ Function.extend φ y 0) (e i) := by
    intro y i
    simp only [mulVec, dotProduct, submatrix_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨φ, hφ⟩))]
    · rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro j _
      simp [hφ.extend_apply]
    · intro j _ hj
      have : ¬ ∃ a, φ a = j := by
        rintro ⟨a, rfl⟩; exact hj (by simp)
      simp [Function.extend_apply' _ _ _ this]
  intro k hk b x hx hAx
  set xh := Function.extend φ x 0 with hxh
  have hxh0 : 0 ≤ xh := by
    intro j
    by_cases hj : ∃ a, φ a = j
    · obtain ⟨a, rfl⟩ := hj; simp [xh, hφ.extend_apply]; exact hx a
    · simp [xh, Function.extend_apply' _ _ _ hj]
  obtain ⟨xs, hxs, hsum⟩ := h k hk (b ∘ e.symm) xh hxh0 (by
    funext i
    have := congrFun hAx (e.symm i)
    rw [key] at this
    simpa using this)
  -- pieces vanish off the range
  have hoff : ∀ l j, (¬ ∃ a, φ a = j) → xs l j = 0 := by
    intro l j hj
    have hs : ∑ l', xs l' j = 0 := by
      have := congrFun hsum j
      rw [Finset.sum_apply] at this
      rw [this]; simp [xh, Function.extend_apply' _ _ _ hj]
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun l' _ => (hxs l').1 j)).1 hs l
      (Finset.mem_univ _)
  have hext : ∀ l, Function.extend φ (xs l ∘ φ) 0 = xs l := by
    intro l; funext j
    by_cases hj : ∃ a, φ a = j
    · obtain ⟨a, rfl⟩ := hj; simp [hφ.extend_apply]
    · simp [Function.extend_apply' _ _ _ hj, hoff l j hj]
  refine ⟨fun l => xs l ∘ φ, fun l => ⟨fun j => (hxs l).1 (φ j), ?_⟩, ?_⟩
  · funext i
    rw [key, hext, (hxs l).2]
    simp
  · funext a
    have := congrFun hsum (φ a)
    rw [Finset.sum_apply] at this
    rw [Finset.sum_apply]
    simpa [xh, hφ.extend_apply] using this

theorem hasIDP_of_IDPInt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (M : ℕ) (hM : 0 < M)
    (h : IDPInt A M) (b : Fin m → ℤ) :
    HasIDP ((M : ℝ) • {x : Fin n → ℝ | (∀ j, 0 ≤ x j) ∧
        (fun i => ∑ j, (A i j : ℝ) * x j) = castVec b}) := by
  intro k x hx
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨y, -, hy⟩ := Set.mem_smul_set.1 hx
    refine ⟨Fin.elim0, fun j => j.elim0, ?_⟩
    funext j
    have := congrFun hy j
    simp [castVec] at this
    exact_mod_cast this.symm
  · obtain ⟨y, hy, hyx⟩ := Set.mem_smul_set.1 hx
    obtain ⟨z, ⟨hz0, hzA⟩, hzy⟩ := Set.mem_smul_set.1 hy
    have hxz : ∀ j, (x j : ℝ) = (k : ℝ) * ((M : ℝ) * z j) := by
      intro j
      have := congrFun hyx j
      rw [← hzy] at this
      simp [castVec] at this
      linarith
    have hx0 : 0 ≤ x := by
      intro j
      have h1 := hxz j
      have : (0 : ℝ) ≤ (x j : ℝ) := by rw [h1]; have := hz0 j; positivity
      exact_mod_cast this
    have hAx : A *ᵥ x = ((k * M : ℕ) : ℤ) • b := by
      funext i
      have hb := congrFun hzA i
      simp only [castVec] at hb
      have : (((A *ᵥ x) i : ℤ) : ℝ) = ((((k * M : ℕ) : ℤ) • b) i : ℝ) := by
        simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
        push_cast
        simp_rw [hxz]
        rw [← hb, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      exact_mod_cast this
    obtain ⟨xs, hxs, hsum⟩ := h k hk b x hx0 hAx
    refine ⟨xs, fun l => ?_, hsum.symm⟩
    obtain ⟨hl0, hlA⟩ := hxs l
    have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    refine Set.mem_smul_set.2 ⟨(M : ℝ)⁻¹ • castVec (xs l), ⟨fun j => ?_, ?_⟩, ?_⟩
    · simp only [castVec, Pi.smul_apply, smul_eq_mul]
      have : (0 : ℝ) ≤ (xs l j : ℝ) := by exact_mod_cast hl0 j
      positivity
    · funext i
      have := congrFun hlA i
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
      have hr : (∑ j, (A i j : ℝ) * (xs l j : ℝ)) = (M : ℝ) * (b i : ℝ) := by
        exact_mod_cast this
      simp only [castVec, Pi.smul_apply, smul_eq_mul]
      calc ∑ j, (A i j : ℝ) * ((M : ℝ)⁻¹ * (xs l j : ℝ))
          = (M : ℝ)⁻¹ * ∑ j, (A i j : ℝ) * (xs l j : ℝ) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        _ = (b i : ℝ) := by rw [hr]; field_simp
    · rw [smul_smul, mul_inv_cancel₀ hMr, one_smul]

theorem IDPInt_of_hasIDP {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (M : ℕ) (hM : 0 < M)
    (h : ∀ b : Fin m → ℤ, HasIDP ((M : ℝ) • {x : Fin n → ℝ | (∀ j, 0 ≤ x j) ∧
        (fun i => ∑ j, (A i j : ℝ) * x j) = castVec b})) : IDPInt A M := by
  intro k hk b x hx hAx
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hmem : castVec x ∈ (k : ℝ) • ((M : ℝ) • {x : Fin n → ℝ | (∀ j, 0 ≤ x j) ∧
        (fun i => ∑ j, (A i j : ℝ) * x j) = castVec b}) := by
    refine Set.mem_smul_set.2 ⟨(k : ℝ)⁻¹ • castVec x, Set.mem_smul_set.2
      ⟨((k : ℝ) * M)⁻¹ • castVec x, ⟨fun j => ?_, ?_⟩, ?_⟩, ?_⟩
    · simp only [castVec, Pi.smul_apply, smul_eq_mul]
      have : (0 : ℝ) ≤ (x j : ℝ) := by exact_mod_cast hx j
      positivity
    · funext i
      have := congrFun hAx i
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
      have hr : (∑ j, (A i j : ℝ) * (x j : ℝ)) = ((k : ℝ) * M) * (b i : ℝ) := by
        exact_mod_cast this
      simp only [castVec, Pi.smul_apply, smul_eq_mul]
      calc ∑ j, (A i j : ℝ) * (((k : ℝ) * M)⁻¹ * (x j : ℝ))
          = ((k : ℝ) * M)⁻¹ * ∑ j, (A i j : ℝ) * (x j : ℝ) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        _ = (b i : ℝ) := by rw [hr]; field_simp
    · rw [smul_smul, _root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hMr, one_mul]
    · rw [smul_smul, mul_inv_cancel₀ hkr, one_smul]
  obtain ⟨xs, hxs, hsum⟩ := h b k x hmem
  refine ⟨xs, fun l => ?_, hsum.symm⟩
  obtain ⟨z, ⟨hz0, hzA⟩, hzx⟩ := Set.mem_smul_set.1 (hxs l)
  have hxz : ∀ j, (xs l j : ℝ) = (M : ℝ) * z j := by
    intro j; have := congrFun hzx j; simp [castVec] at this; linarith
  refine ⟨fun j => ?_, ?_⟩
  · have : (0 : ℝ) ≤ (xs l j : ℝ) := by rw [hxz]; have := hz0 j; positivity
    exact_mod_cast this
  · funext i
    have hb := congrFun hzA i
    simp only [castVec] at hb
    have : (((A *ᵥ xs l) i : ℤ) : ℝ) = ((((M : ℕ) : ℤ) • b) i : ℝ) := by
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      push_cast
      simp_rw [hxz]
      rw [← hb, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    exact_mod_cast this

end IDPDilation.C15Aux

open Matrix

namespace IDPDilation.C15Aux

section
variable {ρ τ : Type} [DecidableEq τ]

theorem td_zero_aux (B : Matrix τ ρ ℤ) {d : ℕ} {S : Finset τ} (h : DualTDLe B d S) :
    d = 0 → S = ∅ := by
  induction h with
  | empty d => intro _; rfl
  | split d S T _ hS _ _ _ _ ihS _ =>
    intro hd; exact absurd (ihS hd) hS.ne_empty
  | remove d S i _ _ _ => intro hd; omega

theorem td_zero (B : Matrix τ ρ ℤ) {S : Finset τ} (h : DualTDLe B 0 S) : S = ∅ :=
  td_zero_aux B h rfl

theorem td_succ (B : Matrix τ ρ ℤ) {d : ℕ} {S : Finset τ} (h : DualTDLe B d S) :
    DualTDLe B (d + 1) S := by
  induction h with
  | empty d => exact .empty _
  | split d S T hd hS hT hsep _ _ ihS ihT => exact .split _ S T hd hS hT hsep ihS ihT
  | remove d S i hi _ ih => exact .remove _ S i hi ih

theorem td_mono (B : Matrix τ ρ ℤ) {d d' : ℕ} {S : Finset τ} (h : DualTDLe B d S)
    (hd : d ≤ d') : DualTDLe B d' S := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hd
  induction c with
  | zero => simpa using h
  | succ c ih => rw [← add_assoc]; exact td_succ B (ih (by omega))

theorem td_transfer {ρ' τ' : Type} [DecidableEq τ'] (B : Matrix τ ρ ℤ) {d : ℕ} {S : Finset τ}
    (h : DualTDLe B d S) (f : τ' → τ) (u : ρ' → ρ) :
    ∀ S' : Finset τ', Set.InjOn f S' → (∀ j ∈ S', f j ∈ S) →
      DualTDLe (B.submatrix f u) d S' := by
  induction h with
  | empty d =>
    intro S' _ hmap
    have : S' = ∅ := by
      ext j; simp only [Finset.notMem_empty, iff_false]
      intro hj; have := hmap j hj; simp at this
    rw [this]; exact .empty _
  | split d S T hdisj hS hT hsep _ _ ihS ihT =>
    intro S' hinj hmap
    set S1 := S'.filter (fun j => f j ∈ S)
    set S2 := S'.filter (fun j => f j ∈ T)
    have hU : S' = S1 ∪ S2 := by
      ext j
      simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hj
        rcases Finset.mem_union.1 (hmap j hj) with h | h
        · exact Or.inl ⟨hj, h⟩
        · exact Or.inr ⟨hj, h⟩
      · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
    have h1 := ihS S1 (hinj.mono (by intro j hj; exact (Finset.mem_filter.1 hj).1))
      (fun j hj => (Finset.mem_filter.1 hj).2)
    have h2 := ihT S2 (hinj.mono (by intro j hj; exact (Finset.mem_filter.1 hj).1))
      (fun j hj => (Finset.mem_filter.1 hj).2)
    rcases S1.eq_empty_or_nonempty with he1 | hn1
    · rw [hU, he1, Finset.empty_union]; exact h2
    rcases S2.eq_empty_or_nonempty with he2 | hn2
    · rw [hU, he2, Finset.union_empty]; exact h1
    rw [hU]
    refine .split _ S1 S2 ?_ hn1 hn2 ?_ h1 h2
    · rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact Finset.disjoint_left.1 hdisj (Finset.mem_filter.1 hj1).2 (Finset.mem_filter.1 hj2).2
    · intro j hj j' hj' a
      exact hsep (f j) (Finset.mem_filter.1 hj).2 (f j') (Finset.mem_filter.1 hj').2 (u a)
  | remove d S i hi hS ih =>
    intro S' hinj hmap
    by_cases hex : ∃ j ∈ S', f j = i
    · obtain ⟨j, hj, hfj⟩ := hex
      have hE : DualTDLe (B.submatrix f u) d (S'.erase j) := by
        refine ih _ (hinj.mono (by intro x hx; exact Finset.mem_of_mem_erase hx)) ?_
        intro x hx
        have hx' := Finset.mem_of_mem_erase hx
        rcases Finset.mem_insert.1 (hmap x hx') with h | h
        · exfalso
          exact Finset.ne_of_mem_erase hx (hinj hx' hj (h.trans hfj.symm))
        · exact h
      have := DualTDLe.remove d (S'.erase j) j (Finset.notMem_erase j S') hE
      rwa [Finset.insert_erase hj] at this
    · simp only [not_exists, not_and] at hex
      refine td_succ _ (ih S' hinj ?_)
      intro x hx
      rcases Finset.mem_insert.1 (hmap x hx) with h | h
      · exact absurd h (hex x hx)
      · exact h

theorem td_add (B : Matrix τ ρ ℤ) {e : ℕ} {S : Finset τ} (h : DualTDLe B e S)
    (R : Finset τ) : DualTDLe B (e + R.card) (R ∪ S) := by
  induction R using Finset.induction_on with
  | empty => simpa using h
  | insert a R ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.insert_union, ← add_assoc]
    by_cases haS : a ∈ R ∪ S
    · rw [Finset.insert_eq_of_mem haS]; exact td_succ B ih
    · exact .remove _ _ a haS ih

def Sep (B : Matrix τ ρ ℤ) (p q : Finset τ × Finset τ) : Prop :=
  ∀ j ∈ p.1 ∪ p.2, ∀ j' ∈ q.1 ∪ q.2, ∀ a, B j a = 0 ∨ B j' a = 0

theorem td_decomp_aux (B : Matrix τ ρ ℤ) {d : ℕ} {S : Finset τ} (h : DualTDLe B d S) :
    ∀ e, d = e + 1 → ∃ L : List (Finset τ × Finset τ),
      (∀ p ∈ L, p.1.card ≤ 1 ∧ DualTDLe B e p.2 ∧ p.1 ∪ p.2 ⊆ S) ∧
      (∀ j ∈ S, ∃ p ∈ L, j ∈ p.1 ∪ p.2) ∧ L.Pairwise (Sep B) := by
  induction h with
  | empty d =>
    intro e _
    exact ⟨[], by simp, by simp, List.Pairwise.nil⟩
  | split d S T _ _ _ hsep _ _ ihS ihT =>
    intro e he
    obtain ⟨L1, h1, c1, p1⟩ := ihS e he
    obtain ⟨L2, h2, c2, p2⟩ := ihT e he
    refine ⟨L1 ++ L2, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨a, b, c⟩ := h1 p hp
        exact ⟨a, b, c.trans Finset.subset_union_left⟩
      · obtain ⟨a, b, c⟩ := h2 p hp
        exact ⟨a, b, c.trans Finset.subset_union_right⟩
    · intro j hj
      rcases Finset.mem_union.1 hj with hj | hj
      · obtain ⟨p, hp, hjp⟩ := c1 j hj; exact ⟨p, List.mem_append_left _ hp, hjp⟩
      · obtain ⟨p, hp, hjp⟩ := c2 j hj; exact ⟨p, List.mem_append_right _ hp, hjp⟩
    · rw [List.pairwise_append]
      refine ⟨p1, p2, ?_⟩
      intro p hp q hq j hj j' hj' a
      exact hsep j ((h1 p hp).2.2 hj) j' ((h2 q hq).2.2 hj') a
  | remove d S i _ hS _ =>
    intro e he
    have hde : d = e := by omega
    subst hde
    refine ⟨[({i}, S)], ?_, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp, hS, ?_⟩
      intro x hx
      simp only [Finset.mem_union, Finset.mem_singleton] at hx
      rcases hx with rfl | hx
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem hx
    · intro j hj
      refine ⟨({i}, S), List.mem_singleton_self _, ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · simp
      · simp [hj]
    · exact List.pairwise_singleton _ _

end

end IDPDilation.C15Aux

open Matrix

namespace IDPDilation.C15Aux

theorem two_stage {r n : ℕ} {t s : Fin n → ℕ} (C : (i : Fin n) → Matrix (Fin (t i)) (Fin r) ℤ)
    (D : (i : Fin n) → Matrix (Fin (t i)) (Fin (s i)) ℤ) (M : ℕ)
    (hconc : ∀ (k : ℕ), 0 < k → ∀ (b : (i : Fin n) → Fin (t i) → ℤ) (v : Fin r → ℤ)
        (x : (i : Fin n) → Fin (s i) → ℤ), 0 ≤ v → (∀ i, 0 ≤ x i) →
        (∀ i, C i *ᵥ v + D i *ᵥ x i = ((k * M : ℕ) : ℤ) • b i) →
        ∃ (vs : Fin k → Fin r → ℤ) (xs : Fin k → (i : Fin n) → Fin (s i) → ℤ),
          (∀ j, 0 ≤ vs j) ∧ (∀ j i, 0 ≤ xs j i) ∧
          (∀ j i, C i *ᵥ vs j + D i *ᵥ xs j i = (M : ℤ) • b i) ∧
          ∑ j, vs j = v ∧ ∀ i, ∑ j, xs j i = x i)
    (T : Matrix (Σ l, Fin (t l)) (Fin r ⊕ Σ l, Fin (s l)) ℤ)
    (hTl : ∀ l a q, T ⟨l, a⟩ (Sum.inl q) = C l a q)
    (hTd : ∀ l a b, T ⟨l, a⟩ (Sum.inr ⟨l, b⟩) = D l a b)
    (hT0 : ∀ l a l' b, l' ≠ l → T ⟨l, a⟩ (Sum.inr ⟨l', b⟩) = 0) : IDPInt T M := by
  have key : ∀ (y : Fin r ⊕ (Σ l, Fin (s l)) → ℤ) l a, (T *ᵥ y) ⟨l, a⟩ =
      (C l *ᵥ fun q => y (.inl q)) a + (D l *ᵥ fun b => y (.inr ⟨l, b⟩)) a := by
    intro y l a
    simp only [mulVec, dotProduct]
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    congr 1
    · exact Finset.sum_congr rfl fun q _ => by rw [hTl]
    · rw [Finset.sum_eq_single l]
      · exact Finset.sum_congr rfl fun b _ => by rw [hTd]
      · intro l' _ hl'
        exact Finset.sum_eq_zero fun b _ => by rw [hT0 l a l' b hl', zero_mul]
      · simp
  intro k hk bT x hx hTx
  obtain ⟨vs, xs, hvs, hxs, hA, hv, hx'⟩ := hconc k hk (fun l a => bT ⟨l, a⟩)
    (fun q => x (.inl q)) (fun l b => x (.inr ⟨l, b⟩)) (fun q => hx _) (fun l b => hx _) (by
      intro l; funext a
      have := congrFun hTx ⟨l, a⟩
      rw [key] at this
      simp only [Pi.add_apply, Pi.smul_apply] at this ⊢
      exact this)
  refine ⟨fun j => Sum.elim (vs j) (fun p => xs j p.1 p.2), fun j => ⟨?_, ?_⟩, ?_⟩
  · intro c
    cases c with
    | inl q => exact hvs j q
    | inr p => exact hxs j p.1 p.2
  · funext p
    obtain ⟨l, a⟩ := p
    rw [key]
    have := congrFun (hA j l) a
    simp only [Pi.add_apply, Pi.smul_apply, Sum.elim_inl, Sum.elim_inr] at this ⊢
    exact this
  · funext c
    rw [Finset.sum_apply]
    cases c with
    | inl q =>
      have := congrFun hv q; rw [Finset.sum_apply] at this; simpa using this
    | inr p =>
      have := congrFun (hx' p.1) p.2; rw [Finset.sum_apply] at this; simpa using this

end IDPDilation.C15Aux

open Matrix

namespace IDPDilation.C15Aux

def PStmt (Δ e : ℕ) : Prop := ∀ r : ℕ, ∃ N : ℕ, 0 < N ∧
  ∀ {ρ τ : Type} [Fintype ρ] [Fintype τ] [DecidableEq ρ] [DecidableEq τ] (A : Matrix ρ τ ℤ),
    (∀ i j, |A i j| ≤ (Δ : ℤ)) → ∀ R S : Finset τ, R.card ≤ r → R ∪ S = Finset.univ →
    DualTDLe A.transpose e S → IDPInt A N

theorem step (Δ e : ℕ) (IH : PStmt Δ e) : PStmt Δ (e + 1) := by
  intro r
  obtain ⟨N, hN, hIH⟩ := IH (r + 1)
  obtain ⟨U, hU⟩ := klein_reuter_graver_bound (r + (e + 1)) Δ
  have h14 := fun q : ℕ => lemma_14 q U N hN
  choose Mf hMf _ hMf14 using h14
  refine ⟨∏ q ∈ Finset.range (r + 1), Mf q, Finset.prod_pos (fun q _ => hMf q), ?_⟩
  intro ρ τ _ _ _ _ A hA R S hR hRS hS
  classical
  suffices hmain : IDPInt A (Mf R.card) by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem Mf
      (Finset.mem_range.2 (Nat.lt_succ_of_le hR))
    have hpos : 0 < ∏ q ∈ Finset.range (r + 1), Mf q := Finset.prod_pos (fun q _ => hMf q)
    have hc0 : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hc; exact absurd hc hpos.ne')
    rw [hc, mul_comm]
    exact idp_mul A _ c hc0 hmain
  obtain ⟨L0, hL, hcov, hpw⟩ := td_decomp_aux Aᵀ hS e rfl
  set L : List (Finset τ × Finset τ) := (∅, ∅) :: L0 with hLdef
  set n := L.length with hn
  have hn0 : 0 < n := by simp [n, L]
  let blk : Fin n → Finset τ × Finset τ := fun l => L.get l
  have hblk : ∀ l, (blk l).1.card ≤ 1 ∧ DualTDLe Aᵀ e (blk l).2 := by
    intro l
    have hm : blk l ∈ L := List.get_mem L l
    rcases List.mem_cons.1 hm with h | h
    · rw [h]; exact ⟨by simp, .empty _⟩
    · exact ⟨(hL _ h).1, (hL _ h).2.1⟩
  have hcovL : ∀ j ∈ S, ∃ l, j ∈ (blk l).1 ∪ (blk l).2 := by
    intro j hj
    obtain ⟨p, hp, hjp⟩ := hcov j hj
    obtain ⟨l, hl⟩ := List.mem_iff_get.1 (List.mem_cons_of_mem _ hp : p ∈ L)
    exact ⟨l, by rw [show blk l = p from hl]; exact hjp⟩
  have hpwL : L.Pairwise (Sep Aᵀ) := by
    refine List.Pairwise.cons ?_ hpw
    intro q _ j hj
    simp at hj
  have hsepL : ∀ l l', l ≠ l' → Sep Aᵀ (blk l) (blk l') := by
    intro l l' hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact List.pairwise_iff_get.1 hpwL l l' h
    · intro j hj j' hj' a
      exact (List.pairwise_iff_get.1 hpwL l' l h j' hj' j hj a).symm
  let Bc : Fin n → Finset τ := fun l => ((blk l).1 ∪ (blk l).2) \ R
  let g : ρ → Fin n := fun i =>
    if h : ∃ l, ∃ j ∈ Bc l, A i j ≠ 0 then h.choose else ⟨0, hn0⟩
  have hg : ∀ i l j, j ∈ Bc l → A i j ≠ 0 → g i = l := by
    intro i l j hj hAij
    have hex : ∃ l, ∃ j ∈ Bc l, A i j ≠ 0 := ⟨l, j, hj, hAij⟩
    simp only [g, dif_pos hex]
    obtain ⟨j1, hj1, hA1⟩ := hex.choose_spec
    by_contra hne
    rcases hsepL _ _ hne j1 (Finset.mem_sdiff.1 hj1).1 j (Finset.mem_sdiff.1 hj).1 i with h | h
    · exact hA1 h
    · exact hAij h
  let t : Fin n → ℕ := fun l => Fintype.card {i // g i = l}
  let rowsOf : (l : Fin n) → Fin (t l) → ρ := fun l a =>
    ((Fintype.equivFin {i // g i = l}).symm a).1
  have hrows : ∀ l a, g (rowsOf l a) = l := fun l a => ((Fintype.equivFin _).symm a).2
  let rowEq : (Σ l, Fin (t l)) ≃ ρ :=
    (Equiv.sigmaCongrRight fun l => (Fintype.equivFin {i // g i = l}).symm).trans
      (Equiv.sigmaFiberEquiv g)
  have hrowEq : ∀ p, rowEq p = rowsOf p.1 p.2 := fun p => rfl
  let s : Fin n → ℕ := fun l => (Bc l).card
  let colsOf : (l : Fin n) → Fin (s l) → τ := fun l b => ((Bc l).equivFin.symm b).1
  have hcols_mem : ∀ l b, colsOf l b ∈ Bc l := fun l b => ((Bc l).equivFin.symm b).2
  have hcols_inj : ∀ l, Function.Injective (colsOf l) := by
    intro l b b' h
    exact (Bc l).equivFin.symm.injective (Subtype.ext h)
  set r' := R.card with hr'
  let Renum : Fin r' → τ := fun q => (R.equivFin.symm q).1
  let C : (l : Fin n) → Matrix (Fin (t l)) (Fin r') ℤ := fun l => A.submatrix (rowsOf l) Renum
  let D : (l : Fin n) → Matrix (Fin (t l)) (Fin (s l)) ℤ :=
    fun l => A.submatrix (rowsOf l) (colsOf l)
  have hfc : ∀ l, Matrix.fromCols (C l) (D l) =
      A.submatrix (rowsOf l) (Sum.elim Renum (colsOf l)) := by
    intro l; ext a c; cases c <;> rfl
  -- per-block structure
  have hblock : ∀ l, ∃ R' S' : Finset (Fin r' ⊕ Fin (s l)), R'.card ≤ r + 1 ∧
      R' ∪ S' = Finset.univ ∧
      DualTDLe (A.submatrix (rowsOf l) (Sum.elim Renum (colsOf l)))ᵀ e S' := by
    intro l
    refine ⟨Finset.univ.map Function.Embedding.inl ∪
      (Finset.univ.filter (fun b => colsOf l b ∈ (blk l).1)).map Function.Embedding.inr,
      (Finset.univ.filter (fun b => colsOf l b ∈ (blk l).2)).map Function.Embedding.inr,
      ?_, ?_, ?_⟩
    · refine (Finset.card_union_le _ _).trans ?_
      rw [Finset.card_map, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have : (Finset.univ.filter (fun b => colsOf l b ∈ (blk l).1)).card ≤ (blk l).1.card :=
        Finset.card_le_card_of_injOn (colsOf l) (by intro b hb; exact (Finset.mem_filter.1 hb).2)
          ((hcols_inj l).injOn)
      have := (hblk l).1
      omega
    · ext c
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, Finset.mem_filter,
        true_and, iff_true]
      cases c with
      | inl q => exact Or.inl (Or.inl ⟨q, rfl⟩)
      | inr b =>
        have hb := (Finset.mem_sdiff.1 (hcols_mem l b)).1
        rcases Finset.mem_union.1 hb with h | h
        · exact Or.inl (Or.inr ⟨b, h, rfl⟩)
        · exact Or.inr ⟨b, h, rfl⟩
    · rw [Matrix.transpose_submatrix]
      refine td_transfer Aᵀ (hblk l).2 _ _ _ ?_ ?_
      · intro x hx y hy hxy
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_univ, true_and] at hx hy
        obtain ⟨b, _, rfl⟩ := hx
        obtain ⟨b', _, rfl⟩ := hy
        simp only [Function.Embedding.inr_apply, Sum.elim_inr] at hxy
        rw [hcols_inj l hxy]
      · intro x hx
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨b, hb, rfl⟩ := hx
        simpa using hb
  have hIDPb : ∀ l, IDPInt (Matrix.fromCols (C l) (D l)) N := by
    intro l
    obtain ⟨R', S', hR', hRS', hS'⟩ := hblock l
    rw [hfc]
    exact hIH _ (fun a c => hA _ _) R' S' hR' hRS' hS'
  have hGrav : ∀ l (y : Fin r' ⊕ Fin (s l) → ℤ), Matrix.fromCols (C l) (D l) *ᵥ y = 0 →
      ∃ gs : List (Fin r' ⊕ Fin (s l) → ℤ),
        (∀ g ∈ gs, Matrix.fromCols (C l) (D l) *ᵥ g = 0 ∧
          (∀ j, 0 ≤ g j * y j ∧ |g j| ≤ |y j|) ∧ ∀ j, |g j| ≤ (U : ℤ)) ∧ gs.sum = y := by
    intro l
    obtain ⟨R', S', hR', hRS', hS'⟩ := hblock l
    rw [hfc]
    refine hU _ (fun a c => hA _ _) ?_
    have := td_add _ hS' R'
    rw [hRS'] at this
    exact td_mono _ this (by omega)
  have hconc := hMf14 r' n t s C D hIDPb hGrav
  let Ψ : Fin r' ⊕ (Σ l, Fin (s l)) → τ := Sum.elim Renum (fun p => colsOf p.1 p.2)
  have hT := two_stage C D (Mf r') hconc (A.submatrix rowEq Ψ) (fun l a q => rfl)
    (fun l a b => rfl) (by
      intro l a l' b hne
      show A (rowsOf l a) (colsOf l' b) = 0
      by_contra hne0
      have := hg (rowsOf l a) l' (colsOf l' b) (hcols_mem l' b) hne0
      rw [hrows] at this
      exact hne this.symm)
  have hcovR : ∀ j, j ∉ R → ∃ l, j ∈ Bc l := by
    intro j hj
    have hjS : j ∈ S := by
      have : j ∈ R ∪ S := by rw [hRS]; exact Finset.mem_univ j
      rcases Finset.mem_union.1 this with h | h
      · exact absurd h hj
      · exact h
    obtain ⟨l, hl⟩ := hcovL j hjS
    exact ⟨l, Finset.mem_sdiff.2 ⟨hl, hj⟩⟩
  let ψ : τ → Fin r' ⊕ (Σ l, Fin (s l)) := fun j =>
    if h : j ∈ R then .inl (R.equivFin ⟨j, h⟩)
    else .inr ⟨(hcovR j h).choose, (Bc _).equivFin ⟨j, (hcovR j h).choose_spec⟩⟩
  have hΨψ : ∀ j, Ψ (ψ j) = j := by
    intro j
    by_cases h : j ∈ R
    · simp [ψ, Ψ, h, Renum]
    · simp [ψ, Ψ, h, colsOf]
  have hinj : Function.Injective ψ := Function.LeftInverse.injective hΨψ
  have := idp_reindex _ _ hT rowEq.symm ψ hinj
  convert this using 1
  ext i j
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply, hΨψ]

end IDPDilation.C15Aux

open Matrix

namespace IDPDilation.C15Aux

open FourBlockIP.FPT

theorem base (Δ : ℕ) : PStmt Δ 0 := by
  intro r
  refine ⟨_, (lemma_8 r Δ).1, ?_⟩
  intro ρ τ _ _ _ _ A hA R S hR hRS hS
  have hS0 := td_zero _ hS
  subst hS0
  rw [Finset.union_empty] at hRS
  subst hRS
  rw [Finset.card_univ] at hR
  let A' : Matrix (Fin (Fintype.card ρ)) (Fin (Fintype.card τ)) ℤ :=
    A.submatrix (Fintype.equivFin ρ).symm (Fintype.equivFin τ).symm
  have hmem : (⟨_, _, A'⟩ : SizedMatrix) ∈ {S : SizedMatrix | (∀ i j, |S.2.2 i j| ≤ (Δ : ℤ)) ∧
      (Finset.univ.filter (fun j => ∃ i, S.2.2 i j ≠ 0)).card ≤ r} := by
    refine ⟨fun i j => hA _ _, ?_⟩
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact hR
  have h' := IDPInt_of_hasIDP A' _ (lemma_8 r Δ).1 (fun b => few_columns_idp r Δ _ _ A' hmem b)
  have := idp_reindex A' _ h' (Fintype.equivFin ρ) (Fintype.equivFin τ) (Equiv.injective _)
  convert this using 1
  ext i j
  simp [A']

theorem allP (Δ : ℕ) : ∀ e, PStmt Δ e := by
  intro e
  induction e with
  | zero => exact base Δ
  | succ e ih => exact step Δ e ih

theorem corollary_15 (d Δ : ℕ) : ∃ M : ℕ, 0 < M ∧
    IDPAfterDilation {S : SizedMatrix | (∀ i j, |S.2.2 i j| ≤ (Δ : ℤ)) ∧
      IDPDilation.DualTDLe S.2.2.transpose d Finset.univ} M := by
  obtain ⟨N, hN, h⟩ := allP Δ d 0
  refine ⟨N, hN, ?_⟩
  intro m n A hA b
  exact hasIDP_of_IDPInt A N hN
    (h A hA.1 ∅ Finset.univ (by simp) (by simp) hA.2) b

end IDPDilation.C15Aux

open FourBlockIP.FPT IDPDilation in
theorem solution (d Δ : ℕ) : ∃ M : ℕ, 0 < M ∧
    IDPAfterDilation {S : SizedMatrix | (∀ i j, |S.2.2 i j| ≤ (Δ : ℤ)) ∧
      IDPDilation.DualTDLe S.2.2.transpose d Finset.univ} M :=
  IDPDilation.C15Aux.corollary_15 d Δ
