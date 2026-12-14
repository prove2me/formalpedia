-- Prove2me | solution 1 for CatalyticQEC.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:22:00.602777+00:00
-- url     : https://prove2.me/submissions/a6a704c4-7ee7-485e-af3f-6b6bc157fee6

import Mathlib
import Definitions.hex_63.hex_02.Def_CatalyticQEC_Symplectic

/-!
Brun, Devetak, Hsieh, *Catalytic quantum error correction*, arXiv:quant-ph/0608027v2, Theorem 1.1 (p. 6).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators Kronecker

open CatalyticQEC

namespace P2M_71d82554

variable {n : ℕ}

abbrev E (n : ℕ) := SympVec (Fin n)

lemma sp_eq (u v : E n) : spForm u v = sp u v := rfl

lemma sp_add_left (u v w : E n) : sp (u + v) w = sp u w + sp v w := by
  rw [← sp_eq, map_add, LinearMap.add_apply]; rfl

lemma sp_add_right (u v w : E n) : sp w (u + v) = sp w u + sp w v := by
  rw [← sp_eq, map_add]; rfl

lemma sp_smul_left (c : ZMod 2) (u w : E n) : sp (c • u) w = c * sp u w := by
  rw [← sp_eq, map_smul, LinearMap.smul_apply, smul_eq_mul]; rfl

lemma sp_smul_right (c : ZMod 2) (u w : E n) : sp w (c • u) = c * sp w u := by
  rw [← sp_eq, map_smul, smul_eq_mul]; rfl

lemma sp_sub_left (u v w : E n) : sp (u - v) w = sp u w - sp v w := by
  rw [← sp_eq, map_sub, LinearMap.sub_apply]; rfl

lemma sp_sub_right (u v w : E n) : sp w (u - v) = sp w u - sp w v := by
  rw [← sp_eq, map_sub]; rfl

lemma sp_zero_left (w : E n) : sp 0 w = 0 := by
  rw [← sp_eq, map_zero, LinearMap.zero_apply]

lemma sp_zero_right (w : E n) : sp w 0 = 0 := by
  rw [← sp_eq, map_zero]

lemma sp_self (u : E n) : sp u u = 0 := by
  simp [sp, mul_comm]

lemma sp_antisymm (u v : E n) : sp u v = - sp v u := by
  simp only [sp, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma sp_comm (u v : E n) : sp u v = sp v u := by
  rw [sp_antisymm, ZMod.neg_eq_self_mod_two]

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

lemma eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  rcases zmod2_cases a with h' | h'
  · exact absurd h' h
  · exact h'

lemma eq_zero_of_sp_left (w : E n) (h : ∀ x : E n, sp x w = 0) : w = 0 := by
  classical
  ext i
  · have := h (0, Pi.single i 1)
    simp only [sp, Pi.zero_apply, zero_mul, zero_sub, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      neg_eq_zero] at this
    simpa using this
  · have := h (Pi.single i 1, 0)
    simp only [sp, Pi.zero_apply, mul_zero, sub_zero, Pi.single_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    simpa using this

lemma sp_right_zero_of_span {S : Set (E n)} {w : E n} (h : ∀ y ∈ S, sp w y = 0) :
    ∀ y ∈ Submodule.span (ZMod 2) S, sp w y = 0 := by
  intro y hy
  have hS : S ⊆ (LinearMap.ker (spForm w) : Set (E n)) := by
    intro z hz
    simp only [SetLike.mem_coe, LinearMap.mem_ker]
    exact h z hz
  have := Submodule.span_le.2 hS hy
  simpa only [LinearMap.mem_ker, sp_eq] using this

lemma sp_left_zero_of_span {S : Set (E n)} {w : E n} (h : ∀ x ∈ S, sp x w = 0) :
    ∀ x ∈ Submodule.span (ZMod 2) S, sp x w = 0 := by
  intro x hx
  rw [sp_comm]
  exact sp_right_zero_of_span (fun y hy => by rw [sp_comm]; exact h y hy) x hx

lemma sp_sum_right {ι : Type} (s : Finset ι) (f : ι → E n) (w : E n) :
    sp w (∑ i ∈ s, f i) = ∑ i ∈ s, sp w (f i) := by
  have := map_sum (spForm w) f s
  simpa only [sp_eq] using this

lemma sp_sum_left {ι : Type} (s : Finset ι) (f : ι → E n) (w : E n) :
    sp (∑ i ∈ s, f i) w = ∑ i ∈ s, sp (f i) w := by
  rw [sp_comm, sp_sum_right]
  exact Finset.sum_congr rfl (fun i _ => sp_comm _ _)

/-- the symplectic relations of a family of pairs -/
def Rel {k : ℕ} (u v : Fin k → E n) : Prop :=
  (∀ i j, sp (u i) (u j) = 0) ∧ (∀ i j, sp (v i) (v j) = 0) ∧
    (∀ i j, sp (u i) (v j) = if i = j then 1 else 0)

/-- nondegenerate subspace -/
def Nondeg (W : Submodule (ZMod 2) (E n)) : Prop :=
  ∀ w ∈ W, (∀ x ∈ W, sp x w = 0) → w = 0

lemma linInd_of_rel {k : ℕ} {u v : Fin k → E n} (h : Rel u v) :
    LinearIndependent (ZMod 2) (Sum.elim u v) := by
  classical
  obtain ⟨huu, hvv, huv⟩ := h
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hu : ∀ j, g (Sum.inl j) = 0 := by
    intro j
    have := congrArg (fun w => sp w (v j)) hg
    simp only [Fintype.sum_sum_type, sp_add_left, sp_sum_left, sp_smul_left, Sum.elim_inl,
      Sum.elim_inr, huv, hvv, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_const_zero, add_zero, sp_zero_left] at this
    exact this
  have hv : ∀ j, g (Sum.inr j) = 0 := by
    intro j
    have := congrArg (fun w => sp w (u j)) hg
    have hvu : ∀ i, sp (v i) (u j) = if j = i then 1 else 0 := fun i => by
      rw [sp_comm]; exact huv j i
    simp only [Fintype.sum_sum_type, sp_add_left, sp_sum_left, sp_smul_left, Sum.elim_inl,
      Sum.elim_inr, huu, hvu, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.sum_const_zero, zero_add, sp_zero_left] at this
    exact this
  rintro (j | j)
  · exact hu j
  · exact hv j


lemma two_eq_zero (x : ZMod 2) : x + x = 0 := by
  revert x; decide

lemma image_cons_lt {k : ℕ} (a : E n) (f : Fin k → E n) (m : ℕ) :
    (Fin.cons a f : Fin (k + 1) → E n) '' {i | (i : ℕ) < m + 1} =
      insert a (f '' {i | (i : ℕ) < m}) := by
  ext x
  simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_insert_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    cases i using Fin.cases with
    | zero => left; simp
    | succ j => right; exact ⟨j, by simpa using hi, by simp⟩
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨j.succ, by simpa using hj, by simp⟩

lemma proj_orth (a b y : E n) (hab : sp a b = 1) :
    sp a (y - sp y b • a + sp y a • b) = 0 ∧ sp b (y - sp y b • a + sp y a • b) = 0 := by
  have hba : sp b a = 1 := by rw [sp_comm]; exact hab
  constructor
  · rw [sp_add_right, sp_sub_right, sp_smul_right, sp_smul_right, sp_self, hab, sp_comm y a]
    rw [mul_zero, sub_zero, mul_one]
    exact two_eq_zero _
  · rw [sp_add_right, sp_sub_right, sp_smul_right, sp_smul_right, sp_self, hba, sp_comm y b]
    ring

lemma rel_cons {k : ℕ} {u v : Fin k → E n} (h : Rel u v) (a b : E n) (hab : sp a b = 1)
    (hu : ∀ i, sp a (u i) = 0 ∧ sp b (u i) = 0) (hv : ∀ i, sp a (v i) = 0 ∧ sp b (v i) = 0) :
    Rel (Fin.cons a u : Fin (k + 1) → E n) (Fin.cons b v : Fin (k + 1) → E n) := by
  obtain ⟨huu, hvv, huv⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp only [Fin.cons_zero]; exact sp_self a
      | succ j => simp only [Fin.cons_zero, Fin.cons_succ]; exact (hu _).1
    | succ i =>
      cases j using Fin.cases with
      | zero => simp only [Fin.cons_zero, Fin.cons_succ]; rw [sp_comm]; exact (hu _).1
      | succ j => simp only [Fin.cons_succ]; exact huu _ _
  · intro i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp only [Fin.cons_zero]; exact sp_self b
      | succ j => simp only [Fin.cons_zero, Fin.cons_succ]; exact (hv _).2
    | succ i =>
      cases j using Fin.cases with
      | zero => simp only [Fin.cons_zero, Fin.cons_succ]; rw [sp_comm]; exact (hv _).2
      | succ j => simp only [Fin.cons_succ]; exact hvv _ _
  · intro i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp only [Fin.cons_zero]; simp [hab]
      | succ j =>
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [(hv _).1, if_neg (Fin.succ_ne_zero j).symm]
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [sp_comm, (hu _).2, if_neg (Fin.succ_ne_zero i)]
      | succ j =>
        simp only [Fin.cons_succ]
        rw [huv]
        simp only [Fin.succ_inj]

theorem main (d : ℕ) : ∀ (W V : Submodule (ZMod 2) (E n)), Module.finrank (ZMod 2) W = d →
    Nondeg W → V ≤ W →
    ∃ (k : ℕ) (u v : Fin k → E n) (c ℓ : ℕ), c + ℓ ≤ k ∧ Rel u v ∧
      Submodule.span (ZMod 2) (Set.range u ∪ Set.range v) = W ∧
      Submodule.span (ZMod 2) (u '' {i | (i : ℕ) < c + ℓ} ∪ v '' {i | (i : ℕ) < c}) = V := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro W V hd hW hVW
  by_cases hW0 : W = ⊥
  · subst hW0
    have hV : V = ⊥ := le_bot_iff.1 hVW
    subst hV
    refine ⟨0, Fin.elim0, Fin.elim0, 0, 0, le_refl _,
      ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, ?_, ?_⟩
    · simp [Set.range_eq_empty]
    · simp
  have hpair : ∃ a b, a ∈ W ∧ b ∈ W ∧ sp a b = 1 ∧ ((a ∈ V ∧ b ∈ V) ∨
      (a ∈ V ∧ ∀ x ∈ V, ∀ y ∈ V, sp x y = 0) ∨ V = ⊥) := by
    by_cases hiso : ∀ x ∈ V, ∀ y ∈ V, sp x y = 0
    · by_cases hV0 : V = ⊥
      · obtain ⟨a, haW, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
        obtain ⟨b, hbW, hb⟩ : ∃ b ∈ W, sp b a ≠ 0 := by
          by_contra hcon
          push_neg at hcon
          exact ha0 (hW a haW hcon)
        exact ⟨a, b, haW, hbW, by rw [sp_comm]; exact eq_one_of_ne_zero hb,
          Or.inr (Or.inr hV0)⟩
      · obtain ⟨a, haV, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV0
        have haW := hVW haV
        obtain ⟨b, hbW, hb⟩ : ∃ b ∈ W, sp b a ≠ 0 := by
          by_contra hcon
          push_neg at hcon
          exact ha0 (hW a haW hcon)
        exact ⟨a, b, haW, hbW, by rw [sp_comm]; exact eq_one_of_ne_zero hb,
          Or.inr (Or.inl ⟨haV, hiso⟩)⟩
    · push_neg at hiso
      obtain ⟨a, haV, b, hbV, hab⟩ := hiso
      exact ⟨a, b, hVW haV, hVW hbV, eq_one_of_ne_zero hab, Or.inl ⟨haV, hbV⟩⟩
  obtain ⟨a, b, haW, hbW, hab, hmode⟩ := hpair
  have hba : sp b a = 1 := by rw [sp_comm]; exact hab
  set K : Submodule (ZMod 2) (E n) := LinearMap.ker (spForm a) ⊓ LinearMap.ker (spForm b) with hK
  have memK : ∀ w, w ∈ K ↔ sp a w = 0 ∧ sp b w = 0 := by
    intro w
    simp only [hK, Submodule.mem_inf, LinearMap.mem_ker, sp_eq]
  set W' := W ⊓ K with hW'
  set V' := V ⊓ K with hV'
  -- projection
  set π : E n → E n := fun y => y - sp y b • a + sp y a • b with hπ
  have hπK : ∀ y, π y ∈ K := fun y => (memK _).2 (proj_orth a b y hab)
  have hπeq : ∀ y, y = π y + sp y b • a - sp y a • b := by
    intro y; simp only [hπ]; abel
  have hπW : ∀ y ∈ W, π y ∈ W := by
    intro y hy
    exact W.add_mem (W.sub_mem hy (W.smul_mem _ haW)) (W.smul_mem _ hbW)
  have hlt : W' < W := by
    refine lt_of_le_of_ne inf_le_left (fun h => ?_)
    have : b ∈ W' := h ▸ hbW
    have := ((memK b).1 this.2).1
    rw [hab] at this
    exact one_ne_zero this
  have hfin : Module.finrank (ZMod 2) W' < d := hd ▸ Submodule.finrank_lt_finrank_of_lt hlt
  have hW'nd : Nondeg W' := by
    intro w hw hortho
    apply hW w hw.1
    intro y hy
    have h1 := hortho (π y) ⟨hπW y hy, hπK y⟩
    obtain ⟨hwa, hwb⟩ := (memK w).1 hw.2
    have h2 : sp (π y) w = sp y w := by
      simp only [hπ, sp_add_left, sp_sub_left, sp_smul_left, hwa, hwb, mul_zero, sub_zero,
        add_zero]
    rw [← h2]; exact h1
  have hV'W' : V' ≤ W' := inf_le_inf_right K hVW
  obtain ⟨k', u', v', c', ℓ', hk', hrel', hspanW', hspanV'⟩ :=
    ih _ hfin W' V' rfl hW'nd hV'W'
  have hu'W' : ∀ i, u' i ∈ W' := fun i => hspanW' ▸ Submodule.subset_span (Or.inl ⟨i, rfl⟩)
  have hv'W' : ∀ i, v' i ∈ W' := fun i => hspanW' ▸ Submodule.subset_span (Or.inr ⟨i, rfl⟩)
  have hu'K : ∀ i, sp a (u' i) = 0 ∧ sp b (u' i) = 0 := fun i => (memK _).1 (hu'W' i).2
  have hv'K : ∀ i, sp a (v' i) = 0 ∧ sp b (v' i) = 0 := fun i => (memK _).1 (hv'W' i).2
  have hrel := rel_cons hrel' a b hab hu'K hv'K
  have hspanW : Submodule.span (ZMod 2) (Set.range (Fin.cons a u' : Fin (k' + 1) → E n) ∪
      Set.range (Fin.cons b v' : Fin (k' + 1) → E n)) = W := by
    rw [Fin.range_cons, Fin.range_cons]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x (hx | hx)
      · rcases hx with rfl | ⟨i, rfl⟩
        · exact haW
        · exact (hu'W' i).1
      · rcases hx with rfl | ⟨i, rfl⟩
        · exact hbW
        · exact (hv'W' i).1
    · intro y hy
      have hy' : π y ∈ Submodule.span (ZMod 2) (Set.range u' ∪ Set.range v') := by
        rw [hspanW']; exact ⟨hπW y hy, hπK y⟩
      have hmono : Submodule.span (ZMod 2) (Set.range u' ∪ Set.range v') ≤
          Submodule.span (ZMod 2) (insert a (Set.range u') ∪ insert b (Set.range v')) := by
        apply Submodule.span_mono
        intro x hx
        rcases hx with hx | hx
        · exact Or.inl (Or.inr hx)
        · exact Or.inr (Or.inr hx)
      rw [hπeq y]
      refine Submodule.sub_mem _ (Submodule.add_mem _ (hmono hy') ?_) ?_
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl (Or.inl rfl)))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inl rfl)))
  rcases hmode with ⟨haV, hbV⟩ | ⟨haV, hiso⟩ | hV0
  · -- mode A: hyperbolic pair inside V
    refine ⟨k' + 1, Fin.cons a u', Fin.cons b v', c' + 1, ℓ', by omega, hrel, hspanW, ?_⟩
    rw [show c' + 1 + ℓ' = (c' + ℓ') + 1 by omega, image_cons_lt, image_cons_lt]
    apply le_antisymm
    · rw [Submodule.span_le]
      have hsub : u' '' {i | (i : ℕ) < c' + ℓ'} ∪ v' '' {i | (i : ℕ) < c'} ⊆ (V : Set (E n)) := by
        intro x hx
        have : x ∈ V' := hspanV' ▸ Submodule.subset_span hx
        exact this.1
      rintro x (hx | hx)
      · rcases hx with rfl | hx
        · exact haV
        · exact hsub (Or.inl hx)
      · rcases hx with rfl | hx
        · exact hbV
        · exact hsub (Or.inr hx)
    · intro y hy
      have hπV : π y ∈ V := V.add_mem (V.sub_mem hy (V.smul_mem _ haV)) (V.smul_mem _ hbV)
      have hy' : π y ∈ Submodule.span (ZMod 2)
          (u' '' {i | (i : ℕ) < c' + ℓ'} ∪ v' '' {i | (i : ℕ) < c'}) := by
        rw [hspanV']; exact ⟨hπV, hπK y⟩
      have hmono : Submodule.span (ZMod 2)
          (u' '' {i | (i : ℕ) < c' + ℓ'} ∪ v' '' {i | (i : ℕ) < c'}) ≤
          Submodule.span (ZMod 2) (insert a (u' '' {i | (i : ℕ) < c' + ℓ'}) ∪
            insert b (v' '' {i | (i : ℕ) < c'})) := by
        apply Submodule.span_mono
        intro x hx
        rcases hx with hx | hx
        · exact Or.inl (Or.inr hx)
        · exact Or.inr (Or.inr hx)
      rw [hπeq y]
      refine Submodule.sub_mem _ (Submodule.add_mem _ (hmono hy') ?_) ?_
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl (Or.inl rfl)))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inl rfl)))
  · -- mode B: V isotropic, a ∈ V
    have hc' : c' = 0 := by
      by_contra hc
      have hk0 : 0 < k' := by omega
      have h1 : u' ⟨0, hk0⟩ ∈ V' := hspanV' ▸ Submodule.subset_span
        (Or.inl ⟨⟨0, hk0⟩, by simp; omega, rfl⟩)
      have h2 : v' ⟨0, hk0⟩ ∈ V' := hspanV' ▸ Submodule.subset_span
        (Or.inr ⟨⟨0, hk0⟩, by simp; omega, rfl⟩)
      have h3 := hiso _ h1.1 _ h2.1
      rw [hrel'.2.2, if_pos rfl] at h3
      exact one_ne_zero h3
    subst hc'
    refine ⟨k' + 1, Fin.cons a u', Fin.cons b v', 0, ℓ' + 1, by omega, hrel, hspanW, ?_⟩
    rw [show 0 + (ℓ' + 1) = ℓ' + 1 by omega, image_cons_lt]
    simp only [Nat.not_lt_zero, Set.setOf_false, Set.image_empty, Set.union_empty,
      zero_add] at hspanV' ⊢
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x (rfl | hx)
      · exact haV
      · have : x ∈ V' := hspanV' ▸ Submodule.subset_span hx
        exact this.1
    · intro y hy
      have hya : sp y a = 0 := hiso _ hy _ haV
      have hπV : π y ∈ V := by
        simp only [hπ, hya, zero_smul, add_zero]
        exact V.sub_mem hy (V.smul_mem _ haV)
      have hy' : π y ∈ Submodule.span (ZMod 2) (u' '' {i | (i : ℕ) < ℓ'}) := by
        rw [hspanV']; exact ⟨hπV, hπK y⟩
      have hmono : Submodule.span (ZMod 2) (u' '' {i | (i : ℕ) < ℓ'}) ≤
          Submodule.span (ZMod 2) (insert a (u' '' {i | (i : ℕ) < ℓ'})) :=
        Submodule.span_mono (Set.subset_insert _ _)
      rw [hπeq y, hya, zero_smul, sub_zero]
      exact Submodule.add_mem _ (hmono hy')
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
  · -- mode C: V = ⊥
    subst hV0
    refine ⟨k' + 1, Fin.cons a u', Fin.cons b v', 0, 0, by omega, hrel, hspanW, ?_⟩
    simp


lemma mem_perp (W : Submodule (ZMod 2) (E n)) (w : E n) :
    w ∈ perp W ↔ ∀ y ∈ W, sp y w = 0 := Iff.rfl

lemma range_sub (u : Fin n → E n) (P : Fin n → Prop) :
    Set.range (fun i : {i : Fin n // P i} => u i) = u '' {i | P i} := by
  ext x
  simp only [Set.mem_range, Set.mem_image, Set.mem_setOf_eq, Subtype.exists, exists_prop]

lemma finrank_E : Module.finrank (ZMod 2) (E n) = n + n := by
  simp [E, SympVec, Bits, Module.finrank_prod, Module.finrank_fin_fun]

end P2M_71d82554

open P2M_71d82554

theorem solution (n : ℕ) (V : Submodule (ZMod 2) (SympVec (Fin n))) :
    ∃ (u v : Fin n → SympVec (Fin n)) (c ℓ : ℕ),
      IsSymplecticBasis u v ∧ 2 * c + ℓ = Module.finrank (ZMod 2) V ∧ c + ℓ ≤ n ∧
      LinearIndependent (ZMod 2)
        (Sum.elim (fun i : {i : Fin n // (i : ℕ) < c + ℓ} => u i)
          (fun i : {i : Fin n // (i : ℕ) < c} => v i)) ∧
      Submodule.span (ZMod 2) (u '' {i | (i : ℕ) < c + ℓ} ∪ v '' {i | (i : ℕ) < c}) = V ∧
      Submodule.span (ZMod 2) (u '' {i | (i : ℕ) < c} ∪ v '' {i | (i : ℕ) < c}) ⊓
          Submodule.span (ZMod 2) (u '' {i | c ≤ (i : ℕ) ∧ (i : ℕ) < c + ℓ}) = ⊥ ∧
      Submodule.span (ZMod 2) (u '' {i | (i : ℕ) < c} ∪ v '' {i | (i : ℕ) < c}) ⊔
          Submodule.span (ZMod 2) (u '' {i | c ≤ (i : ℕ) ∧ (i : ℕ) < c + ℓ}) = V ∧
      IsSymplecticSubspace
        (Submodule.span (ZMod 2) (u '' {i | (i : ℕ) < c} ∪ v '' {i | (i : ℕ) < c})) ∧
      IsIsotropic (Submodule.span (ZMod 2) (u '' {i | c ≤ (i : ℕ) ∧ (i : ℕ) < c + ℓ})) := by
  have hnd : Nondeg (⊤ : Submodule (ZMod 2) (E n)) :=
    fun w _ h => eq_zero_of_sp_left w (fun x => h x trivial)
  obtain ⟨k, u, v, c, ℓ, hk, hrel, hspan, hV⟩ := main _ ⊤ V rfl hnd le_top
  have hli := linInd_of_rel hrel
  have hspan' : Submodule.span (ZMod 2) (Set.range (Sum.elim u v)) = ⊤ := by
    rw [Set.Sum.elim_range]; exact hspan
  have hkn : k = n := by
    have h1 := finrank_span_eq_card hli
    rw [hspan', finrank_top, finrank_E, Fintype.card_sum, Fintype.card_fin] at h1
    omega
  subst hkn
  obtain ⟨huu, hvv, huv⟩ := hrel
  have hf : LinearIndependent (ZMod 2)
      (Sum.elim (fun i : {i : Fin k // (i : ℕ) < c + ℓ} => u i)
        (fun i : {i : Fin k // (i : ℕ) < c} => v i)) := by
    have hinj : Function.Injective
        (Sum.map (Subtype.val : {i : Fin k // (i : ℕ) < c + ℓ} → Fin k)
          (Subtype.val : {i : Fin k // (i : ℕ) < c} → Fin k)) :=
      Sum.map_injective.2 ⟨Subtype.val_injective, Subtype.val_injective⟩
    have := hli.comp _ hinj
    rwa [Sum.elim_comp_map] at this
  have hrange : Set.range (Sum.elim (fun i : {i : Fin k // (i : ℕ) < c + ℓ} => u i)
      (fun i : {i : Fin k // (i : ℕ) < c} => v i)) =
      u '' {i | (i : ℕ) < c + ℓ} ∪ v '' {i | (i : ℕ) < c} := by
    rw [Set.Sum.elim_range, range_sub, range_sub]
  refine ⟨u, v, c, ℓ, ⟨huu, hvv, huv, hli, hspan'⟩, ?_, hk, hf, hV, ?_, ?_, ?_, ?_⟩
  · -- dimension
    rw [← hV, ← hrange, finrank_span_eq_card hf, Fintype.card_sum,
      Fintype.card_fin_lt_of_le hk, Fintype.card_fin_lt_of_le (by omega)]
    ring
  · -- the two parts are independent
    have hdisj : Disjoint (Sum.inl '' {i : Fin k | (i : ℕ) < c} ∪ Sum.inr '' {i : Fin k | (i : ℕ) < c})
        (Sum.inl '' {i : Fin k | c ≤ (i : ℕ) ∧ (i : ℕ) < c + ℓ}) := by
      rw [Set.disjoint_left]
      rintro x (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) ⟨j, hj, hji⟩
      · simp only [Sum.inl.injEq] at hji
        subst hji
        simp only [Set.mem_setOf_eq] at hi hj
        omega
      · simp at hji
    have := hli.disjoint_span_image hdisj
    simp only [Set.image_union, Set.image_image, Sum.elim_inl, Sum.elim_inr] at this
    exact disjoint_iff.1 this
  · -- the sum is V
    rw [← Submodule.span_union, ← hV]
    congr 1
    ext x
    simp only [Set.mem_union, Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
      · exact Or.inl ⟨i, by omega, rfl⟩
      · exact Or.inr ⟨i, hi, rfl⟩
      · exact Or.inl ⟨i, hi.2, rfl⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · by_cases hic : (i : ℕ) < c
        · exact Or.inl (Or.inl ⟨i, hic, rfl⟩)
        · exact Or.inr ⟨i, ⟨by omega, hi⟩, rfl⟩
      · exact Or.inl (Or.inr ⟨i, hi, rfl⟩)
  · -- symplectic part
    unfold IsSymplecticSubspace
    rw [eq_bot_iff]
    rintro w ⟨hwW, hwP⟩
    rw [Submodule.mem_bot]
    replace hwP := (mem_perp _ _).1 hwP
    apply eq_zero_of_sp_left
    intro x
    have hx : x ∈ Submodule.span (ZMod 2) (Set.range (Sum.elim u v)) := by
      rw [hspan']; trivial
    refine sp_left_zero_of_span ?_ x hx
    rintro y ⟨j | j, rfl⟩
    · simp only [Sum.elim_inl]
      by_cases hj : (j : ℕ) < c
      · exact hwP _ (Submodule.subset_span (Or.inl ⟨j, hj, rfl⟩))
      · refine sp_right_zero_of_span ?_ w hwW
        rintro z (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
        · exact huu j i
        · rw [huv, if_neg]
          intro h; subst h; exact hj hi
    · simp only [Sum.elim_inr]
      by_cases hj : (j : ℕ) < c
      · exact hwP _ (Submodule.subset_span (Or.inr ⟨j, hj, rfl⟩))
      · refine sp_right_zero_of_span ?_ w hwW
        rintro z (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
        · rw [sp_comm, huv, if_neg]
          intro h; subst h; exact hj hi
        · exact hvv j i
  · -- isotropic part
    unfold IsIsotropic
    intro w hw
    refine (mem_perp _ _).2 ?_
    refine sp_left_zero_of_span ?_
    rintro y ⟨i, hi, rfl⟩
    refine sp_right_zero_of_span ?_ w hw
    rintro z ⟨j, hj, rfl⟩
    exact huu i j
