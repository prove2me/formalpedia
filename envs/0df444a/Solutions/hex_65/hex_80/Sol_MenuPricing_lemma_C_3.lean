-- Prove2me | solution 1 for MenuPricing.lemma_C_3
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T14:25:43.613115+00:00
-- url     : https://prove2.me/submissions/09e1cb36-a581-4310-abf2-9d437e1459b1

import Mathlib
import Definitions.hex_76.hex_9b.Def_MenuPricing_segTree

namespace MPAux

open MenuPricing

lemma seg_big {i j : ℕ} (h : ℕ) (h2 : 2 ≤ j - i) :
    segTree i j h =
      (i, j, h) :: (segTree i ((i + j) / 2) (h + 1) ++ segTree ((i + j) / 2) j (h + 1)) := by
  rw [segTree.eq_1 i j h, if_pos h2]

lemma seg_small {i j : ℕ} (h : ℕ) (h2 : ¬ 2 ≤ j - i) : segTree i j h = [(i, j, h)] := by
  rw [segTree.eq_1 i j h, if_neg h2]

lemma seg_head (i j h : ℕ) : (i, j, h) ∈ segTree i j h := by
  by_cases h2 : 2 ≤ j - i
  · rw [seg_big h h2]
    simp
  · rw [seg_small h h2]
    simp

lemma seg_a : ∀ (k i j h : ℕ), j - i ≤ k → i < j →
    ∀ t ∈ segTree i j h, i ≤ t.1 ∧ t.1 < t.2.1 ∧ t.2.1 ≤ j ∧ h ≤ t.2.2 := by
  intro k
  induction k with
  | zero =>
    intro i j h hk hij
    omega
  | succ k ih =>
    intro i j h hk hij t ht
    by_cases h2 : 2 ≤ j - i
    · rw [seg_big h h2] at ht
      rcases List.mem_cons.mp ht with ht | ht
      · subst ht
        show i ≤ i ∧ i < j ∧ j ≤ j ∧ h ≤ h
        omega
      · rcases List.mem_append.mp ht with ht | ht
        · have h3 := ih i ((i + j) / 2) (h + 1) (by omega) (by omega) t ht
          omega
        · have h3 := ih ((i + j) / 2) j (h + 1) (by omega) (by omega) t ht
          omega
    · rw [seg_small h h2, List.mem_singleton] at ht
      subst ht
      show i ≤ i ∧ i < j ∧ j ≤ j ∧ h ≤ h
      omega

lemma seg_b : ∀ (k i j h : ℕ), j - i ≤ k → i < j →
    (segTree i j h).length = 2 * (j - i) - 1 := by
  intro k
  induction k with
  | zero =>
    intro i j h hk hij
    omega
  | succ k ih =>
    intro i j h hk hij
    by_cases h2 : 2 ≤ j - i
    · rw [seg_big h h2, List.length_cons, List.length_append,
        ih i ((i + j) / 2) (h + 1) (by omega) (by omega),
        ih ((i + j) / 2) j (h + 1) (by omega) (by omega)]
      omega
    · rw [seg_small h h2, List.length_singleton]
      omega

lemma seg_c : ∀ (k i j h : ℕ), j - i ≤ k → i < j →
    ((segTree i j h).map fun t => (t.1, t.2.1)).Nodup := by
  intro k
  induction k with
  | zero =>
    intro i j h hk hij
    omega
  | succ k ih =>
    intro i j h hk hij
    by_cases h2 : 2 ≤ j - i
    · have hm1 : i < (i + j) / 2 := by omega
      have hm2 : (i + j) / 2 < j := by omega
      rw [seg_big h h2, List.map_cons, List.map_append, List.nodup_cons]
      refine ⟨?_, List.Nodup.append (ih _ _ _ (by omega) hm1) (ih _ _ _ (by omega) hm2) ?_⟩
      · intro hmem
        rcases List.mem_append.mp hmem with hmem | hmem
        · obtain ⟨t, ht, he⟩ := List.mem_map.mp hmem
          have h3 := seg_a _ _ _ _ le_rfl hm1 t ht
          obtain ⟨e1, e2⟩ := Prod.mk.inj he
          have e1' : t.1 = i := e1
          have e2' : t.2.1 = j := e2
          omega
        · obtain ⟨t, ht, he⟩ := List.mem_map.mp hmem
          have h3 := seg_a _ _ _ _ le_rfl hm2 t ht
          obtain ⟨e1, e2⟩ := Prod.mk.inj he
          have e1' : t.1 = i := e1
          have e2' : t.2.1 = j := e2
          omega
      · intro x hx1 hx2
        obtain ⟨t1, ht1, he1⟩ := List.mem_map.mp hx1
        obtain ⟨t2, ht2, he2⟩ := List.mem_map.mp hx2
        have a1 := seg_a _ _ _ _ le_rfl hm1 t1 ht1
        have a2 := seg_a _ _ _ _ le_rfl hm2 t2 ht2
        obtain ⟨e1, e2⟩ := Prod.mk.inj (he1.trans he2.symm)
        omega
    · rw [seg_small h h2]
      simp

lemma seg_d : ∀ (k i j h : ℕ), j - i ≤ k → i < j →
    ∀ s ∈ segTree i j h, ∀ t ∈ segTree i j h, s ≠ t → s.2.2 = t.2.2 →
      s.2.1 ≤ t.1 ∨ t.2.1 ≤ s.1 := by
  intro k
  induction k with
  | zero =>
    intro i j h hk hij
    omega
  | succ k ih =>
    intro i j h hk hij s hs t ht hne hlev
    by_cases h2 : 2 ≤ j - i
    · have hm1 : i < (i + j) / 2 := by omega
      have hm2 : (i + j) / 2 < j := by omega
      rw [seg_big h h2] at hs ht
      have lvl : ∀ u, u ∈ segTree i ((i + j) / 2) (h + 1) ++ segTree ((i + j) / 2) j (h + 1) →
          h + 1 ≤ u.2.2 := by
        intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · exact (seg_a _ _ _ _ le_rfl hm1 u hu).2.2.2
        · exact (seg_a _ _ _ _ le_rfl hm2 u hu).2.2.2
      rcases List.mem_cons.mp hs with hs | hs
      · rcases List.mem_cons.mp ht with ht | ht
        · exact absurd (hs.trans ht.symm) hne
        · exfalso
          have h3 := lvl t ht
          have h4 : s.2.2 = h := by rw [hs]
          omega
      · rcases List.mem_cons.mp ht with ht | ht
        · exfalso
          have h3 := lvl s hs
          have h4 : t.2.2 = h := by rw [ht]
          omega
        · rcases List.mem_append.mp hs with hs | hs <;> rcases List.mem_append.mp ht with ht | ht
          · exact ih _ _ _ (by omega) hm1 s hs t ht hne hlev
          · left
            have a1 := seg_a _ _ _ _ le_rfl hm1 s hs
            have a2 := seg_a _ _ _ _ le_rfl hm2 t ht
            omega
          · right
            have a1 := seg_a _ _ _ _ le_rfl hm2 s hs
            have a2 := seg_a _ _ _ _ le_rfl hm1 t ht
            omega
          · exact ih _ _ _ (by omega) hm2 s hs t ht hne hlev
    · rw [seg_small h h2, List.mem_singleton] at hs ht
      exact absurd (hs.trans ht.symm) hne

lemma seg_e : ∀ (k i j h K : ℕ), j - i ≤ k → i < j → j - i ≤ 2 ^ K →
    ∀ t ∈ segTree i j h, t.2.2 ≤ h + K := by
  intro k
  induction k with
  | zero =>
    intro i j h K hk hij
    omega
  | succ k ih =>
    intro i j h K hk hij hK t ht
    by_cases h2 : 2 ≤ j - i
    · rw [seg_big h h2] at ht
      rcases List.mem_cons.mp ht with ht | ht
      · rw [ht]
        exact Nat.le_add_right h K
      · obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := by
          rcases K with _ | K'
          · rw [pow_zero] at hK
            omega
          · exact ⟨K', rfl⟩
        rw [pow_succ] at hK
        rcases List.mem_append.mp ht with ht | ht
        · have h3 := ih i ((i + j) / 2) (h + 1) K' (by omega) (by omega)
            (by generalize 2 ^ K' = M at hK; omega) t ht
          omega
        · have h3 := ih ((i + j) / 2) j (h + 1) K' (by omega) (by omega)
            (by generalize 2 ^ K' = M at hK; omega) t ht
          omega
    · rw [seg_small h h2, List.mem_singleton] at ht
      rw [ht]
      exact Nat.le_add_right h K

lemma dec_base {a b i j : ℕ} (h : ℕ) (hc : (i = a ∧ j = b) ∨ b - a < 2) :
    decomp a b h i j = [(a, b, h)] := by
  rw [decomp.eq_1 a b h i j, if_pos hc]

lemma dec_left {a b i j : ℕ} (h : ℕ) (hc : ¬ ((i = a ∧ j = b) ∨ b - a < 2))
    (h1 : j ≤ (a + b) / 2) : decomp a b h i j = decomp a ((a + b) / 2) (h + 1) i j := by
  rw [decomp.eq_1 a b h i j, if_neg hc, if_pos h1]

lemma dec_right {a b i j : ℕ} (h : ℕ) (hc : ¬ ((i = a ∧ j = b) ∨ b - a < 2))
    (h1 : ¬ j ≤ (a + b) / 2) (h3 : (a + b) / 2 ≤ i) :
    decomp a b h i j = decomp ((a + b) / 2) b (h + 1) i j := by
  rw [decomp.eq_1 a b h i j, if_neg hc, if_neg h1, if_pos h3]

lemma dec_split {a b i j : ℕ} (h : ℕ) (hc : ¬ ((i = a ∧ j = b) ∨ b - a < 2))
    (h1 : ¬ j ≤ (a + b) / 2) (h3 : ¬ (a + b) / 2 ≤ i) :
    decomp a b h i j = decomp a ((a + b) / 2) (h + 1) i ((a + b) / 2) ++
      decomp ((a + b) / 2) b (h + 1) ((a + b) / 2) j := by
  rw [decomp.eq_1 a b h i j, if_neg hc, if_neg h1, if_neg h3]

lemma dec_sub : ∀ (k a b h i j : ℕ), b - a = k →
    ∀ t ∈ decomp a b h i j, t ∈ segTree a b h := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a b h i j hk t ht
    by_cases hc : (i = a ∧ j = b) ∨ b - a < 2
    · rw [dec_base h hc, List.mem_singleton] at ht
      rw [ht]
      exact seg_head a b h
    · have h2 : 2 ≤ b - a := by
        by_contra hlt
        exact hc (Or.inr (by omega))
      rw [seg_big h h2]
      apply List.mem_cons_of_mem
      rw [List.mem_append]
      by_cases h1 : j ≤ (a + b) / 2
      · rw [dec_left h hc h1] at ht
        exact Or.inl (ih ((a + b) / 2 - a) (by omega) a ((a + b) / 2) (h + 1) i j rfl t ht)
      · by_cases h3 : (a + b) / 2 ≤ i
        · rw [dec_right h hc h1 h3] at ht
          exact Or.inr (ih (b - (a + b) / 2) (by omega) ((a + b) / 2) b (h + 1) i j rfl t ht)
        · rw [dec_split h hc h1 h3, List.mem_append] at ht
          rcases ht with ht | ht
          · exact Or.inl (ih ((a + b) / 2 - a) (by omega) a ((a + b) / 2) (h + 1) i _ rfl t ht)
          · exact Or.inr (ih (b - (a + b) / 2) (by omega) ((a + b) / 2) b (h + 1) _ j rfl t ht)

lemma dec_inv : ∀ (k a b h i j : ℕ), b - a = k → a ≤ i → i < j → j ≤ b →
    (∀ t ∈ decomp a b h i j, i ≤ t.1 ∧ t.1 < t.2.1 ∧ t.2.1 ≤ j ∧ h ≤ t.2.2) ∧
    (decomp a b h i j).Pairwise (fun s t => s.2.1 ≤ t.1) ∧
    (¬ (i = a ∧ j = b) → ∀ t ∈ decomp a b h i j, h + 1 ≤ t.2.2) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a b h i j hk hai hij hjb
    by_cases hc : (i = a ∧ j = b) ∨ b - a < 2
    · have hab : i = a ∧ j = b := by omega
      rw [dec_base h hc]
      refine ⟨?_, List.pairwise_singleton _ _, fun hn => absurd hab hn⟩
      intro t ht
      rw [List.mem_singleton] at ht
      subst ht
      show i ≤ a ∧ a < b ∧ b ≤ j ∧ h ≤ h
      omega
    · have h2 : 2 ≤ b - a := by
        by_contra hlt
        exact hc (Or.inr (by omega))
      by_cases h1 : j ≤ (a + b) / 2
      · rw [dec_left h hc h1]
        obtain ⟨I1, I2, _⟩ :=
          ih ((a + b) / 2 - a) (by omega) a ((a + b) / 2) (h + 1) i j rfl hai hij h1
        refine ⟨fun t ht => ?_, I2, fun _ t ht => ?_⟩
        · have h4 := I1 t ht
          omega
        · have h4 := I1 t ht
          omega
      · by_cases h3 : (a + b) / 2 ≤ i
        · rw [dec_right h hc h1 h3]
          obtain ⟨I1, I2, _⟩ :=
            ih (b - (a + b) / 2) (by omega) ((a + b) / 2) b (h + 1) i j rfl h3 hij hjb
          refine ⟨fun t ht => ?_, I2, fun _ t ht => ?_⟩
          · have h4 := I1 t ht
            omega
          · have h4 := I1 t ht
            omega
        · rw [dec_split h hc h1 h3]
          obtain ⟨I1, I2, _⟩ := ih ((a + b) / 2 - a) (by omega) a ((a + b) / 2) (h + 1) i
            ((a + b) / 2) rfl hai (by omega) le_rfl
          obtain ⟨J1, J2, _⟩ := ih (b - (a + b) / 2) (by omega) ((a + b) / 2) b (h + 1)
            ((a + b) / 2) j rfl le_rfl (by omega) hjb
          refine ⟨fun t ht => ?_, ?_, fun _ t ht => ?_⟩
          · rcases List.mem_append.mp ht with ht | ht
            · have h4 := I1 t ht
              omega
            · have h4 := J1 t ht
              omega
          · rw [List.pairwise_append]
            refine ⟨I2, J2, fun s hs t ht => ?_⟩
            have h4 := I1 s hs
            have h5 := J1 t ht
            omega
          · rcases List.mem_append.mp ht with ht | ht
            · have h4 := I1 t ht
              omega
            · have h4 := J1 t ht
              omega

lemma dec_union {N : ℕ} {p : ℕ → ℝ} (hmono : ∀ x y : ℕ, x ≤ y → y ≤ N → p x ≤ p y) :
    ∀ (k a b h i j : ℕ), b - a = k → a ≤ i → i < j → j ≤ b → j ≤ N →
      (⋃ t ∈ decomp a b h i j, Set.Ico (p t.1) (p t.2.1)) = Set.Ico (p i) (p j) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a b h i j hk hai hij hjb hjN
    by_cases hc : (i = a ∧ j = b) ∨ b - a < 2
    · have hab : i = a ∧ j = b := by omega
      rw [dec_base h hc, hab.1, hab.2]
      simp
    · have h2 : 2 ≤ b - a := by
        by_contra hlt
        exact hc (Or.inr (by omega))
      by_cases h1 : j ≤ (a + b) / 2
      · rw [dec_left h hc h1]
        exact ih ((a + b) / 2 - a) (by omega) a ((a + b) / 2) (h + 1) i j rfl hai hij h1 hjN
      · by_cases h3 : (a + b) / 2 ≤ i
        · rw [dec_right h hc h1 h3]
          exact ih (b - (a + b) / 2) (by omega) ((a + b) / 2) b (h + 1) i j rfl h3 hij hjb hjN
        · rw [dec_split h hc h1 h3]
          have e1 := ih ((a + b) / 2 - a) (by omega) a ((a + b) / 2) (h + 1) i
            ((a + b) / 2) rfl hai (by omega) le_rfl (by omega)
          have e2 := ih (b - (a + b) / 2) (by omega) ((a + b) / 2) b (h + 1)
            ((a + b) / 2) j rfl le_rfl (by omega) hjb hjN
          simp only [List.mem_append, Set.iUnion_or, Set.iUnion_union_distrib]
          rw [e1, e2]
          exact Set.Ico_union_Ico_eq_Ico (hmono _ _ (by omega) (by omega))
            (hmono _ _ (by omega) hjN)

lemma cnt_single_le (x : ℕ × ℕ × ℕ) (l : ℕ) :
    (([x] : List (ℕ × ℕ × ℕ)).filter fun t => t.2.2 = l).length ≤ 1 :=
  (List.length_filter_le _ _).trans (by simp)

lemma cnt_append_le {L1 L2 : List (ℕ × ℕ × ℕ)} {l c1 c2 : ℕ}
    (h1 : (L1.filter fun t => t.2.2 = l).length ≤ c1)
    (h2 : (L2.filter fun t => t.2.2 = l).length ≤ c2) :
    ((L1 ++ L2).filter fun t => t.2.2 = l).length ≤ c1 + c2 := by
  rw [List.filter_append, List.length_append]
  omega

lemma cnt_zero {L : List (ℕ × ℕ × ℕ)} {l : ℕ} (h : ∀ t ∈ L, t.2.2 ≠ l) :
    (L.filter fun t => t.2.2 = l).length = 0 := by
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro t ht
  simpa using h t ht

lemma dec_AL : ∀ (k a b h j : ℕ), b - a = k → a < j → j ≤ b →
    ∀ l, ((decomp a b h a j).filter fun t => t.2.2 = l).length ≤ 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a b h j hk haj hjb l
    by_cases hc : (a = a ∧ j = b) ∨ b - a < 2
    · rw [dec_base h hc]
      exact cnt_single_le _ _
    · have hjb' : j ≠ b := fun e => hc (Or.inl ⟨rfl, e⟩)
      have h2 : 2 ≤ b - a := by omega
      by_cases h1 : j ≤ (a + b) / 2
      · rw [dec_left h hc h1]
        exact ih ((a + b) / 2 - a) (by omega) a ((a + b) / 2) (h + 1) j rfl haj h1 l
      · have h3 : ¬ (a + b) / 2 ≤ a := by omega
        rw [dec_split h hc h1 h3,
          dec_base (a := a) (b := (a + b) / 2) (i := a) (j := (a + b) / 2) (h + 1)
            (Or.inl ⟨rfl, rfl⟩)]
        have c2 := ih (b - (a + b) / 2) (by omega) ((a + b) / 2) b (h + 1) j rfl (by omega) hjb l
        have lv := (dec_inv _ ((a + b) / 2) b (h + 1) ((a + b) / 2) j rfl le_rfl (by omega)
          hjb).2.2 (fun e => hjb' e.2)
        by_cases hl : l = h + 1
        · have z := cnt_zero (l := l) (L := decomp ((a + b) / 2) b (h + 1) ((a + b) / 2) j)
            (fun t ht => by
              have h4 := lv t ht
              omega)
          exact cnt_append_le (cnt_single_le (a, (a + b) / 2, h + 1) l) z.le
        · have z := cnt_zero (l := l) (L := [(a, (a + b) / 2, h + 1)]) (fun t ht => by
            rw [List.mem_singleton] at ht
            rw [ht]
            exact fun e => hl e.symm)
          exact cnt_append_le z.le c2

lemma dec_AR : ∀ (k a b h i : ℕ), b - a = k → a ≤ i → i < b →
    ∀ l, ((decomp a b h i b).filter fun t => t.2.2 = l).length ≤ 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a b h i hk hai hib l
    by_cases hc : (i = a ∧ b = b) ∨ b - a < 2
    · rw [dec_base h hc]
      exact cnt_single_le _ _
    · have hia : i ≠ a := fun e => hc (Or.inl ⟨e, rfl⟩)
      have h2 : 2 ≤ b - a := by omega
      have h1 : ¬ b ≤ (a + b) / 2 := by omega
      by_cases h3 : (a + b) / 2 ≤ i
      · rw [dec_right h hc h1 h3]
        exact ih (b - (a + b) / 2) (by omega) ((a + b) / 2) b (h + 1) i rfl h3 hib l
      · rw [dec_split h hc h1 h3,
          dec_base (a := (a + b) / 2) (b := b) (i := (a + b) / 2) (j := b) (h + 1)
            (Or.inl ⟨rfl, rfl⟩)]
        have c1 := ih ((a + b) / 2 - a) (by omega) a ((a + b) / 2) (h + 1) i rfl hai (by omega) l
        have lv := (dec_inv _ a ((a + b) / 2) (h + 1) i ((a + b) / 2) rfl hai (by omega)
          le_rfl).2.2 (fun e => hia e.1)
        by_cases hl : l = h + 1
        · have z := cnt_zero (l := l) (L := decomp a ((a + b) / 2) (h + 1) i ((a + b) / 2))
            (fun t ht => by
              have h4 := lv t ht
              omega)
          exact cnt_append_le z.le (cnt_single_le ((a + b) / 2, b, h + 1) l)
        · have z := cnt_zero (l := l) (L := [((a + b) / 2, b, h + 1)]) (fun t ht => by
            rw [List.mem_singleton] at ht
            rw [ht]
            exact fun e => hl e.symm)
          exact cnt_append_le c1 z.le

lemma dec_gen : ∀ (k a b h i j : ℕ), b - a = k → a ≤ i → i < j → j ≤ b →
    ∀ l, ((decomp a b h i j).filter fun t => t.2.2 = l).length ≤ 2 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a b h i j hk hai hij hjb l
    by_cases hc : (i = a ∧ j = b) ∨ b - a < 2
    · rw [dec_base h hc]
      exact (cnt_single_le _ _).trans (by norm_num)
    · have h2 : 2 ≤ b - a := by
        by_contra hlt
        exact hc (Or.inr (by omega))
      by_cases h1 : j ≤ (a + b) / 2
      · rw [dec_left h hc h1]
        exact ih ((a + b) / 2 - a) (by omega) a ((a + b) / 2) (h + 1) i j rfl hai hij h1 l
      · by_cases h3 : (a + b) / 2 ≤ i
        · rw [dec_right h hc h1 h3]
          exact ih (b - (a + b) / 2) (by omega) ((a + b) / 2) b (h + 1) i j rfl h3 hij hjb l
        · rw [dec_split h hc h1 h3]
          exact cnt_append_le
            (dec_AR _ a ((a + b) / 2) (h + 1) i rfl hai (by omega) l)
            (dec_AL _ ((a + b) / 2) b (h + 1) j rfl (by omega) hjb l)

end MPAux

open MenuPricing

open Set

theorem solution (N : ℕ) (hN : 1 ≤ N) (p : ℕ → ℝ) (hp : StrictMonoOn p (Iic N)) :
    (((segTree 0 N 0).map fun t => (t.1, t.2.1)).Nodup ∧ (segTree 0 N 0).length = 2 * N - 1) ∧
      ((segTree 0 N 0).map fun t => t.2.2).toFinset.card ≤ ⌈Real.logb 2 N⌉₊ + 1 ∧
      (∀ s ∈ segTree 0 N 0, ∀ t ∈ segTree 0 N 0, s ≠ t → s.2.2 = t.2.2 →
        Disjoint (Ico (p s.1) (p s.2.1)) (Ico (p t.1) (p t.2.1))) ∧
      ∀ i j : ℕ, i < j → j ≤ N →
        (∀ t ∈ decomp 0 N 0 i j, t ∈ segTree 0 N 0) ∧
        (decomp 0 N 0 i j).Nodup ∧
        (decomp 0 N 0 i j).Pairwise
          (fun s t => Disjoint (Ico (p s.1) (p s.2.1)) (Ico (p t.1) (p t.2.1))) ∧
        (⋃ t ∈ decomp 0 N 0 i j, Ico (p t.1) (p t.2.1)) = Ico (p i) (p j) ∧
        ∀ h : ℕ, ((decomp 0 N 0 i j).filter fun t => t.2.2 = h).length ≤ 2 := by
  have hmono : ∀ x y : ℕ, x ≤ y → y ≤ N → p x ≤ p y := fun x y hxy hy =>
    hp.monotoneOn (Set.mem_Iic.mpr (hxy.trans hy)) (Set.mem_Iic.mpr hy) hxy
  have disj : ∀ (x y : ℝ) (e s : ℕ), e ≤ s → s ≤ N →
      Disjoint (Ico x (p e)) (Ico (p s) y) := by
    intro x y e s hes hs
    rw [Set.disjoint_left]
    intro z hz hz'
    exact absurd (lt_of_lt_of_le hz.2 ((hmono e s hes hs).trans hz'.1)) (lt_irrefl _)
  refine ⟨⟨MPAux.seg_c N 0 N 0 (by omega) (by omega), ?_⟩, ?_, ?_, ?_⟩
  · have h1 := MPAux.seg_b N 0 N 0 (by omega) (by omega)
    simpa using h1
  · have hK : N ≤ 2 ^ ⌈Real.logb 2 N⌉₊ := by
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      have h1 : (N : ℝ) ≤ (2 : ℝ) ^ ⌈Real.logb 2 N⌉₊ := by
        calc (N : ℝ) = (2 : ℝ) ^ Real.logb 2 N :=
              (Real.rpow_logb (by norm_num) (by norm_num) hNpos).symm
          _ ≤ (2 : ℝ) ^ ((⌈Real.logb 2 N⌉₊ : ℕ) : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
          _ = (2 : ℝ) ^ ⌈Real.logb 2 N⌉₊ := Real.rpow_natCast 2 _
      exact_mod_cast h1
    have hsub : ((segTree 0 N 0).map fun t => t.2.2).toFinset ⊆
        Finset.range (⌈Real.logb 2 N⌉₊ + 1) := by
      intro l hl
      rw [List.mem_toFinset, List.mem_map] at hl
      obtain ⟨t, ht, rfl⟩ := hl
      have h2 := MPAux.seg_e N 0 N 0 ⌈Real.logb 2 N⌉₊ (by omega) (by omega)
        (by simpa using hK) t ht
      rw [Finset.mem_range]
      omega
    calc ((segTree 0 N 0).map fun t => t.2.2).toFinset.card
        ≤ (Finset.range (⌈Real.logb 2 N⌉₊ + 1)).card := Finset.card_le_card hsub
      _ = ⌈Real.logb 2 N⌉₊ + 1 := Finset.card_range _
  · intro s hs t ht hne hlev
    have A1 := MPAux.seg_a N 0 N 0 (by omega) (by omega) s hs
    have A2 := MPAux.seg_a N 0 N 0 (by omega) (by omega) t ht
    rcases MPAux.seg_d N 0 N 0 (by omega) (by omega) s hs t ht hne hlev with h | h
    · exact disj _ _ _ _ h (by omega)
    · exact (disj _ _ _ _ h (by omega)).symm
  · intro i j hij hjN
    obtain ⟨I1, I2, _⟩ := MPAux.dec_inv N 0 N 0 i j (by omega) (Nat.zero_le _) hij hjN
    refine ⟨fun t ht => MPAux.dec_sub N 0 N 0 i j (by omega) t ht, ?_, ?_, ?_, ?_⟩
    · exact I2.imp_of_mem (fun {s t} hs ht hst => by
        intro e
        subst e
        have h4 := I1 s hs
        omega)
    · exact I2.imp_of_mem (fun {s t} hs ht hst => by
        have h4 := I1 t ht
        exact disj _ _ _ _ hst (by omega))
    · exact MPAux.dec_union hmono N 0 N 0 i j (by omega) (Nat.zero_le _) hij hjN hjN
    · intro h
      exact MPAux.dec_gen N 0 N 0 i j (by omega) (Nat.zero_le _) hij hjN h
