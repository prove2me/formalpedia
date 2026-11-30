-- Prove2me | solution 1 for FranklKupavskii2022.EMC.emc_of_trace_empty_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:14:00.706635+00:00
-- url     : https://prove2.me/submissions/81c0df71-9636-4455-8252-c3cd118c6a14

import Mathlib
import Definitions.hex_04.hex_dc.Def_FranklKupavskii2022_EMC_matchingNumber
import Definitions.hex_4a.hex_47.Def_FranklKupavskii2022_EMC_IsInitial
import Definitions.hex_69.hex_0d.Def_FranklKupavskii2022_EMC_trace
import Definitions.hex_92.hex_eb.Def_FranklKupavskii2022_EMC_CrossDependent
import Definitions.hex_6b.hex_cc.Def_FranklKupavskii2022_EMC_Nested
import Theorems.hex_d8.hex_5d.Thm_FranklKupavskii2022_EMC_cross_dependent_weighted_bound_large_x
import Theorems.hex_d2.hex_66.Thm_FranklKupavskii2022_EMC_trace_empty_shadow_bound

open FinsetFamily

namespace FranklKupavskii2022.EMC

theorem L16_sort (G : Finset ℕ) : ∀ y x : ℕ, y < x → y ∉ G → x ∉ G →
    List.Forall₂ (· ≤ ·) (insert y G).sort (insert x G).sort := by
  induction G using Finset.induction_on_min with
  | empty =>
    intro y x hyx _ _
    simp [Finset.sort_singleton, hyx.le]
  | insert a G' ha ih =>
    intro y x hyx hy hx
    simp only [Finset.mem_insert, not_or] at hy hx
    obtain ⟨hya, hyG⟩ := hy
    obtain ⟨hxa, hxG⟩ := hx
    have haG : a ∉ G' := fun h => lt_irrefl a (ha a h)
    rcases lt_or_gt_of_ne hya with hlt | hlt
    ·
      have e1 : (insert y (insert a G')).sort = y :: (insert a G').sort := by
        apply Finset.sort_insert
        · intro b hb
          rcases Finset.mem_insert.1 hb with hb | hb
          · rw [hb]; exact hlt.le
          · exact (hlt.trans (ha b hb)).le
        · simp [hya, hyG]
      rw [e1]
      rcases lt_or_gt_of_ne hxa with hxlt | hxlt
      · have e2 : (insert x (insert a G')).sort = x :: (insert a G').sort := by
          apply Finset.sort_insert
          · intro b hb
            rcases Finset.mem_insert.1 hb with hb | hb
            · rw [hb]; exact hxlt.le
            · exact (hxlt.trans (ha b hb)).le
          · simp [hxa, hxG]
        rw [e2]
        exact List.Forall₂.cons hyx.le (List.forall₂_refl _)
      · have e2 : (insert x (insert a G')).sort = a :: (insert x G').sort := by
          rw [Finset.insert_comm]
          apply Finset.sort_insert
          · intro b hb
            rcases Finset.mem_insert.1 hb with hb | hb
            · rw [hb]; exact hxlt.le
            · exact (ha b hb).le
          · simp [Ne.symm hxa, haG]
        rw [e2]
        exact List.Forall₂.cons hlt.le (ih a x hxlt haG hxG)
    ·
      have hax : a < x := hlt.trans hyx
      have e1 : (insert y (insert a G')).sort = a :: (insert y G').sort := by
        rw [Finset.insert_comm]
        apply Finset.sort_insert
        · intro b hb
          rcases Finset.mem_insert.1 hb with hb | hb
          · rw [hb]; exact hlt.le
          · exact (ha b hb).le
        · simp [Ne.symm hya, haG]
      have e2 : (insert x (insert a G')).sort = a :: (insert x G').sort := by
        rw [Finset.insert_comm]
        apply Finset.sort_insert
        · intro b hb
          rcases Finset.mem_insert.1 hb with hb | hb
          · rw [hb]; exact hax.le
          · exact (ha b hb).le
        · simp [Ne.symm hxa, haG]
      rw [e1, e2]
      exact List.Forall₂.cons le_rfl (ih y x hyx hyG hxG)

def L16dn (d : ℕ) (B : Finset ℕ) : Finset ℕ := B.image (fun x => x - d)

theorem L16dn_inj (d : ℕ) (B B' : Finset ℕ) (hB : ∀ x ∈ B, d < x) (hB' : ∀ x ∈ B', d < x)
    (h : L16dn d B = L16dn d B') : B = B' := by
  have key : ∀ C : Finset ℕ, (∀ x ∈ C, d < x) → (L16dn d C).image (fun y => y + d) = C := by
    intro C hC
    unfold L16dn
    rw [Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := C)]
    apply Finset.image_congr
    intro x hx
    simp only [Function.comp, id]
    have := hC x hx
    omega
  rw [← key B hB, ← key B' hB', h]

theorem L16dn_card (d : ℕ) (B : Finset ℕ) (hB : ∀ x ∈ B, d < x) : (L16dn d B).card = B.card := by
  unfold L16dn
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  have := hB x hx; have := hB y hy
  simp only at hxy; omega

theorem L16dn_disj (d : ℕ) (B B' : Finset ℕ) (hB : ∀ x ∈ B, d < x) (hB' : ∀ x ∈ B', d < x)
    (h : Disjoint (L16dn d B) (L16dn d B')) : Disjoint B B' := by
  rw [Finset.disjoint_left] at h ⊢
  intro x hx hx'
  apply h (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hx')

def L16fam (s : ℕ) (F : Finset (Finset ℕ)) (i : ℕ) : Finset (Finset ℕ) :=
  (F.filter (fun A => A ∩ Finset.Icc 1 (s + 1) = {i})).image (fun A => L16dn (s + 1) (A.erase i))

theorem L16_big (n s i : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 n)
    (hAi : A ∩ Finset.Icc 1 (s + 1) = {i}) : ∀ x ∈ A.erase i, s + 1 < x := by
  intro x hx
  have hxA := Finset.mem_of_mem_erase hx
  have hxi := Finset.ne_of_mem_erase hx
  have h1 := (Finset.mem_Icc.1 (hA hxA)).1
  by_contra hc
  have : x ∈ A ∩ Finset.Icc 1 (s + 1) := Finset.mem_inter.2 ⟨hxA, Finset.mem_Icc.2 ⟨h1, by omega⟩⟩
  rw [hAi, Finset.mem_singleton] at this
  exact hxi this

theorem L16_mem_i (s i : ℕ) (A : Finset ℕ) (hAi : A ∩ Finset.Icc 1 (s + 1) = {i}) : i ∈ A := by
  have : i ∈ A ∩ Finset.Icc 1 (s + 1) := by rw [hAi]; simp
  exact (Finset.mem_inter.1 this).1

theorem L16fam_card (n k s i : ℕ) (F : Finset (Finset ℕ))
    (hF : F ⊆ (Finset.Icc 1 n).powersetCard k) :
    (L16fam s F i).card = (F.filter (fun A => A ∩ Finset.Icc 1 (s + 1) = {i})).card := by
  unfold L16fam
  apply Finset.card_image_of_injOn
  intro A hA A' hA' h
  simp only [Finset.coe_filter, Set.mem_setOf_eq] at hA hA'
  have hAs := (Finset.mem_powersetCard.1 (hF hA.1)).1
  have hAs' := (Finset.mem_powersetCard.1 (hF hA'.1)).1
  have := L16dn_inj (s + 1) _ _ (L16_big n s i A hAs hA.2) (L16_big n s i A' hAs' hA'.2) h
  rw [← Finset.insert_erase (L16_mem_i s i A hA.2), ← Finset.insert_erase (L16_mem_i s i A' hA'.2), this]

theorem L16fam_sub (n k s i : ℕ) (hk : 1 ≤ k) (F : Finset (Finset ℕ))
    (hF : F ⊆ (Finset.Icc 1 n).powersetCard k) :
    L16fam s F i ⊆ (Finset.Icc 1 (n - s - 1)).powersetCard (k - 1) := by
  intro B hB
  unfold L16fam at hB
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hB
  rw [Finset.mem_filter] at hA
  have hAp := Finset.mem_powersetCard.1 (hF hA.1)
  have hbig := L16_big n s i A hAp.1 hA.2
  rw [Finset.mem_powersetCard]
  constructor
  · intro y hy
    unfold L16dn at hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    have h1 := hbig x hx
    have h2 := (Finset.mem_Icc.1 (hAp.1 (Finset.mem_of_mem_erase hx))).2
    rw [Finset.mem_Icc]; omega
  · rw [L16dn_card _ _ hbig, Finset.card_erase_of_mem (L16_mem_i s i A hA.2), hAp.2]

theorem L16_prec (H : Finset ℕ) (y x : ℕ) (hyx : y < x) (hy : y ∉ H) (hx : x ∉ H) :
    Precedes (insert y H) (insert x H) := by
  refine ⟨L16_sort H y x hyx hy hx, ?_⟩
  intro h
  have : y ∈ insert x H := by rw [← h]; exact Finset.mem_insert_self _ _
  rcases Finset.mem_insert.1 this with h1 | h1
  · omega
  · exact hy h1

theorem L16fam_nested (n k s : ℕ) (F : Finset (Finset ℕ))
    (hF : F ⊆ (Finset.Icc 1 n).powersetCard k) (hinit : IsInitial n k F) :
    Nested s (L16fam s F) := by
  intro i j hi hij hj B hB
  rcases eq_or_lt_of_le hij with h | h
  · rw [h]; exact hB
  unfold L16fam at hB ⊢
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hB
  rw [Finset.mem_filter] at hA
  have hAp := Finset.mem_powersetCard.1 (hF hA.1)
  have hjA := L16_mem_i s j A hA.2
  have hbig := L16_big n s j A hAp.1 hA.2
  have hiH : i ∉ A.erase j := fun hh => by have := hbig i hh; omega
  have hjH : j ∉ A.erase j := Finset.notMem_erase j A
  set A' := insert i (A.erase j) with hA'
  have hA'F : A' ∈ F := by
    apply hinit A' _ A hA.1
    · have := L16_prec (A.erase j) i j h hiH hjH
      rwa [Finset.insert_erase hjA] at this
    · rw [Finset.mem_powersetCard]
      constructor
      · intro z hz
        rcases Finset.mem_insert.1 hz with hz | hz
        · have := (Finset.mem_Icc.1 (hAp.1 hjA)).2
          rw [hz, Finset.mem_Icc]; omega
        · exact hAp.1 (Finset.mem_of_mem_erase hz)
      · rw [Finset.card_insert_of_notMem hiH, Finset.card_erase_of_mem hjA, hAp.2]
        have : 1 ≤ k := by
          have := Finset.card_pos.2 ⟨j, hjA⟩; omega
        omega
  apply Finset.mem_image.2 ⟨A', Finset.mem_filter.2 ⟨hA'F, ?_⟩, ?_⟩
  · ext z
    simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_singleton, hA', Finset.mem_insert]
    constructor
    · rintro ⟨h1 | h1, h2, h3⟩
      · exact h1
      · have := hbig z h1; omega
    · rintro rfl; exact ⟨Or.inl rfl, hi, by omega⟩
  · rw [hA', Finset.erase_insert hiH]

theorem L16fam_cross (n k s : ℕ) (F : Finset (Finset ℕ))
    (hF : F ⊆ (Finset.Icc 1 n).powersetCard k) (hν : matchingNumber F ≤ s) :
    CrossDependent s (L16fam s F) := by
  rintro ⟨f, hf, hdisj⟩
  have hpre : ∀ i ∈ Finset.Icc 1 (s + 1), ∃ A ∈ F, A ∩ Finset.Icc 1 (s + 1) = {i} ∧
      L16dn (s + 1) (A.erase i) = f i := by
    intro i hi
    have := hf i hi
    unfold L16fam at this
    obtain ⟨A, hA, he⟩ := Finset.mem_image.1 this
    rw [Finset.mem_filter] at hA
    exact ⟨A, hA.1, hA.2, he⟩
  choose! g hgF hgI hgf using hpre
  have hgbig : ∀ i ∈ Finset.Icc 1 (s + 1), ∀ x ∈ (g i).erase i, s + 1 < x := fun i hi =>
    L16_big n s i (g i) (Finset.mem_powersetCard.1 (hF (hgF i hi))).1 (hgI i hi)
  have hgdisj : ∀ i ∈ Finset.Icc 1 (s + 1), ∀ j ∈ Finset.Icc 1 (s + 1), i ≠ j →
      Disjoint (g i) (g j) := by
    intro i hi j hj hij
    have d1 := L16dn_disj (s + 1) _ _ (hgbig i hi) (hgbig j hj)
      (by rw [hgf i hi, hgf j hj]; exact hdisj i hi j hj hij)
    rw [Finset.disjoint_left] at d1 ⊢
    intro z hzi hzj
    by_cases hz : z ≤ s + 1
    · have z1 := (Finset.mem_Icc.1 ((Finset.mem_powersetCard.1 (hF (hgF i hi))).1 hzi)).1
      have e1 : z ∈ g i ∩ Finset.Icc 1 (s + 1) := Finset.mem_inter.2 ⟨hzi, Finset.mem_Icc.2 ⟨z1, hz⟩⟩
      have e2 : z ∈ g j ∩ Finset.Icc 1 (s + 1) := Finset.mem_inter.2 ⟨hzj, Finset.mem_Icc.2 ⟨z1, hz⟩⟩
      rw [hgI i hi, Finset.mem_singleton] at e1
      rw [hgI j hj, Finset.mem_singleton] at e2
      exact hij (e1.symm.trans e2)
    · have hne : z ≠ i := by
        have := (Finset.mem_Icc.1 hi).2; omega
      have hne' : z ≠ j := by
        have := (Finset.mem_Icc.1 hj).2; omega
      exact d1 (Finset.mem_erase.2 ⟨hne, hzi⟩) (Finset.mem_erase.2 ⟨hne', hzj⟩)
  have ginj : Set.InjOn g (Finset.Icc 1 (s + 1)) := by
    intro i hi j hj h
    by_contra hij
    have := hgdisj i hi j hj hij
    rw [h] at this
    have hne := L16_mem_i s j (g j) (hgI j hj)
    exact Finset.disjoint_left.1 this hne hne
  set N := (Finset.Icc 1 (s + 1)).image g
  have hN : N.card = s + 1 := by
    rw [Finset.card_image_of_injOn ginj]; simp
  have hNmem : N ∈ F.powerset.filter (fun M => ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_⟩
    · intro A hA
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hA
      exact hgF i hi
    · intro A hA B hB hAB
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hA
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hB
      exact hgdisj i hi j hj (fun h => hAB (by rw [h]))
  have := Finset.le_sup (f := Finset.card) hNmem
  unfold matchingNumber at hν
  omega

theorem L16_trace_empty (s : ℕ) (F : Finset (Finset ℕ)) :
    trace s F ∅ = F.filter (fun A => A ∩ Finset.Icc 1 (s + 1) = ∅) := by
  simp [trace]

theorem L16_shadow_le (n k s : ℕ) (hk : 1 ≤ k) (F : Finset (Finset ℕ))
    (hF : F ⊆ (Finset.Icc 1 n).powersetCard k) (hinit : IsInitial n k F) :
    (∂ (trace s F ∅)).card ≤ (L16fam s F (s + 1)).card := by
  rw [L16_trace_empty]
  have hbig : ∀ H ∈ ∂ (F.filter (fun A => A ∩ Finset.Icc 1 (s + 1) = ∅)), ∀ x ∈ H, s + 1 < x := by
    intro H hH x hx
    rw [Finset.mem_shadow_iff] at hH
    obtain ⟨A, hA, y, hy, rfl⟩ := hH
    rw [Finset.mem_filter] at hA
    have hxA := Finset.mem_of_mem_erase hx
    have h1 := (Finset.mem_Icc.1 ((Finset.mem_powersetCard.1 (hF hA.1)).1 hxA)).1
    by_contra hc
    have : x ∈ A ∩ Finset.Icc 1 (s + 1) := Finset.mem_inter.2 ⟨hxA, Finset.mem_Icc.2 ⟨h1, by omega⟩⟩
    rw [hA.2] at this; simp at this
  apply Finset.card_le_card_of_injOn (L16dn (s + 1))
  · intro H hH
    have hH' := hH
    rw [Finset.mem_coe, Finset.mem_shadow_iff] at hH'
    obtain ⟨A, hA, y, hy, hHe⟩ := hH'
    rw [Finset.mem_filter] at hA
    have hAp := Finset.mem_powersetCard.1 (hF hA.1)
    have hyb : s + 1 < y := by
      have h1 := (Finset.mem_Icc.1 (hAp.1 hy)).1
      by_contra hc
      have : y ∈ A ∩ Finset.Icc 1 (s + 1) := Finset.mem_inter.2 ⟨hy, Finset.mem_Icc.2 ⟨h1, by omega⟩⟩
      rw [hA.2] at this; simp at this
    have hHb := hbig H hH
    have hsH : s + 1 ∉ H := fun h => by have := hHb _ h; omega
    have hyH : y ∉ H := by rw [← hHe]; exact Finset.notMem_erase y A
    have hA'F : insert (s + 1) H ∈ F := by
      apply hinit _ _ A hA.1
      · have := L16_prec H (s + 1) y hyb hsH hyH
        have e : insert y H = A := by rw [← hHe, Finset.insert_erase hy]
        rwa [e] at this
      · rw [Finset.mem_powersetCard]
        constructor
        · intro z hz
          rcases Finset.mem_insert.1 hz with hz | hz
          · rw [hz, Finset.mem_Icc]
            have := (Finset.mem_Icc.1 (hAp.1 hy)).2; omega
          · rw [← hHe] at hz; exact hAp.1 (Finset.mem_of_mem_erase hz)
        · rw [Finset.card_insert_of_notMem hsH, ← hHe, Finset.card_erase_of_mem hy, hAp.2]; omega
    rw [Finset.mem_coe]
    unfold L16fam
    refine Finset.mem_image.2 ⟨insert (s + 1) H, Finset.mem_filter.2 ⟨hA'F, ?_⟩, ?_⟩
    · ext z
      simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro ⟨h1 | h1, h2, h3⟩
        · exact h1
        · have := hHb z h1; omega
      · rintro rfl; exact ⟨Or.inl rfl, by omega, le_rfl⟩
    · rw [Finset.erase_insert hsH]
  · intro H hH H' hH' h
    exact L16dn_inj _ _ _ (hbig H hH) (hbig H' hH') h

theorem L16_split (n k s : ℕ) (F : Finset (Finset ℕ))
    (hF : F ⊆ (Finset.Icc 1 n).powersetCard k) :
    F.card ≤ (((Finset.Icc 1 n).powersetCard k).filter
        (fun A => 2 ≤ (A ∩ Finset.Icc 1 (s + 1)).card)).card +
      (F.filter (fun A => A ∩ Finset.Icc 1 (s + 1) = ∅)).card +
      ∑ i ∈ Finset.Icc 1 (s + 1), (F.filter (fun A => A ∩ Finset.Icc 1 (s + 1) = {i})).card := by
  set I := Finset.Icc 1 (s + 1)
  have h1 : F ⊆ F.filter (fun A => 2 ≤ (A ∩ I).card) ∪
      (F.filter (fun A => A ∩ I = ∅) ∪ I.biUnion (fun i => F.filter (fun A => A ∩ I = {i}))) := by
    intro A hA
    by_cases h2 : 2 ≤ (A ∩ I).card
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hA, h2⟩)
    · apply Finset.mem_union_right
      rcases Nat.lt_or_ge (A ∩ I).card 1 with h0 | h0
      · apply Finset.mem_union_left
        exact Finset.mem_filter.2 ⟨hA, Finset.card_eq_zero.1 (by omega)⟩
      · apply Finset.mem_union_right
        obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (show (A ∩ I).card = 1 by omega)
        have haI : a ∈ I := by
          have : a ∈ A ∩ I := by rw [ha]; simp
          exact (Finset.mem_inter.1 this).2
        exact Finset.mem_biUnion.2 ⟨a, haI, Finset.mem_filter.2 ⟨hA, ha⟩⟩
  calc F.card ≤ _ := Finset.card_le_card h1
    _ ≤ (F.filter (fun A => 2 ≤ (A ∩ I).card)).card +
        ((F.filter (fun A => A ∩ I = ∅)).card + ∑ i ∈ I, (F.filter (fun A => A ∩ I = {i})).card) := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
    _ ≤ _ := by
      have : (F.filter (fun A => 2 ≤ (A ∩ I).card)).card ≤
          (((Finset.Icc 1 n).powersetCard k).filter (fun A => 2 ≤ (A ∩ I).card)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ hF)
      omega

theorem L16_extremal (n k s : ℕ) (hk : 1 ≤ k) (hn : s + 1 ≤ n) :
    (((Finset.Icc 1 n).powersetCard k).filter
        (fun A => 2 ≤ (A ∩ Finset.Icc 1 (s + 1)).card)).card +
      s * (n - s - 1).choose (k - 1) ≤ n.choose k - (n - s).choose k := by
  set U := (Finset.Icc 1 n).powersetCard k
  set I := Finset.Icc 1 (s + 1)
  set J := Finset.Icc 1 s
  set Aset := U.filter (fun A => (A ∩ J).Nonempty)
  have hcomp : U.filter (fun A => ¬ (A ∩ J).Nonempty) = (Finset.Icc (s + 1) n).powersetCard k := by
    ext A
    simp only [U, J, Finset.mem_filter, Finset.mem_powersetCard, Finset.not_nonempty_iff_eq_empty]
    constructor
    · rintro ⟨⟨hA, hc⟩, he⟩
      refine ⟨fun x hx => ?_, hc⟩
      have := Finset.mem_Icc.1 (hA hx)
      rw [Finset.mem_Icc]
      refine ⟨?_, this.2⟩
      by_contra h
      have : x ∈ A ∩ Finset.Icc 1 s := Finset.mem_inter.2 ⟨hx, Finset.mem_Icc.2 ⟨this.1, by omega⟩⟩
      rw [he] at this; simp at this
    · rintro ⟨hA, hc⟩
      refine ⟨⟨fun x hx => ?_, hc⟩, ?_⟩
      · have := Finset.mem_Icc.1 (hA hx); rw [Finset.mem_Icc]; omega
      · ext x
        simp only [Finset.mem_inter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
        intro hx h1 h2
        have := Finset.mem_Icc.1 (hA hx); omega
  have hAcard : Aset.card = n.choose k - (n - s).choose k := by
    have h := Finset.card_filter_add_card_filter_not (s := U) (p := fun A => (A ∩ J).Nonempty)
    rw [hcomp, Finset.card_powersetCard, Finset.card_powersetCard, Nat.card_Icc, Nat.card_Icc] at h
    have e1 : n + 1 - (s + 1) = n - s := by omega
    have e2 : n + 1 - 1 = n := by omega
    rw [e1, e2] at h
    show (U.filter _).card = _
    omega

  set P2 := U.filter (fun A => 2 ≤ (A ∩ I).card)
  set Ai : ℕ → Finset (Finset ℕ) := fun i => U.filter (fun A => A ∩ I = {i})
  have hAi : ∀ i ∈ J, (n - s - 1).choose (k - 1) ≤ (Ai i).card := by
    intro i hi
    have hi' := Finset.mem_Icc.1 hi
    have hc : ((Finset.Icc (s + 2) n).powersetCard (k - 1)).card = (n - s - 1).choose (k - 1) := by
      rw [Finset.card_powersetCard, Nat.card_Icc]; congr 1; omega
    rw [← hc]
    apply Finset.card_le_card_of_injOn (insert i)
    · intro B hB
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hB
      have hiB : i ∉ B := fun h => by have := Finset.mem_Icc.1 (hB.1 h); omega
      rw [Finset.mem_coe]
      simp only [Ai, U, I, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.1 hx with hx | hx
        · rw [hx, Finset.mem_Icc]; omega
        · have := Finset.mem_Icc.1 (hB.1 hx); rw [Finset.mem_Icc]; omega
      · rw [Finset.card_insert_of_notMem hiB, hB.2]; omega
      · ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_Icc, Finset.mem_singleton]
        constructor
        · rintro ⟨hx | hx, h1, h2⟩
          · exact hx
          · have := Finset.mem_Icc.1 (hB.1 hx); omega
        · rintro rfl; exact ⟨Or.inl rfl, hi'.1, by omega⟩
    · intro B hB B' hB' h
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hB hB'
      have hiB : i ∉ B := fun h => by have := Finset.mem_Icc.1 (hB.1 h); omega
      have hiB' : i ∉ B' := fun h => by have := Finset.mem_Icc.1 (hB'.1 h); omega
      rw [← Finset.erase_insert hiB, ← Finset.erase_insert hiB', h]
  have hsub : P2 ∪ J.biUnion Ai ⊆ Aset := by
    intro A hA
    rcases Finset.mem_union.1 hA with h | h
    · simp only [P2, Aset, Finset.mem_filter] at h ⊢
      refine ⟨h.1, ?_⟩
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < (A ∩ I).card by omega)
      have ha' := Finset.mem_inter.1 ha; have hb' := Finset.mem_inter.1 hb
      have ha2 := Finset.mem_Icc.1 ha'.2; have hb2 := Finset.mem_Icc.1 hb'.2
      by_cases has : a ≤ s
      · exact ⟨a, Finset.mem_inter.2 ⟨ha'.1, Finset.mem_Icc.2 ⟨ha2.1, has⟩⟩⟩
      · exact ⟨b, Finset.mem_inter.2 ⟨hb'.1, Finset.mem_Icc.2 ⟨hb2.1, by omega⟩⟩⟩
    · obtain ⟨i, hi, hA'⟩ := Finset.mem_biUnion.1 h
      simp only [Ai, Aset, Finset.mem_filter] at hA' ⊢
      refine ⟨hA'.1, i, ?_⟩
      have : i ∈ A ∩ I := by rw [hA'.2]; simp
      have hi' := Finset.mem_Icc.1 hi
      exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 this).1, Finset.mem_Icc.2 hi'⟩
  have hdisj1 : Disjoint P2 (J.biUnion Ai) := by
    rw [Finset.disjoint_left]
    intro A hA hA'
    obtain ⟨i, _, hA'⟩ := Finset.mem_biUnion.1 hA'
    simp only [P2, Ai, Finset.mem_filter] at hA hA'
    rw [hA'.2] at hA; simp at hA
  have hdisj2 : (J : Set ℕ).PairwiseDisjoint Ai := by
    intro i _ j _ hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro A hA hA'
    simp only [Ai, Finset.mem_filter] at hA hA'
    rw [hA.2] at hA'
    exact hij (Finset.singleton_injective hA'.2)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj1, Finset.card_biUnion hdisj2, hAcard] at hcard
  have hsum : s * (n - s - 1).choose (k - 1) ≤ ∑ i ∈ J, (Ai i).card := by
    have := Finset.sum_le_sum hAi
    simpa [J] using this
  omega

end FranklKupavskii2022.EMC

namespace FranklKupavskii2022.EMC

theorem L16_real (e s t : ℝ) (he : 0 < e) (he1 : e ≤ 3 / 100) (hs : 20 / e ≤ s) (hs20 : 20 ≤ s)
    (ht1 : (1666 / 1000 + e) * s - 2 ≤ t) :
    (1 + 666 / 1666 * s + e / 10 * (s + 1)) * t ≤ s * (t - s - 1) := by
  have hes : 20 ≤ e * s := by rw [div_le_iff₀ he] at hs; linarith
  have hs0 : 0 ≤ s := by linarith
  have hD : 0 ≤ s * (1000 / 1666) - 1 - e / 10 * (s + 1) := by nlinarith
  have h1 : ((1666 / 1000 + e) * s - 2) * (s * (1000 / 1666) - 1 - e / 10 * (s + 1)) ≤
      t * (s * (1000 / 1666) - 1 - e / 10 * (s + 1)) := mul_le_mul_of_nonneg_right ht1 hD
  have f1 : 20 * s ≤ e * s * s := mul_le_mul_of_nonneg_right hes hs0
  have f2 : e * (e * s * s) ≤ 3 / 100 * (e * s * s) :=
    mul_le_mul_of_nonneg_right he1 (by positivity)
  have f3 : e * s ≤ 3 / 100 * s := mul_le_mul_of_nonneg_right he1 hs0
  have f4 : e * (e * s) ≤ 3 / 100 * (e * s) := mul_le_mul_of_nonneg_right he1 (by positivity)
  have key : s * (s + 1) ≤ ((1666 / 1000 + e) * s - 2) * (s * (1000 / 1666) - 1 - e / 10 * (s + 1)) := by
    nlinarith
  nlinarith

end FranklKupavskii2022.EMC

open FranklKupavskii2022.EMC

set_option maxHeartbeats 2000000 in
theorem solution (ε : ℝ) (hε : 0 < ε) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ k : ℕ, 2 ≤ k → ∀ n : ℕ,
      n = ⌈(s : ℝ) + (1666 / 1000 + ε) * s * ((k : ℝ) - 1)⌉₊ →
      ∀ F : Finset (Finset ℕ), F ⊆ (Finset.Icc 1 n).powersetCard k → IsInitial n k F →
      matchingNumber F ≤ s →
      ((trace s F ∅).card : ℝ) ≤ s * (666 / 1666) * ((n - s - 1).choose (k - 1) : ℝ) →
      F.card ≤ n.choose k - (n - s).choose k := by
  set e : ℝ := min ε (3 / 100) with he_def
  have he0 : 0 < e := lt_min hε (by norm_num)
  have he1 : e ≤ 3 / 100 := min_le_right _ _
  have heε : e ≤ ε := min_le_left _ _
  clear_value e
  obtain ⟨s₁, hT⟩ := cross_dependent_weighted_bound_large_x (e / 10) (by positivity)
  refine ⟨max s₁ (max 20 ⌈20 / e⌉₊), ?_⟩
  intro s hs k hk n hn F hF hinit hν hF0
  have hs1 : s₁ ≤ s := le_trans (le_max_left _ _) hs
  have hs20 : 20 ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hs
  have hsc : ⌈20 / e⌉₊ ≤ s := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hs
  have hse : 20 / e ≤ (s : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hsc)
  have hs20r : (20 : ℝ) ≤ s := by exact_mod_cast hs20
  set K := k - 1 with hK
  set m := n - s - 1 with hm
  have hkK : k = K + 1 := by omega
  have hK1 : 1 ≤ K := by omega
  have hK1r : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hKr : (k : ℝ) - 1 = K := by rw [hkK]; push_cast; ring
  have hnr : (s : ℝ) + (1666 / 1000 + ε) * s * ((k : ℝ) - 1) ≤ n := by rw [hn]; exact Nat.le_ceil _
  rw [hKr] at hnr
  have hcs : (1666 / 1000 + e) * s * K ≤ (1666 / 1000 + ε) * s * K :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      (by positivity)
  have hsK : (s : ℝ) ≤ s * K := le_mul_of_one_le_right (by positivity) hK1r
  have hnK : (s : ℝ) + (1666 / 1000 + e) * s * K ≤ n := by linarith
  have hsn : s + 1 ≤ n := by
    have : (s : ℝ) + 1 ≤ n := by nlinarith
    exact_mod_cast this
  have hmn : m + s + 1 = n := by omega
  have hmr : (m : ℝ) = n - s - 1 := by
    have : ((m + s + 1 : ℕ) : ℝ) = n := by rw [hmn]
    push_cast at this; linarith
  have hmlow : (1666 / 1000 + e) * s * K - 1 ≤ (m : ℝ) := by linarith
  have hkn : k * (s + 1) ≤ n := by
    have : ((k * (s + 1) : ℕ) : ℝ) ≤ n := by
      rw [hkK]; push_cast
      have : (20 : ℝ) * K ≤ s * K := mul_le_mul_of_nonneg_right hs20r (by positivity)
      nlinarith
    exact_mod_cast this
  have hKpos : 0 < K := by omega
  have hKm : K ≤ m := by
    have : (K : ℝ) ≤ m := by
      have : (20 : ℝ) * K ≤ s * K := mul_le_mul_of_nonneg_right hs20r (by positivity)
      nlinarith
    exact_mod_cast this

  set t := min (m / K) ⌊(1666 / 1000 + e) * s⌋₊ with ht
  have htK : t * K ≤ m := (Nat.mul_le_mul_right K (min_le_left _ _)).trans (Nat.div_mul_le_self m K)
  have ht_hi : (t : ℝ) ≤ (1666 / 1000 + e) * s :=
    (Nat.cast_le.2 (min_le_right _ _)).trans (Nat.floor_le (by positivity))
  have ht_lo : (1666 / 1000 + e) * s - 2 ≤ t := by
    rcases le_total (m / K) ⌊(1666 / 1000 + e) * s⌋₊ with h | h
    · rw [ht, min_eq_left h]
      have h2 : m + 1 ≤ K * (m / K + 1) := Nat.lt_mul_div_succ m hKpos
      have h3 : (m : ℝ) + 1 ≤ K * (((m / K : ℕ) : ℝ) + 1) := by exact_mod_cast h2
      by_contra hc
      push_neg at hc
      have : (K : ℝ) * (((m / K : ℕ) : ℝ) + 1) < K * ((1666 / 1000 + e) * s - 1) :=
        mul_lt_mul_of_pos_left (by linarith) (by positivity)
      nlinarith
    · rw [ht, min_eq_right h]
      have := Nat.lt_floor_add_one ((1666 / 1000 + e) * s)
      linarith
  clear_value t
  have hes0 : 0 ≤ e * s := by positivity
  have hes1 : e * s ≤ 3 / 100 * s := mul_le_mul_of_nonneg_right he1 (by positivity)

  set Fam := L16fam s F with hFam
  set C := m.choose K with hC
  have hFam_sub : ∀ i ∈ Finset.Icc 1 (s + 1), Fam i ⊆ (Finset.Icc 1 m).powersetCard K :=
    fun i _ => L16fam_sub n k s i (by omega) F hF
  have hcross := L16fam_cross n k s F hF hν
  have hnest := L16fam_nested n k s F hF hinit
  have hCpos : 0 < C := Nat.choose_pos hKm
  have hCr : (0 : ℝ) < C := by exact_mod_cast hCpos
  set a := (Fam (s + 1)).card with ha
  set b := (trace s F ∅).card with hb
  have hb_le : b ≤ s * a :=
    (trace_empty_shadow_bound n k s (by omega) (by omega) hkn F hF hinit hν).trans
      (Nat.mul_le_mul_left s (L16_shadow_le n k s (by omega) F hF hinit))
  have haC : a ≤ C := by
    have := Finset.card_le_card (hFam_sub (s + 1) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩))
    rwa [Finset.card_powersetCard, Nat.card_Icc, Nat.add_sub_cancel] at this
  rw [← hFam] at hcross hnest
  clear_value a b C Fam K m
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 1 + (b : ℝ) / a := ⟨_, rfl⟩
  have hqa : q * a = a + b := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · have : b = 0 := by rw [h0] at hb_le; omega
      rw [hq, h0, this]; simp
    · have : (a : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
      rw [hq]; field_simp
  have hq0 : 0 < q := by
    have : (0 : ℝ) ≤ (b : ℝ) / a := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [hq]; linarith
  have hqs : q ≤ s + 1 := by
    rw [hq]
    have : (b : ℝ) / a ≤ s := by
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · rw [h0]; simp
      · rw [div_le_iff₀ (by exact_mod_cast h0)]; exact_mod_cast hb_le
    linarith
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (a : ℝ) / C := ⟨_, rfl⟩
  have hαC : (a : ℝ) = α * C := by rw [hα]; field_simp
  have hα0 : 0 ≤ α := by rw [hα]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hα1 : α ≤ 1 := by rw [hα, div_le_one hCr]; exact_mod_cast haC
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (t : ℝ) - s - 1 := ⟨_, rfl⟩
  have hx1 : (s : ℝ) / 2 ≤ x := by rw [hx]; linarith only [ht_lo, hes0, hs20r]
  have hx2 : x ≤ s + 1 := by rw [hx]; linarith only [ht_hi, hes1, hs20r]
  have hx3 : (s : ℝ) + x + 1 ≤ t := by rw [hx]; linarith only
  have hcond : (α + e / 10) * t ≤ s * x / q := by
    rw [le_div_iff₀ hq0]
    have hαq : α * q ≤ 1 + 666 / 1666 * s := by
      have e1 : α * q = ((a : ℝ) + b) / C := by
        rw [← hqa, hα]; field_simp
      rw [e1, div_le_iff₀ hCr]
      have : (a : ℝ) ≤ C := by exact_mod_cast haC
      nlinarith
    have hq' : e / 10 * q ≤ e / 10 * (s + 1) := mul_le_mul_of_nonneg_left hqs (by positivity)
    have hfin := L16_real e s t he0 he1 hse hs20r ht_lo
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    have : (α + e / 10) * t * q = (α * q + e / 10 * q) * t := by ring
    rw [this, hx]
    calc (α * q + e / 10 * q) * t ≤ (1 + 666 / 1666 * s + e / 10 * (s + 1)) * t :=
          mul_le_mul_of_nonneg_right (by linarith) ht0
      _ ≤ _ := hfin
  have hFamC : ((Fam (s + 1)).card : ℝ) = α * (m.choose K : ℝ) := by rw [← hC, ← ha]; exact hαC
  have hTres := hT s hs1 m K t Fam x q α hFam_sub hcross hnest htK hx1 hx2 hq0 hqs hα0 hα1 hFamC
    hcond hx3
  rw [← ha, hqa, ← hC] at hTres
  have hTn : (∑ i ∈ Finset.Icc 1 s, (Fam i).card) + (a + b) ≤ s * C := by exact_mod_cast hTres
  have hsplit := L16_split n k s F hF
  have hext := L16_extremal n k s (by omega) (by omega)
  rw [← hm, ← hK, ← hC] at hext
  rw [Finset.sum_Icc_succ_top (by omega)] at hsplit
  have hcard : ∀ i, (F.filter (fun A => A ∩ Finset.Icc 1 (s + 1) = {i})).card = (Fam i).card :=
    fun i => by rw [hFam]; exact (L16fam_card n k s i F hF).symm
  simp only [hcard] at hsplit
  rw [← L16_trace_empty, ← hb, ← ha] at hsplit
  omega
