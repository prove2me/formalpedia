-- Prove2me | solution 1 for LefebvreVariations.zero_set_crossing_continuum
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-01T09:01:36.231214+00:00
-- url     : https://prove2.me/submissions/e1f6a3ef-ff84-41e9-b004-29a4d1b3bb15

import Mathlib

set_option autoImplicit false

open Finset
open scoped Classical

private def kuhnVert (n N : ℕ) (v : Fin n → Fin N) (π : Equiv.Perm (Fin n))
    (k : Fin (n + 1)) (i : Fin n) : Fin (N + 1) :=
  ⟨(v i).1 + if (π.symm i).1 < k.1 then 1 else 0, by
    have := (v i).2
    split_ifs <;> omega⟩

private def pmAdmissible (n N : ℕ) (c : (Fin n → Fin (N + 1)) → Fin (n + 1)) : Prop :=
  (∀ u (i : Fin n), (u i).1 = 0 → (c u).1 ≤ i.1) ∧
  (∀ u (i : Fin n), (u i).1 = N → c u ≠ Fin.castSucc i)

private def isRainbow (n N : ℕ) (c : (Fin n → Fin (N + 1)) → Fin (n + 1))
    (σ : (Fin n → Fin N) × Equiv.Perm (Fin n)) : Prop :=
  univ.image (fun k => c (kuhnVert n N σ.1 σ.2 k)) = univ

private def isDoor (n N : ℕ) (c : (Fin n → Fin (N + 1)) → Fin (n + 1))
    (d : ((Fin n → Fin N) × Equiv.Perm (Fin n)) × Fin (n + 1)) : Prop :=
  (univ.erase d.2).image (fun k => c (kuhnVert n N d.1.1 d.1.2 k)) = univ.erase (Fin.last n)

private lemma even_card_of_involution {α : Type*} (s : Finset α) (f : α → α)
    (hf_mem : ∀ x ∈ s, f x ∈ s) (hf_ne : ∀ x ∈ s, f x ≠ x) (hf_invol : ∀ x ∈ s, f (f x) = x) :
    Even #s := by
  classical
  have hmain : ∀ m : ℕ, ∀ t : Finset α, #t = m →
      (∀ x ∈ t, f x ∈ t) → (∀ x ∈ t, f x ≠ x) → (∀ x ∈ t, f (f x) = x) → Even #t := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro t hm ht_mem ht_ne ht_invol
      by_cases hne : t.Nonempty
      · obtain ⟨x, hx⟩ := hne
        let y := f x
        have hy : y ∈ t := ht_mem x hx
        have hxy : y ≠ x := ht_ne x hx
        let t' := (t.erase y).erase x
        have hx_ty : x ∈ t.erase y := mem_erase.mpr ⟨hxy.symm, hx⟩
        have hcard : #t = #t' + 2 := by
          rw [card_erase_of_mem hx_ty, card_erase_of_mem hy]
          have ht2 : 2 ≤ #t := by
            have : #{x, y} ≤ #t := card_le_card (by
              intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
            rwa [card_pair hxy.symm] at this
          omega
        have ht'_mem : ∀ z ∈ t', f z ∈ t' := fun z hz => by
          rw [mem_erase, mem_erase] at hz
          rcases hz with ⟨hzx, hzy, hzt⟩
          rw [mem_erase, mem_erase]
          refine ⟨?_, ?_, ht_mem z hzt⟩
          · intro hfz; apply hzy; rw [← ht_invol z hzt, hfz]
          · intro hfz; apply hzx; dsimp [y] at hfz; rw [← ht_invol z hzt, hfz, ht_invol x hx]
        have hev := ih #t' (by omega) t' rfl ht'_mem
          (fun z hz => ht_ne z (mem_of_mem_erase (mem_of_mem_erase hz)))
          (fun z hz => ht_invol z (mem_of_mem_erase (mem_of_mem_erase hz)))
        rw [hcard]
        exact hev.add (by decide)
      · rw [not_nonempty_iff_eq_empty] at hne
        subst hne
        simp
  exact hmain #s s rfl hf_mem hf_ne hf_invol

private lemma doors_equiv_rainbows_mod_two (n N : ℕ)
    (c : (Fin n → Fin (N + 1)) → Fin (n + 1)) :
    let simplices := (univ : Finset ((Fin n → Fin N) × Equiv.Perm (Fin n)));
    #(simplices.filter (isRainbow n N c)) % 2 =
      #((univ : Finset (((Fin n → Fin N) × Equiv.Perm (Fin n)) × Fin (n + 1))).filter
        (isDoor n N c)) % 2 := by
  classical
  let doorPairs := (univ : Finset (((Fin n → Fin N) × Equiv.Perm (Fin n)) × Fin (n + 1))).filter
    (isDoor n N c)
  have hsplit : #doorPairs = ∑ σ : (Fin n → Fin N) × Equiv.Perm (Fin n),
      #(univ.filter (fun r : Fin (n + 1) => isDoor n N c (σ, r))) := by
    have hbi : doorPairs =
        (univ : Finset ((Fin n → Fin N) × Equiv.Perm (Fin n))).biUnion
          (fun σ => (univ.filter (fun r => isDoor n N c (σ, r))).map
            ⟨fun r => (σ, r), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨σ, r⟩
      simp only [doorPairs, mem_filter, mem_univ, true_and, mem_biUnion, mem_map]
      constructor
      · intro h; exact ⟨σ, r, h, rfl⟩
      · rintro ⟨σ', r', h, heq⟩
        have h1 : (⟨fun r => (σ', r), fun _ _ h => (Prod.mk.inj h).2⟩ : Fin (n + 1) ↪ _) r' = (σ', r') := rfl
        rw [h1] at heq
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact h
    rw [hbi, card_biUnion]
    · refine Finset.sum_congr rfl fun σ _ => by simp
    · intro σ₁ _ σ₂ _ hne
      dsimp only [Function.onFun]
      rw [disjoint_left]
      intro d hd₁ hd₂
      simp only [mem_map, mem_filter, mem_univ, true_and] at hd₁ hd₂
      obtain ⟨r₁, _, rfl⟩ := hd₁
      obtain ⟨r₂, _, h2⟩ := hd₂
      exact hne (Prod.mk.inj h2).1.symm
  have hfiber : ∀ σ : (Fin n → Fin N) × Equiv.Perm (Fin n),
      #(univ.filter (fun r : Fin (n + 1) => isDoor n N c (σ, r))) % 2 =
        if isRainbow n N c σ then 1 else 0 := by
    intro σ
    let g : Fin (n + 1) → Fin (n + 1) := fun r => c (kuhnVert n N σ.1 σ.2 r)
    by_cases hrb : isRainbow n N c σ
    · rw [if_pos hrb]
      have hg_bij : Function.Bijective g :=
        (Fintype.bijective_iff_surjective_and_card g).mpr
          ⟨fun y => by
            have hy : y ∈ univ.image g := by rw [hrb]; exact mem_univ y
            exact (mem_image.mp hy).elim fun r hr => ⟨r, hr.2⟩, rfl⟩
      obtain ⟨r₀, hr₀⟩ := hg_bij.2 (Fin.last n)
      have heq : univ.filter (fun r => isDoor n N c (σ, r)) = {r₀} := by
        rw [Finset.ext_iff]
        intro r
        rw [Finset.mem_filter, Finset.mem_singleton, and_iff_right (mem_univ r)]
        dsimp [isDoor]
        change (univ.erase r).image g = univ.erase (Fin.last n) ↔ r = r₀
        constructor
        · intro hdoor
          by_contra hne
          have hr₀_in : Fin.last n ∈ (univ.erase r).image g :=
            mem_image.mpr ⟨r₀, mem_erase.mpr ⟨Ne.symm hne, mem_univ _⟩, hr₀⟩
          rw [hdoor] at hr₀_in
          exact (mem_erase.mp hr₀_in).1 rfl
        · rintro rfl
          ext y
          simp only [mem_image, mem_erase, mem_univ, and_true]
          constructor
          · rintro ⟨r, hr, rfl⟩
            exact fun heq => hr (hg_bij.1 (heq.trans hr₀.symm))
          · intro hy
            obtain ⟨r, rfl⟩ := hg_bij.2 y
            exact ⟨r, fun heq => hy (heq ▸ hr₀), rfl⟩
      rw [heq, card_singleton]
    · rw [if_neg hrb]
      by_cases hsub : univ.erase (Fin.last n) ⊆ univ.image g
      · have hnot_mem : Fin.last n ∉ univ.image g := by
          intro hm
          apply hrb
          apply eq_univ_iff_forall.mpr
          intro y
          by_cases hy : y = Fin.last n
          · subst hy; exact hm
          · exact hsub (mem_erase.mpr ⟨hy, mem_univ y⟩)
        have himg : univ.image g = univ.erase (Fin.last n) :=
          Subset.antisymm (fun y hy => mem_erase.mpr ⟨fun heq => hnot_mem (heq ▸ hy), mem_univ _⟩) hsub
        have hnot_inj : ¬ Function.Injective g := by
          intro hinj
          have hcard : #(univ.image g) = n + 1 := by rw [card_image_of_injective univ hinj]; simp
          have hcard2 : #(univ.erase (Fin.last n)) = n := by simp
          rw [himg, hcard2] at hcard
          omega
        have hpig : ∃ r₁ r₂, g r₁ = g r₂ ∧ r₁ ≠ r₂ := by
          simpa [Function.Injective, not_forall, Classical.not_imp] using hnot_inj
        obtain ⟨r₁, r₂, hgr, hr12⟩ := hpig
        have hother : ∀ r, r ≠ r₁ → r ≠ r₂ → ∀ s, s ≠ r → g s ≠ g r := by
          intro r hr1 hr2 s hsr hgsr
          have himg_eq : univ.image g = ((univ.erase r).erase r₁).image g := by
            refine Subset.antisymm ?_ (image_subset_image (fun _ _ => mem_univ _))
            intro y hy
            obtain ⟨t, _, rfl⟩ := mem_image.mp hy
            by_cases htr : t = r
            · subst htr
              by_cases hsr1 : s = r₁
              · exact mem_image.mpr ⟨r₂, mem_erase.mpr ⟨hr12.symm, mem_erase.mpr ⟨hr2.symm, mem_univ _⟩⟩,
                  by rw [← hgr, ← hsr1, hgsr]⟩
              · exact mem_image.mpr ⟨s, mem_erase.mpr ⟨hsr1, mem_erase.mpr ⟨hsr, mem_univ _⟩⟩, hgsr⟩
            · by_cases htr1 : t = r₁
              · subst htr1
                exact mem_image.mpr ⟨r₂, mem_erase.mpr ⟨hr12.symm, mem_erase.mpr ⟨hr2.symm, mem_univ _⟩⟩,
                  hgr.symm⟩
              · exact mem_image.mpr ⟨t, mem_erase.mpr ⟨htr1, mem_erase.mpr ⟨htr, mem_univ _⟩⟩, rfl⟩
          have hle1 : #(((univ.erase r).erase r₁).image g) ≤ #((univ.erase r).erase r₁) := card_image_le
          have hcard_er : #((univ.erase r).erase r₁) = n - 1 := by
            rw [card_erase_of_mem (mem_erase.mpr ⟨hr1.symm, mem_univ _⟩), card_erase_of_mem (mem_univ _)]
            simp
          have hcard_im : #(univ.erase (Fin.last n)) = n := by simp
          rw [← himg_eq, himg, hcard_im] at hle1
          omega
        have heq : univ.filter (fun r => isDoor n N c (σ, r)) = {r₁, r₂} := by
          rw [Finset.ext_iff]
          intro r
          rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, and_iff_right (mem_univ r)]
          dsimp [isDoor]
          change (univ.erase r).image g = univ.erase (Fin.last n) ↔ r = r₁ ∨ r = r₂
          constructor
          · intro hdoor
            by_contra hneither
            push Not at hneither
            have hgr_not : g r ∉ (univ.erase r).image g := by
              intro hm
              obtain ⟨s, hs, hgs⟩ := mem_image.mp hm
              exact hother r hneither.1 hneither.2 s (mem_erase.mp hs).1 hgs
            have hgr_in : g r ∈ univ.erase (Fin.last n) := himg ▸ mem_image.mpr ⟨r, mem_univ _, rfl⟩
            rw [← hdoor] at hgr_in
            exact hgr_not hgr_in
          · rintro (hr | hr)
            · rw [hr, ← himg]
              refine Subset.antisymm (image_subset_image (erase_subset _ _)) ?_
              intro y hy
              obtain ⟨s, _, rfl⟩ := mem_image.mp hy
              by_cases hs : s = r₁
              · exact mem_image.mpr ⟨r₂, mem_erase.mpr ⟨hr12.symm, mem_univ _⟩, by rw [hs, hgr]⟩
              · exact mem_image.mpr ⟨s, mem_erase.mpr ⟨hs, mem_univ _⟩, rfl⟩
            · rw [hr, ← himg]
              refine Subset.antisymm (image_subset_image (erase_subset _ _)) ?_
              intro y hy
              obtain ⟨s, _, rfl⟩ := mem_image.mp hy
              by_cases hs : s = r₂
              · exact mem_image.mpr ⟨r₁, mem_erase.mpr ⟨hr12, mem_univ _⟩, by rw [hs, hgr]⟩
              · exact mem_image.mpr ⟨s, mem_erase.mpr ⟨hs, mem_univ _⟩, rfl⟩
        rw [heq, card_pair hr12]
      · have heq : univ.filter (fun r => isDoor n N c (σ, r)) = ∅ := by
          rw [Finset.ext_iff]
          intro r
          rw [Finset.mem_filter, iff_false_intro (notMem_empty r), iff_false, and_iff_right (mem_univ r)]
          dsimp [isDoor]
          change (univ.erase r).image g ≠ univ.erase (Fin.last n)
          intro hdoor
          exact hsub (hdoor ▸ image_subset_image (erase_subset _ _))
        rw [heq, card_empty]
  rw [hsplit]
  have hmod1 : (∑ σ : (Fin n → Fin N) × Equiv.Perm (Fin n),
        #(univ.filter (fun r : Fin (n + 1) => isDoor n N c (σ, r)))) % 2 =
      (∑ σ : (Fin n → Fin N) × Equiv.Perm (Fin n),
        if isRainbow n N c σ then 1 else 0) % 2 := by
    rw [Finset.sum_nat_mod, Finset.sum_nat_mod (f := fun σ => if isRainbow n N c σ then 1 else 0)]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hf := hfiber σ
    by_cases hrb : isRainbow n N c σ
    · rw [if_pos hrb] at hf ⊢; exact hf
    · rw [if_neg hrb] at hf ⊢; exact hf
  have hsum_rb : ∑ σ : (Fin n → Fin N) × Equiv.Perm (Fin n),
        (if isRainbow n N c σ then 1 else 0) =
      #((univ : Finset ((Fin n → Fin N) × Equiv.Perm (Fin n))).filter (isRainbow n N c)) := by
    rw [Finset.card_filter]
  rw [hsum_rb] at hmod1
  exact hmod1.symm

private lemma kuhn_sperner_odd (n N : ℕ) (hN : 1 ≤ N) :
    ∀ c : (Fin n → Fin (N + 1)) → Fin (n + 1), pmAdmissible n N c →
      Odd #((univ : Finset ((Fin n → Fin N) × Equiv.Perm (Fin n))).filter (isRainbow n N c)) := by
  induction n with
  | zero =>
    intro c _
    have hfilt : (univ : Finset ((Fin 0 → Fin N) × Equiv.Perm (Fin 0))).filter (isRainbow 0 N c) = univ := by
      ext σ
      simp only [mem_filter, mem_univ, true_and]
      rw [iff_true]
      dsimp [isRainbow]
      ext y
      have hy : y = 0 := Subsingleton.elim y 0
      subst hy
      simp only [mem_image, mem_univ, true_and, iff_true]
      exact ⟨0, Subsingleton.elim _ _⟩
    rw [hfilt, card_univ]
    have hcard : Fintype.card ((Fin 0 → Fin N) × Equiv.Perm (Fin 0)) = 1 := by simp
    rw [hcard]
    exact odd_one
  | succ m ih =>
    intro c hc
    classical
    let doorPairs := (univ : Finset (((Fin (m + 1) → Fin N) × Equiv.Perm (Fin (m + 1))) × Fin (m + 2))).filter
      (isDoor (m + 1) N c)
    let isBdry : (((Fin (m + 1) → Fin N) × Equiv.Perm (Fin (m + 1))) × Fin (m + 2)) → Prop :=
      fun d => d.2 = Fin.last (m + 1) ∧ d.1.2 (Fin.last m) = Fin.last m ∧ (d.1.1 (Fin.last m)).1 = 0
    let bdryDoors := doorPairs.filter isBdry
    let intDoors := doorPairs.filter (fun d => ¬ isBdry d)
    have hpart : #doorPairs = #bdryDoors + #intDoors := by
      simpa [bdryDoors, intDoors] using (card_filter_add_card_filter_not (s := doorPairs) isBdry).symm
    let rotL : Equiv.Perm (Fin (m + 1)) := Equiv.addRight (1 : Fin (m + 1))
    have hrot_last : rotL (Fin.last m) = 0 := Fin.ext (by simp [rotL])
    have hrot_inv0 : rotL⁻¹ (0 : Fin (m + 1)) = Fin.last m :=
      rotL.injective (by simp [rotL])
    have hrot_symm_val : ∀ p : Fin (m + 1), p ≠ 0 → (rotL.symm p).1 = p.1 - 1 := by
      intro p hp
      let q := rotL.symm p
      have hqp : rotL q = p := rotL.apply_symm_apply p
      have hq_ne : q ≠ Fin.last m := fun h => hp (by rw [← hqp, h, hrot_last])
      have hq_lt : q.1 < m := Fin.lt_last_iff_ne_last.mpr hq_ne
      have hp_val : p.1 = (q + 1).1 := congrArg Fin.val hqp.symm
      have hadd_val : (q + 1).1 = q.1 + 1 := by
        rw [Fin.val_add]
        by_cases hm0 : m = 0
        · subst hm0; omega
        · have h1_eq : (1 : Fin (m + 1)).1 = 1 := by
            simp [Nat.mod_eq_of_lt (show 1 < m + 1 by omega)]
          rw [h1_eq, Nat.mod_eq_of_lt (by omega)]
      rw [hadd_val] at hp_val
      omega
    have hkuhn_swap : ∀ (v : Fin (m + 1) → Fin N) (π : Equiv.Perm (Fin (m + 1)))
        (r : Fin (m + 2)) (hr0 : r.1 ≠ 0) (hrl : r.1 ≠ m + 1) (k : Fin (m + 2)) (hkr : k ≠ r),
        kuhnVert (m + 1) N v (π * Equiv.swap ⟨r.1 - 1, by omega⟩ ⟨r.1, by omega⟩) k =
          kuhnVert (m + 1) N v π k := by
      intro v π r hr0 hrl k hkr
      ext i
      dsimp [kuhnVert]
      rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap]
      have hne_val : k.1 ≠ r.1 := fun h => hkr (Fin.ext h)
      set a : Fin (m + 1) := ⟨r.1 - 1, by omega⟩
      set b : Fin (m + 1) := ⟨r.1, by omega⟩
      have hiff : (Equiv.swap a b (π.symm i)).1 < k.1 ↔ (π.symm i).1 < k.1 := by
        by_cases h1 : π.symm i = a
        · rw [h1, Equiv.swap_apply_left]; dsimp [a, b]; omega
        · by_cases h2 : π.symm i = b
          · rw [h2, Equiv.swap_apply_right]; dsimp [a, b]; omega
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      simp only [hiff]
    have hkuhn_rotL : ∀ (v : Fin (m + 1) → Fin N) (π : Equiv.Perm (Fin (m + 1)))
        (hv : (v (π 0)).1 + 1 < N) (k : Fin (m + 2)) (hk0 : k ≠ 0),
        kuhnVert (m + 1) N
          (fun i => if h : i = π 0 then ⟨(v i).1 + 1, h ▸ hv⟩ else v i)
          (π * rotL) ⟨k.1 - 1, by omega⟩ =
          kuhnVert (m + 1) N v π k := by
      intro v π hv k hk0
      ext i
      dsimp [kuhnVert]
      have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero (fun h => hk0 (Fin.ext h))
      rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply]
      have hk_lt := k.2
      by_cases hi : i = π 0
      · subst hi
        rw [dif_pos rfl, Equiv.symm_apply_apply]
        have hri0 : (rotL.symm 0).1 = m := by
          change (rotL⁻¹ (0 : Fin (m + 1))).1 = m
          rw [hrot_inv0]; simp
        rw [hri0, if_neg (by omega), if_pos (by simp [hk_pos])]
      · rw [dif_neg hi]
        have hp0 : π.symm i ≠ 0 := fun h =>
          hi (by rw [← Equiv.apply_symm_apply π i, h])
        have hp0_pos : 0 < (π.symm i).1 := Nat.pos_of_ne_zero (fun h => hp0 (Fin.ext h))
        have hri : (rotL.symm (π.symm i)).1 = (π.symm i).1 - 1 := hrot_symm_val _ hp0
        by_cases hcond : (π.symm i).1 < k.1
        · rw [if_pos (by rw [hri]; omega), if_pos hcond]
        · rw [if_neg (by rw [hri]; omega), if_neg hcond]
    have hno_r0_bdry : ∀ (v : Fin (m + 1) → Fin N) (π : Equiv.Perm (Fin (m + 1))),
        isDoor (m + 1) N c ((v, π), 0) → (v (π 0)).1 + 1 < N := by
      intro v π hdoor
      by_contra hge
      have hN_eq : (v (π 0)).1 + 1 = N := by omega
      have himg_in : Fin.castSucc (π 0) ∈ (univ.erase (0 : Fin (m + 2))).image
          (fun k => c (kuhnVert (m + 1) N v π k)) := by
        rw [hdoor, mem_erase]
        exact ⟨(Fin.castSucc_lt_last (π 0)).ne, mem_univ _⟩
      obtain ⟨k, hk, hck⟩ := mem_image.mp himg_in
      have hk0 : k.1 ≠ 0 := fun h => (mem_erase.mp hk).1 (Fin.ext h)
      have hcoord : (kuhnVert (m + 1) N v π k (π 0)).1 = N := by
        dsimp [kuhnVert]
        rw [Equiv.symm_apply_apply]
        simp [Nat.pos_of_ne_zero hk0, hN_eq]
      exact hc.2 (kuhnVert (m + 1) N v π k) (π 0) hcoord hck
    have hrl_bdry : ∀ (v : Fin (m + 1) → Fin N) (π : Equiv.Perm (Fin (m + 1))),
        isDoor (m + 1) N c ((v, π), Fin.last (m + 1)) →
        (v (π (Fin.last m))).1 = 0 → π (Fin.last m) = Fin.last m := by
      intro v π hdoor hv0
      by_contra hne
      have himg_in : (Fin.last m).castSucc ∈ (univ.erase (Fin.last (m + 1))).image
          (fun k => c (kuhnVert (m + 1) N v π k)) := by
        rw [hdoor, mem_erase]
        exact ⟨(Fin.castSucc_lt_last (Fin.last m)).ne, mem_univ _⟩
      obtain ⟨k, hk, hck⟩ := mem_image.mp himg_in
      have hk_lt : k.1 < m + 1 := Fin.lt_last_iff_ne_last.mpr (mem_erase.mp hk).1
      have hcoord : (kuhnVert (m + 1) N v π k (π (Fin.last m))).1 = 0 := by
        dsimp [kuhnVert]
        rw [Equiv.symm_apply_apply]
        simp [hv0, show ¬ m < k.1 by omega]
      have hle := hc.1 (kuhnVert (m + 1) N v π k) (π (Fin.last m)) hcoord
      rw [hck] at hle
      have hlt_m : (π (Fin.last m)).1 < m :=
        lt_of_le_of_ne (Fin.is_le _) (fun h => hne (Fin.ext h))
      simp at hle
      omega
    let flipDoor : (((Fin (m + 1) → Fin N) × Equiv.Perm (Fin (m + 1))) × Fin (m + 2)) →
        (((Fin (m + 1) → Fin N) × Equiv.Perm (Fin (m + 1))) × Fin (m + 2)) :=
      fun d =>
        let v := d.1.1
        let π := d.1.2
        let r := d.2
        if hr0 : r.1 = 0 then
          let i₀ := π 0
          if hv : (v i₀).1 + 1 < N then
            ((fun i => if h : i = i₀ then ⟨(v i).1 + 1, h ▸ hv⟩ else v i, π * rotL), Fin.last (m + 1))
          else d
        else if hrl : r.1 = m + 1 then
          let i₁ := π (Fin.last m)
          if hv : 0 < (v i₁).1 then
            ((fun i => if _h : i = i₁ then ⟨(v i).1 - 1, by have := (v i).2; omega⟩ else v i, π * rotL⁻¹), 0)
          else d
        else
          ((v, π * Equiv.swap ⟨r.1 - 1, by omega⟩ ⟨r.1, by omega⟩), r)
    have hflip_step_r0 : ∀ (v : Fin (m + 1) → Fin N) (π : Equiv.Perm (Fin (m + 1)))
        (hv : (v (π 0)).1 + 1 < N),
        let v' : Fin (m + 1) → Fin N := fun i => if h : i = π 0 then ⟨(v i).1 + 1, h ▸ hv⟩ else v i
        let π' : Equiv.Perm (Fin (m + 1)) := π * rotL
        (univ.erase (Fin.last (m + 1))).image (fun k' => c (kuhnVert (m + 1) N v' π' k')) =
          (univ.erase (0 : Fin (m + 2))).image (fun k => c (kuhnVert (m + 1) N v π k)) := by
      intro v π hv v' π'
      ext y
      simp only [mem_image, mem_erase, mem_univ, and_true]
      constructor
      · rintro ⟨k', hk', rfl⟩
        have hk'_lt : k'.1 < m + 1 := Fin.lt_last_iff_ne_last.mpr hk'
        refine ⟨⟨k'.1 + 1, by omega⟩, Fin.ext_iff.ne.mpr (by dsimp; omega), ?_⟩
        have hvert := hkuhn_rotL v π hv ⟨k'.1 + 1, by omega⟩ (Fin.ext_iff.ne.mpr (by dsimp; omega))
        have heqk' : (⟨(⟨k'.1 + 1, by omega⟩ : Fin (m + 2)).1 - 1, by omega⟩ : Fin (m + 2)) = k' :=
          Fin.ext (by simp)
        rw [heqk'] at hvert
        rw [hvert]
      · rintro ⟨k, hk0, rfl⟩
        have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero (fun h => hk0 (Fin.ext h))
        refine ⟨⟨k.1 - 1, by omega⟩, Fin.ext_iff.ne.mpr (by dsimp; omega), ?_⟩
        rw [hkuhn_rotL v π hv k hk0]
    have hflip_rl_pos : ∀ (v : Fin (m + 1) → Fin N) (π : Equiv.Perm (Fin (m + 1))),
        isDoor (m + 1) N c ((v, π), Fin.last (m + 1)) →
        ¬ isBdry ((v, π), Fin.last (m + 1)) →
        0 < (v (π (Fin.last m))).1 := by
      intro v π hdoor hnb
      by_contra h0
      have hv0 : (v (π (Fin.last m))).1 = 0 := by omega
      have hlast : π (Fin.last m) = Fin.last m := hrl_bdry v π hdoor hv0
      rw [hlast] at hv0
      exact hnb ⟨rfl, hlast, hv0⟩
    have hflip_r0 : ∀ (v : Fin (m + 1) → Fin N) (π : Equiv.Perm (Fin (m + 1)))
        (hv : (v (π 0)).1 + 1 < N),
        flipDoor ((v, π), 0) =
          ((fun i => if h : i = π 0 then ⟨(v i).1 + 1, h ▸ hv⟩ else v i, π * rotL), Fin.last (m + 1)) := by
      intro v π hv
      change (if hr0 : (0 : Fin (m + 2)).1 = 0 then _ else _) = _
      rw [dif_pos (Fin.val_zero _), dif_pos hv]
    have hflip_rl : ∀ (v : Fin (m + 1) → Fin N) (π : Equiv.Perm (Fin (m + 1)))
        (hv : 0 < (v (π (Fin.last m))).1),
        flipDoor ((v, π), Fin.last (m + 1)) =
          ((fun i => if _h : i = π (Fin.last m) then ⟨(v i).1 - 1, by have := (v i).2; omega⟩ else v i,
            π * rotL⁻¹), 0) := by
      intro v π hv
      change (if hr0 : (Fin.last (m + 1)).1 = 0 then _ else _) = _
      rw [dif_neg (by simp), dif_pos (by simp), dif_pos hv]
    have hflip_mem : ∀ d ∈ intDoors, flipDoor d ∈ intDoors := by
      intro ⟨⟨v, π⟩, r⟩ hd
      simp only [intDoors, doorPairs, mem_filter, mem_univ, true_and] at hd ⊢
      rcases hd with ⟨hdoor, hnotb⟩
      by_cases hr0 : r.1 = 0
      · have hr_eq : r = 0 := Fin.ext hr0
        subst hr_eq
        have hv := hno_r0_bdry v π hdoor
        rw [hflip_r0 v π hv]
        refine ⟨?_, ?_⟩
        · dsimp [isDoor] at hdoor ⊢
          rw [hflip_step_r0 v π hv, hdoor]
        · rintro ⟨_, hperm, hv0'⟩
          have heq0 : (π * rotL) (Fin.last m) = π 0 := by
            rw [Equiv.Perm.mul_apply, hrot_last]
          rw [heq0] at hperm
          have hval : (if h : Fin.last m = π 0 then (⟨(v (Fin.last m)).1 + 1, h ▸ hv⟩ : Fin N)
              else v (Fin.last m)).1 = (v (π 0)).1 + 1 := by
            rw [dif_pos hperm.symm]
            dsimp
            rw [hperm]
          have hval0 : (if h : Fin.last m = π 0 then (⟨(v (Fin.last m)).1 + 1, h ▸ hv⟩ : Fin N)
              else v (Fin.last m)).1 = 0 := hv0'
          omega
      · by_cases hrl : r.1 = m + 1
        · have hr_eq : r = Fin.last (m + 1) := Fin.ext hrl
          subst hr_eq
          have hvpos := hflip_rl_pos v π hdoor hnotb
          rw [hflip_rl v π hvpos]
          let v' : Fin (m + 1) → Fin N := fun i =>
            if _h : i = π (Fin.last m) then ⟨(v i).1 - 1, by have := (v i).2; omega⟩ else v i
          let π' : Equiv.Perm (Fin (m + 1)) := π * rotL⁻¹
          have hπ'0 : π' 0 = π (Fin.last m) := by
            dsimp [π']
            rw [show rotL.symm 0 = Fin.last m from hrot_inv0]
          have hv'0 : (v' (π' 0)).1 + 1 < N := by
            rw [hπ'0]; dsimp [v']; rw [if_pos rfl]
            dsimp only
            have := (v (π (Fin.last m))).2
            have := hvpos
            omega
          have hv_back : (fun i => if h : i = π' 0 then ⟨(v' i).1 + 1, h ▸ hv'0⟩ else v' i) = v := by
            funext i
            apply Fin.ext
            dsimp [v']
            by_cases hi : i = π (Fin.last m)
            · have hi' : i = π' 0 := hi.trans hπ'0.symm
              rw [dif_pos hi']
              dsimp only
              (split_ifs; try contradiction)
              dsimp only
              subst hi
              have := hvpos
              omega
            · have hi' : i ≠ π' 0 := fun h => hi (h.trans hπ'0)
              rw [dif_neg hi']
              (split_ifs; try contradiction)
              rfl
          have hπ_back : π' * rotL = π := by simp [π']
          refine ⟨?_, ?_⟩
          · dsimp [isDoor] at hdoor ⊢
            have hstep := hflip_step_r0 v' π' hv'0
            dsimp only at hstep
            rw [hv_back, hπ_back] at hstep
            exact hstep.symm.trans hdoor
          · rintro ⟨hlast, _, _⟩
            simp [Fin.ext_iff] at hlast
        · dsimp [flipDoor]
          rw [dif_neg hr0, dif_neg hrl]
          refine ⟨?_, ?_⟩
          · dsimp [isDoor] at hdoor ⊢
            rw [← hdoor]
            refine Finset.image_congr fun k hk => ?_
            rw [hkuhn_swap v π r hr0 hrl k (mem_erase.mp hk).1]
          · rintro ⟨hlast, _, _⟩
            exact hrl (congrArg Fin.val hlast)
    have hflip_ne : ∀ d ∈ intDoors, flipDoor d ≠ d := by
      intro ⟨⟨v, π⟩, r⟩ hd
      simp only [intDoors, doorPairs, mem_filter, mem_univ, true_and] at hd
      by_cases hr0 : r.1 = 0
      · have hr_eq : r = 0 := Fin.ext hr0
        subst hr_eq
        have hv := hno_r0_bdry v π hd.1
        rw [hflip_r0 v π hv]
        intro heq
        have h2' := congrArg (fun x => x.2.1) heq
        simp at h2'
      · by_cases hrl : r.1 = m + 1
        · have hr_eq : r = Fin.last (m + 1) := Fin.ext hrl
          subst hr_eq
          have hvpos := hflip_rl_pos v π hd.1 hd.2
          rw [hflip_rl v π hvpos]
          intro heq
          have h2' := congrArg (fun x => x.2.1) heq
          simp at h2'
        · dsimp [flipDoor]
          rw [dif_neg hr0, dif_neg hrl]
          intro heq
          have hperm := (Prod.mk.inj (Prod.mk.inj heq).1).2
          have hsw := mul_left_cancel (hperm.trans (mul_one π).symm)
          have h1 := Equiv.ext_iff.mp hsw ⟨r.1 - 1, by omega⟩
          simp [Equiv.swap_apply_left] at h1
          omega
    have hflip_invol : ∀ d ∈ intDoors, flipDoor (flipDoor d) = d := by
      intro ⟨⟨v, π⟩, r⟩ hd
      simp only [intDoors, doorPairs, mem_filter, mem_univ, true_and] at hd
      by_cases hr0 : r.1 = 0
      · have hr_eq : r = 0 := Fin.ext hr0
        subst hr_eq
        have hv := hno_r0_bdry v π hd.1
        have hmem1 := hflip_mem ((v, π), 0) (by
          simp only [intDoors, doorPairs, mem_filter, mem_univ, true_and]; exact hd)
        rw [hflip_r0 v π hv] at hmem1 ⊢
        simp only [intDoors, doorPairs, mem_filter, mem_univ, true_and] at hmem1
        have hvpos' := hflip_rl_pos _ _ hmem1.1 hmem1.2
        rw [hflip_rl _ _ hvpos']
        have hπ_last : (π * rotL) (Fin.last m) = π 0 := by rw [Equiv.Perm.mul_apply, hrot_last]
        refine Prod.ext (Prod.ext ?_ ?_) rfl
        · ext i
          rw [hπ_last]
          dsimp
          by_cases hi : i = π 0 <;> simp [hi]
        · simp [mul_assoc]
      · by_cases hrl : r.1 = m + 1
        · have hr_eq : r = Fin.last (m + 1) := Fin.ext hrl
          subst hr_eq
          have hvpos := hflip_rl_pos v π hd.1 hd.2
          have hmem1 := hflip_mem ((v, π), Fin.last (m + 1)) (by
            simp only [intDoors, doorPairs, mem_filter, mem_univ, true_and]; exact hd)
          rw [hflip_rl v π hvpos] at hmem1 ⊢
          simp only [intDoors, doorPairs, mem_filter, mem_univ, true_and] at hmem1
          have hv' := hno_r0_bdry _ _ hmem1.1
          rw [hflip_r0 _ _ hv']
          have hπ'0 : (π * rotL⁻¹) 0 = π (Fin.last m) := by rw [Equiv.Perm.mul_apply, hrot_inv0]
          refine Prod.ext (Prod.ext ?_ ?_) rfl
          · funext i
            apply Fin.ext
            dsimp only
            by_cases hi : i = π (Fin.last m)
            · have hi' : i = (π * rotL⁻¹) 0 := hi.trans hπ'0.symm
              rw [dif_pos hi']
              dsimp only
              (split_ifs; try contradiction)
              dsimp only
              subst hi
              have := hvpos
              omega
            · have hi' : i ≠ (π * rotL⁻¹) 0 := fun h => hi (h.trans hπ'0)
              rw [dif_neg hi']
              (split_ifs; try contradiction)
              rfl
          · simp [mul_assoc]
        · dsimp [flipDoor]
          rw [dif_neg hr0, dif_neg hrl, dif_neg hr0, dif_neg hrl]
          refine Prod.ext (Prod.ext rfl ?_) rfl
          rw [mul_assoc, Equiv.swap_mul_self, mul_one]
    have heven_int : Even #intDoors := even_card_of_involution intDoors flipDoor hflip_mem hflip_ne hflip_invol
    let c' : (Fin m → Fin (N + 1)) → Fin (m + 1) := fun u =>
      if h : (c (Fin.snoc u 0)).1 < m + 1 then ⟨(c (Fin.snoc u 0)).1, h⟩ else ⟨0, Nat.succ_pos m⟩
    have hc'_val : ∀ u, (c' u).1 = (c (Fin.snoc u 0)).1 := fun u => by
      have hbd : (c (Fin.snoc u 0)).1 ≤ m := by
        simpa using hc.1 (Fin.snoc u 0) (Fin.last m) (by simp)
      have hlt : (c (Fin.snoc u 0)).1 < m + 1 := by omega
      dsimp [c']
      rw [dif_pos hlt]
    have hc'_adm : pmAdmissible m N c' := by
      refine ⟨fun u i hui => ?_, fun u i hui => ?_⟩
      · rw [hc'_val]
        simpa using hc.1 (Fin.snoc u 0) i.castSucc (by simpa using hui)
      · intro heq
        have hne := hc.2 (Fin.snoc u 0) i.castSucc (by simpa using hui)
        apply hne
        apply Fin.ext
        rw [← hc'_val u, heq]
        rfl
    let rbSimp := (univ : Finset ((Fin m → Fin N) × Equiv.Perm (Fin m))).filter (isRainbow m N c')
    have hbdry_bij : #bdryDoors = #rbSimp := by
      let liftPerm : Equiv.Perm (Fin m) → Equiv.Perm (Fin (m + 1)) := fun π =>
        ⟨Fin.snoc (fun i : Fin m => (π i).castSucc) (Fin.last m),
         Fin.snoc (fun i : Fin m => (π.symm i).castSucc) (Fin.last m),
         fun j => Fin.lastCases (by simp) (fun i => by simp) j,
         fun j => Fin.lastCases (by simp) (fun i => by simp) j⟩
      have h_lift_cs : ∀ π (i : Fin m), liftPerm π i.castSucc = (π i).castSucc := fun π i => by
        dsimp [liftPerm]; simp
      have h_lift_last : ∀ π, liftPerm π (Fin.last m) = Fin.last m := fun π => by
        dsimp [liftPerm]; simp
      have h_lift_symm_cs : ∀ π (i : Fin m), (liftPerm π).symm i.castSucc = (π.symm i).castSucc := fun π i => by
        dsimp [liftPerm]; simp
      have h_lift_symm_last : ∀ π, (liftPerm π).symm (Fin.last m) = Fin.last m := fun π => by
        dsimp [liftPerm]; simp
      let toBdry : ((Fin m → Fin N) × Equiv.Perm (Fin m)) →
          (((Fin (m + 1) → Fin N) × Equiv.Perm (Fin (m + 1))) × Fin (m + 2)) :=
        fun σ => ((Fin.snoc σ.1 ⟨0, hN⟩, liftPerm σ.2), Fin.last (m + 1))
      have hkv_eq : ∀ (v : Fin m → Fin N) (π : Equiv.Perm (Fin m)) (k : Fin (m + 1)),
          kuhnVert (m + 1) N (Fin.snoc v ⟨0, hN⟩) (liftPerm π) k.castSucc =
            Fin.snoc (kuhnVert m N v π k) 0 := by
        intro v π k
        ext j
        induction j using Fin.lastCases with
        | last =>
          dsimp [kuhnVert]
          rw [Fin.snoc_last, h_lift_symm_last]
          simp [show ¬ m < k.1 by omega]
        | cast i =>
          dsimp [kuhnVert]
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc, h_lift_symm_cs]
          rfl
      have hrb_iff : ∀ σ, isRainbow m N c' σ ↔ isDoor (m + 1) N c (toBdry σ) := by
        intro ⟨v, π⟩
        dsimp [isRainbow, isDoor, toBdry]
        constructor
        · intro hrb
          ext y
          simp only [mem_image, mem_erase, mem_univ, and_true]
          constructor
          · rintro ⟨k, hk, rfl⟩
            obtain ⟨k₀, rfl⟩ := Fin.exists_castSucc_eq.mpr hk
            rw [hkv_eq]
            have hbd : (c (Fin.snoc (kuhnVert m N v π k₀) 0)).1 ≤ m := by
              simpa using hc.1 _ (Fin.last m) (by simp)
            intro heq
            have := congrArg Fin.val heq; simp at this; omega
          · intro hy
            have hy_lt : y.1 < m + 1 := Fin.lt_last_iff_ne_last.mpr hy
            let y' : Fin (m + 1) := ⟨y.1, hy_lt⟩
            have hy'_mem : y' ∈ univ.image (fun k => c' (kuhnVert m N v π k)) := by
              rw [hrb]; exact mem_univ y'
            obtain ⟨k₀, _, hk₀⟩ := mem_image.mp hy'_mem
            refine ⟨k₀.castSucc, (Fin.castSucc_lt_last k₀).ne, ?_⟩
            rw [hkv_eq]
            apply Fin.ext
            rw [← hc'_val, hk₀]
        · intro hdoor
          ext y'
          simp only [mem_image, mem_univ, true_and, iff_true]
          have hy_mem : y'.castSucc ∈ (univ.erase (Fin.last (m + 1))).image
              (fun k => c (kuhnVert (m + 1) N (Fin.snoc v ⟨0, hN⟩) (liftPerm π) k)) := by
            rw [hdoor, mem_erase]
            exact ⟨(Fin.castSucc_lt_last y').ne, mem_univ _⟩
          obtain ⟨k, hk, hk_eq⟩ := mem_image.mp hy_mem
          obtain ⟨k₀, rfl⟩ := Fin.exists_castSucc_eq.mpr (mem_erase.mp hk).1
          refine ⟨k₀, Fin.ext ?_⟩
          rw [hc'_val, ← hkv_eq, hk_eq]
          rfl
      refine (Finset.card_bij (fun σ _ => toBdry σ) ?_ ?_ ?_).symm
      · intro σ hσ
        simp only [rbSimp, bdryDoors, doorPairs, mem_filter, mem_univ, true_and] at hσ ⊢
        refine ⟨(hrb_iff σ).mp hσ, rfl, h_lift_last σ.2, by simp [toBdry]⟩
      · intro ⟨v₁, π₁⟩ _ ⟨v₂, π₂⟩ _ heq
        have h1 := (Prod.mk.inj (Prod.mk.inj heq).1).1
        have h2 := (Prod.mk.inj (Prod.mk.inj heq).1).2
        refine Prod.ext (funext fun i => ?_) (Equiv.ext fun i => ?_)
        · have := congrFun h1 i.castSucc; simpa [toBdry] using this
        · have := congrArg (fun (e : Equiv.Perm (Fin (m + 1))) => e i.castSucc) h2
          dsimp [toBdry] at this
          rw [h_lift_cs, h_lift_cs] at this
          exact Fin.castSucc_inj.mp this
      · intro ⟨⟨v, π⟩, r⟩ hd
        simp only [bdryDoors, doorPairs, mem_filter, mem_univ, true_and] at hd
        rcases hd with ⟨hdoor, hr_eq, hπ_last, hv_last⟩
        let v' : Fin m → Fin N := fun i => v i.castSucc
        have hπ_lt : ∀ i : Fin m, (π i.castSucc).1 < m := fun i => by
          have hne : π i.castSucc ≠ Fin.last m := by
            intro h
            have h1 := π.injective (h.trans hπ_last.symm)
            exact (Fin.castSucc_lt_last i).ne h1
          exact Fin.lt_last_iff_ne_last.mpr hne
        have hπ_symm_lt : ∀ i : Fin m, (π.symm i.castSucc).1 < m := fun i => by
          have hne : π.symm i.castSucc ≠ Fin.last m := by
            intro h
            have := congrArg π h
            rw [Equiv.apply_symm_apply, hπ_last] at this
            exact (Fin.castSucc_lt_last i).ne this
          exact Fin.lt_last_iff_ne_last.mpr hne
        let π' : Equiv.Perm (Fin m) :=
          ⟨fun i => ⟨(π i.castSucc).1, hπ_lt i⟩,
           fun i => ⟨(π.symm i.castSucc).1, hπ_symm_lt i⟩,
           fun i => Fin.ext (by simp),
           fun i => Fin.ext (by simp)⟩
        have hto : toBdry (v', π') = ((v, π), r) := by
          refine Prod.ext (Prod.ext ?_ ?_) hr_eq.symm
          · ext j
            induction j using Fin.lastCases with
            | last => simpa [toBdry] using hv_last.symm
            | cast i => simp [toBdry, v']
          · refine Equiv.ext (Fin.lastCases ?_ (fun i => ?_))
            · change liftPerm π' (Fin.last m) = π (Fin.last m)
              rw [h_lift_last, hπ_last]
            · change liftPerm π' i.castSucc = π i.castSucc
              rw [h_lift_cs]; exact Fin.ext rfl
        refine ⟨(v', π'), mem_filter.mpr ⟨mem_univ _, (hrb_iff (v', π')).mpr (hto ▸ hdoor)⟩, hto⟩
    have hmod_rb := doors_equiv_rainbows_mod_two (m + 1) N c
    have hih := ih c' hc'_adm
    rcases heven_int with ⟨k, hk⟩
    dsimp only [doorPairs] at hpart
    dsimp only [rbSimp] at hbdry_bij
    rw [Nat.odd_iff] at hih ⊢
    rw [hmod_rb, hpart, hbdry_bij, hk]
    omega

private lemma poincare_miranda_strict (n : ℕ) (G : (Fin n → ℝ) → (Fin n → ℝ))
    (hG : ContinuousOn G (Set.Icc (-1) 1))
    (hpos : ∀ i, ∀ u ∈ Set.Icc (-1 : Fin n → ℝ) 1, u i = 1 → 0 < G u i)
    (hneg : ∀ i, ∀ u ∈ Set.Icc (-1 : Fin n → ℝ) 1, u i = -1 → G u i < 0) :
    ∃ w ∈ Set.Icc (-1 : Fin n → ℝ) 1, ∀ i, G w i = 0 := by
  classical
  have hgrid : ∀ N : ℕ, 1 ≤ N →
      ∃ (w : Fin n → ℝ) (u : Fin (n + 1) → (Fin n → ℝ)),
        w ∈ Set.Icc (-1 : Fin n → ℝ) 1 ∧
        (∀ k, u k ∈ Set.Icc (-1 : Fin n → ℝ) 1) ∧
        (∀ k i, |u k i - w i| ≤ 2 / (N : ℝ)) ∧
        (∀ i : Fin n, G (u i.castSucc) i < 0) ∧
        (∀ i : Fin n, 0 ≤ G (u (Fin.last n)) i) := by
    intro N hN
    let x : (Fin n → Fin (N + 1)) → (Fin n → ℝ) := fun u i => -1 + 2 * ((u i).1 : ℝ) / (N : ℝ)
    have hx_mem : ∀ u, x u ∈ Set.Icc (-1 : Fin n → ℝ) 1 := fun u => by
      refine ⟨fun i => ?_, fun i => ?_⟩
      · have h0 : 0 ≤ 2 * ((u i).1 : ℝ) / (N : ℝ) := by positivity
        dsimp [x]; linarith
      · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        have hle : ((u i).1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (u i).2
        have hdiv : 2 * ((u i).1 : ℝ) / (N : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hNpos]; linarith
        dsimp [x]; linarith
    let c : (Fin n → Fin (N + 1)) → Fin (n + 1) := fun u =>
      if h : (univ.filter (fun i : Fin n => G (x u) i < 0)).Nonempty then
        Fin.castSucc ((univ.filter (fun i : Fin n => G (x u) i < 0)).min' h)
      else Fin.last n
    have hc_adm : pmAdmissible n N c := by
      refine ⟨fun u i hui => ?_, fun u i hui => ?_⟩
      · have hxi : x u i = -1 := by dsimp [x]; rw [hui]; simp
        have hneg_i : G (x u) i < 0 := hneg i (x u) (hx_mem u) hxi
        have hi_mem : i ∈ univ.filter (fun j : Fin n => G (x u) j < 0) :=
          mem_filter.mpr ⟨mem_univ i, hneg_i⟩
        have hne : (univ.filter (fun j : Fin n => G (x u) j < 0)).Nonempty := ⟨i, hi_mem⟩
        dsimp [c]; rw [dif_pos hne]
        exact Finset.min'_le _ i hi_mem
      · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        have hxi : x u i = 1 := by
          dsimp [x]; rw [hui]; field_simp [hNpos.ne']; ring
        have hpos_i : 0 < G (x u) i := hpos i (x u) (hx_mem u) hxi
        have hi_not : i ∉ univ.filter (fun j : Fin n => G (x u) j < 0) := by
          simp [hpos_i.not_gt]
        dsimp [c]
        split_ifs with hne
        · intro heq
          apply hi_not
          rw [← Fin.castSucc_inj.mp heq]
          exact Finset.min'_mem _ hne
        · exact (Fin.castSucc_lt_last i).ne'
    have hodd := kuhn_sperner_odd n N hN c hc_adm
    have hpos_card : 0 < #((univ : Finset ((Fin n → Fin N) × Equiv.Perm (Fin n))).filter (isRainbow n N c)) :=
      Nat.pos_of_ne_zero fun hz => by rw [hz] at hodd; exact absurd hodd (by decide)
    obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hpos_card
    have hrb : isRainbow n N c σ := (mem_filter.mp hσ).2
    have hex_k : ∀ y : Fin (n + 1), ∃ k : Fin (n + 1), c (kuhnVert n N σ.1 σ.2 k) = y := fun y => by
      have hy : y ∈ univ.image (fun k => c (kuhnVert n N σ.1 σ.2 k)) := by rw [hrb]; exact mem_univ y
      obtain ⟨k, _, hk⟩ := mem_image.mp hy
      exact ⟨k, hk⟩
    choose kfn hkfn using hex_k
    let v₀ := kuhnVert n N σ.1 σ.2 0
    refine ⟨x v₀, fun k => x (kuhnVert n N σ.1 σ.2 (kfn k)), hx_mem v₀,
      fun k => hx_mem _, fun k i => ?_, fun i => ?_, fun i => ?_⟩
    · have hv₀ : (v₀ i).1 = (σ.1 i).1 := by simp [v₀, kuhnVert]
      have hv_diff : |((kuhnVert n N σ.1 σ.2 (kfn k) i).1 : ℝ) - ((v₀ i).1 : ℝ)| ≤ 1 := by
        dsimp [kuhnVert]
        rw [hv₀]
        split_ifs <;> simp
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have heq : x (kuhnVert n N σ.1 σ.2 (kfn k)) i - x v₀ i =
          (2 / (N : ℝ)) * (((kuhnVert n N σ.1 σ.2 (kfn k) i).1 : ℝ) - ((v₀ i).1 : ℝ)) := by
        dsimp [x]; ring
      rw [heq, abs_mul, abs_of_pos (div_pos two_pos hNpos)]
      calc (2 / (N : ℝ)) * |((kuhnVert n N σ.1 σ.2 (kfn k) i).1 : ℝ) - ((v₀ i).1 : ℝ)|
          ≤ (2 / (N : ℝ)) * 1 := mul_le_mul_of_nonneg_left hv_diff (by positivity)
        _ = 2 / (N : ℝ) := mul_one _
    · have hck := hkfn i.castSucc
      dsimp [c] at hck
      split_ifs at hck with hne
      · have hmin := Fin.castSucc_inj.mp hck
        have hmem := Finset.min'_mem _ hne
        rw [hmin] at hmem
        exact (mem_filter.mp hmem).2
      · exact absurd hck (Fin.castSucc_lt_last i).ne'
    · have hck := hkfn (Fin.last n)
      dsimp [c] at hck
      split_ifs at hck with hne
      · exact absurd hck (Fin.castSucc_lt_last _).ne
      · by_contra hlt
        push Not at hlt
        exact hne ⟨i, mem_filter.mpr ⟨mem_univ i, hlt⟩⟩
  have hcomp : IsCompact (Set.Icc (-1 : Fin n → ℝ) 1) := isCompact_Icc
  choose wseq useq hw_mem hu_mem hdist hG_neg hG_nonneg using
    fun m : ℕ => hgrid (m + 1) (Nat.succ_pos m)
  obtain ⟨w, hw, φ, hφ, hwtend⟩ := hcomp.tendsto_subseq hw_mem
  have hutend : ∀ k : Fin (n + 1),
      Filter.Tendsto (fun m => useq (φ m) k) Filter.atTop (nhds w) := by
    intro k
    rw [Metric.tendsto_atTop] at hwtend ⊢
    intro ε hε
    obtain ⟨M₁, hM₁⟩ := hwtend (ε / 2) (half_pos hε)
    obtain ⟨M₂, hM₂⟩ := exists_nat_gt (4 / ε)
    refine ⟨max M₁ M₂, fun m hm => ?_⟩
    have hm1 : M₁ ≤ m := le_trans (le_max_left _ _) hm
    have hm2 : M₂ ≤ m := le_trans (le_max_right _ _) hm
    have hphi : m ≤ φ m := hφ.id_le m
    have hd1 : dist (wseq (φ m)) w < ε / 2 := hM₁ m hm1
    have hd2 : dist (useq (φ m) k) (wseq (φ m)) ≤ 2 / ((φ m + 1 : ℕ) : ℝ) := by
      rw [dist_pi_le_iff (by positivity)]
      intro i
      rw [Real.dist_eq]
      exact hdist (φ m) k i
    have hdiv_lt : 2 / ((φ m + 1 : ℕ) : ℝ) < ε / 2 := by
      have hpm : (4 / ε : ℝ) < ((φ m + 1 : ℕ) : ℝ) := by
        calc (4 / ε : ℝ) < (M₂ : ℝ) := hM₂
          _ ≤ (m : ℝ) := by exact_mod_cast hm2
          _ ≤ (φ m : ℝ) := by exact_mod_cast hphi
          _ < ((φ m + 1 : ℕ) : ℝ) := by push_cast; linarith
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      rw [div_lt_iff₀ hε] at hpm
      linarith
    exact lt_of_le_of_lt (dist_triangle _ _ _) (by linarith)
  refine ⟨w, hw, fun i => ?_⟩
  have hGcont : ContinuousWithinAt G (Set.Icc (-1 : Fin n → ℝ) 1) w := hG w hw
  have hle0 : G w i ≤ 0 := by
    have hlim : Filter.Tendsto (fun m => G (useq (φ m) i.castSucc) i) Filter.atTop (nhds (G w i)) :=
      ((continuous_apply i).continuousAt.comp_continuousWithinAt hGcont).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hutend i.castSucc)
          (Filter.Eventually.of_forall fun m => hu_mem (φ m) i.castSucc))
    exact le_of_tendsto hlim (Filter.Eventually.of_forall fun m => (hG_neg (φ m) i).le)
  have hge0 : 0 ≤ G w i := by
    have hlim : Filter.Tendsto (fun m => G (useq (φ m) (Fin.last n)) i) Filter.atTop (nhds (G w i)) :=
      ((continuous_apply i).continuousAt.comp_continuousWithinAt hGcont).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hutend (Fin.last n))
          (Filter.Eventually.of_forall fun m => hu_mem (φ m) (Fin.last n)))
    exact ge_of_tendsto hlim (Filter.Eventually.of_forall fun m => hG_nonneg (φ m) i)
  linarith

private lemma poincare_miranda_cube {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ))
    (hF : ContinuousOn F (Set.Icc (-1) 1))
    (hpos : ∀ i, ∀ u ∈ Set.Icc (-1 : Fin n → ℝ) 1, u i = 1 → 0 ≤ F u i)
    (hneg : ∀ i, ∀ u ∈ Set.Icc (-1 : Fin n → ℝ) 1, u i = -1 → F u i ≤ 0) :
    ∃ w ∈ Set.Icc (-1 : Fin n → ℝ) 1, ∀ i, F w i = 0 := by
  let G : ℕ → (Fin n → ℝ) → (Fin n → ℝ) := fun m u i =>
    F u i + (1 / ((m + 1 : ℕ) : ℝ)) * u i
  have hGm : ∀ m : ℕ, ∃ w ∈ Set.Icc (-1 : Fin n → ℝ) 1, ∀ i, G m w i = 0 := fun m => by
    have hm1 : (0 : ℝ) < 1 / ((m + 1 : ℕ) : ℝ) := by positivity
    refine poincare_miranda_strict n (G m) ?_ ?_ ?_
    · refine continuousOn_pi.mpr fun i => ?_
      exact (continuous_apply i |>.comp_continuousOn hF).add
        (continuousOn_const.mul (continuous_apply i).continuousOn)
    · intro i u hu hui
      dsimp [G]; rw [hui, mul_one]; linarith [hpos i u hu hui]
    · intro i u hu hui
      dsimp [G]; rw [hui]; linarith [hneg i u hu hui]
  choose wseq hw_mem hG_zero using hGm
  have hcomp : IsCompact (Set.Icc (-1 : Fin n → ℝ) 1) := isCompact_Icc
  obtain ⟨w, hw, φ, hφ, hwtend⟩ := hcomp.tendsto_subseq hw_mem
  refine ⟨w, hw, fun i => ?_⟩
  have hFlim : Filter.Tendsto (fun k => F (wseq (φ k)) i) Filter.atTop (nhds (F w i)) :=
    ((continuous_apply i).continuousAt.comp_continuousWithinAt (hF w hw)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hwtend
        (Filter.Eventually.of_forall fun k => hw_mem (φ k)))
  have hFeq : (fun k => F (wseq (φ k)) i) =
      fun k => -(1 / ((φ k + 1 : ℕ) : ℝ)) * wseq (φ k) i := by
    ext k
    have hz := hG_zero (φ k) i
    dsimp [G] at hz
    linarith
  have hRlim : Filter.Tendsto (fun k => -(1 / ((φ k + 1 : ℕ) : ℝ)) * wseq (φ k) i)
      Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun k : ℕ => -(1 / ((φ k + 1 : ℕ) : ℝ))) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [Nat.cast_add] using (h1.comp hφ.tendsto_atTop).neg
    have hwlim_i : Filter.Tendsto (fun k => wseq (φ k) i) Filter.atTop (nhds (w i)) :=
      (continuous_apply i).continuousAt.tendsto.comp hwtend
    simpa using hinv.mul hwlim_i
  rw [hFeq] at hFlim
  exact tendsto_nhds_unique hFlim hRlim


theorem solution (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d)
    (F : ℝ × ℝ → ℝ) (hF : ContinuousOn F (Set.Icc a b ×ˢ Set.Icc c d))
    (hleft : ∀ t ∈ Set.Icc c d, 0 ≤ F (a, t))
    (hright : ∀ t ∈ Set.Icc c d, F (b, t) ≤ 0) :
    ∃ W : Set (ℝ × ℝ), W ⊆ Set.Icc a b ×ˢ Set.Icc c d ∧ (∀ p ∈ W, F p = 0) ∧
      IsPreconnected W ∧ (∃ s : ℝ, (s, c) ∈ W) ∧ (∃ s : ℝ, (s, d) ∈ W) := by
  by_cases hab_eq : a = b
  · subst hab_eq
    refine ⟨{a} ×ˢ Set.Icc c d,
      Set.prod_mono_left (Set.singleton_subset_iff.mpr (Set.left_mem_Icc.mpr hab)),
      fun p hp => ?_, ?_, ?_, ?_⟩
    · rcases hp with ⟨rfl, ht⟩
      exact le_antisymm (hright p.2 ht) (hleft p.2 ht)
    · exact isPreconnected_singleton.prod isPreconnected_Icc
    · exact ⟨a, rfl, Set.left_mem_Icc.mpr hcd⟩
    · exact ⟨a, rfl, Set.right_mem_Icc.mpr hcd⟩
  by_cases hcd_eq : c = d
  · subst hcd_eq
    have hcont_line : ContinuousOn (fun s : ℝ => F (s, c)) (Set.Icc a b) :=
      hF.comp (Continuous.continuousOn (continuous_id.prodMk continuous_const))
        (fun s hs => ⟨hs, Set.left_mem_Icc.mpr hcd⟩)
    have h0_mem : (0 : ℝ) ∈ Set.Icc (F (b, c)) (F (a, c)) :=
      ⟨hright c (Set.left_mem_Icc.mpr hcd), hleft c (Set.left_mem_Icc.mpr hcd)⟩
    obtain ⟨s₀, hs₀, hFs₀⟩ := intermediate_value_Icc' hab hcont_line h0_mem
    refine ⟨{(s₀, c)}, Set.singleton_subset_iff.mpr ⟨hs₀, Set.left_mem_Icc.mpr hcd⟩,
      fun p hp => by rw [hp]; exact hFs₀, isPreconnected_singleton, ⟨s₀, rfl⟩, ⟨s₀, rfl⟩⟩
  have hab_lt : a < b := lt_of_le_of_ne hab hab_eq
  have hcd_lt : c < d := lt_of_le_of_ne hcd hcd_eq
  let K : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc c d
  let Z : Set (ℝ × ℝ) := {q ∈ K | F q = 0}
  by_cases hex : ∃ z ∈ Z, (∃ s : ℝ, (s, c) ∈ connectedComponentIn Z z) ∧
      (∃ s : ℝ, (s, d) ∈ connectedComponentIn Z z)
  · obtain ⟨z, _, hs1, hs2⟩ := hex
    exact ⟨connectedComponentIn Z z, (connectedComponentIn_subset Z z).trans (fun _ h => h.1),
      fun q hq => (connectedComponentIn_subset Z z hq).2,
      isPreconnected_connectedComponentIn, hs1, hs2⟩
  exfalso
  have hK_closed : IsClosed K := isClosed_Icc.prod isClosed_Icc
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hZ_closed : IsClosed Z := by
    have hZ_eq : Z = K ∩ F ⁻¹' {(0 : ℝ)} := rfl
    rw [hZ_eq]
    exact hF.preimage_isClosed_of_isClosed hK_closed isClosed_singleton
  have hZ_compact : IsCompact Z := hK_compact.of_isClosed_subset hZ_closed (fun _ h => h.1)
  have : CompactSpace Z := isCompact_iff_compactSpace.mp hZ_compact
  let B : Set Z := {x : Z | x.1.2 = c}
  let T : Set Z := {y : Z | y.1.2 = d}
  have hB_closed : IsClosed B := isClosed_singleton.preimage (continuous_snd.comp continuous_subtype_val)
  have hT_closed : IsClosed T := isClosed_singleton.preimage (continuous_snd.comp continuous_subtype_val)
  have hB_compact : IsCompact B := hB_closed.isCompact
  have hT_compact : IsCompact T := hT_closed.isCompact
  have hsep : ∀ x ∈ B, ∀ y ∈ T, y ∉ connectedComponent x := fun x hx y hy hy_mem => by
    apply hex
    refine ⟨x.1, x.2, ⟨x.1.1, ?_⟩, ⟨y.1.1, ?_⟩⟩
    · rw [← hx]
      exact mem_connectedComponentIn x.2
    · rw [connectedComponentIn_eq_image x.2, ← hy]
      exact ⟨y, hy_mem, rfl⟩
  have hU_x : ∀ x ∈ B, ∃ U : Set Z, IsClopen U ∧ x ∈ U ∧ Disjoint U T := by
    intro x hx
    let P := { U : Set Z // IsClopen U ∧ x ∈ U }
    have hcov : T ⊆ ⋃ p : P, (p.1 : Set Z)ᶜ := by
      intro y hy
      have hnot : y ∉ connectedComponent x := hsep x hx y hy
      rw [connectedComponent_eq_iInter_isClopen x, Set.mem_iInter, not_forall] at hnot
      obtain ⟨p, hp⟩ := hnot
      exact Set.mem_iUnion.mpr ⟨p, hp⟩
    obtain ⟨s, hs⟩ := hT_compact.elim_finite_subcover (fun p : P => (p.1 : Set Z)ᶜ)
      (fun p => p.2.1.isClosed.isOpen_compl) hcov
    refine ⟨⋂ p ∈ s, (p.1 : Set Z), ?_, ?_, ?_⟩
    · exact ⟨isClosed_biInter fun p _ => p.2.1.isClosed, isOpen_biInter_finset fun p _ => p.2.1.isOpen⟩
    · exact Set.mem_iInter₂.mpr fun p _ => p.2.2
    · rw [Set.disjoint_left]
      intro z hz hT
      have hz' := hs hT
      simp only [Set.mem_iUnion, Set.mem_compl_iff] at hz'
      obtain ⟨p, hp, hzp⟩ := hz'
      exact hzp (Set.mem_iInter₂.mp hz p hp)
  choose U_fn hU_cl hU_mem hU_disj using fun x : B => hU_x x.1 x.2
  have hcovB : B ⊆ ⋃ x : B, U_fn x := fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hU_mem ⟨z, hz⟩⟩
  obtain ⟨sB, hsB⟩ := hB_compact.elim_finite_subcover (fun x : B => U_fn x)
    (fun x => (hU_cl x).isOpen) hcovB
  let U : Set Z := ⋃ x ∈ sB, U_fn x
  have hU_clopen : IsClopen U :=
    ⟨sB.finite_toSet.isClosed_biUnion fun x _ => (hU_cl x).isClosed,
      isOpen_biUnion fun x _ => (hU_cl x).isOpen⟩
  have hBU : B ⊆ U := hsB
  have hUT : Disjoint U T := by
    rw [Set.disjoint_left]
    intro z hz hT
    simp only [U, Set.mem_iUnion] at hz
    obtain ⟨x, _, hzx⟩ := hz
    exact (Set.disjoint_left.mp (hU_disj x)) hzx hT
  let Z₁ : Set (ℝ × ℝ) := Subtype.val '' U
  let Z₂ : Set (ℝ × ℝ) := Subtype.val '' Uᶜ
  have hZ₁_compact : IsCompact Z₁ := hU_clopen.isClosed.isCompact.image continuous_subtype_val
  have hZ₂_compact : IsCompact Z₂ := hU_clopen.isOpen.isClosed_compl.isCompact.image continuous_subtype_val
  have hZ₁_sub : Z₁ ⊆ Z := by rintro q ⟨z, _, rfl⟩; exact z.2
  have hZ₂_sub : Z₂ ⊆ Z := by rintro q ⟨z, _, rfl⟩; exact z.2
  have hZ_union : Z ⊆ Z₁ ∪ Z₂ := fun q hq => by
    by_cases hmem : (⟨q, hq⟩ : Z) ∈ U
    · exact Or.inl ⟨⟨q, hq⟩, hmem, rfl⟩
    · exact Or.inr ⟨⟨q, hq⟩, hmem, rfl⟩
  let K₁ : Set (ℝ × ℝ) := Z₁ ∪ (Set.Icc a b ×ˢ {c})
  let K₂ : Set (ℝ × ℝ) := Z₂ ∪ (Set.Icc a b ×ˢ {d})
  have hK₁_closed : IsClosed K₁ := hZ₁_compact.isClosed.union (isClosed_Icc.prod isClosed_singleton)
  have hK₂_closed : IsClosed K₂ := hZ₂_compact.isClosed.union (isClosed_Icc.prod isClosed_singleton)
  have hK₁_ne : K₁.Nonempty := ⟨(a, c), Or.inr ⟨Set.left_mem_Icc.mpr hab, rfl⟩⟩
  have hK₂_ne : K₂.Nonempty := ⟨(a, d), Or.inr ⟨Set.left_mem_Icc.mpr hab, rfl⟩⟩
  have hK_disj : Disjoint K₁ K₂ := by
    rw [Set.disjoint_left]
    rintro ⟨s, t⟩ h1 h2
    rcases h1 with ⟨z1, hz1U, h1eq⟩ | ⟨hs1, ht1⟩
    · rcases h2 with ⟨z2, hz2Uc, h2eq⟩ | ⟨hs2, ht2⟩
      · have : z1 = z2 := Subtype.ext (h1eq.trans h2eq.symm)
        rw [this] at hz1U
        exact hz2Uc hz1U
      · have hzT : z1 ∈ T := by change z1.1.2 = d; rw [h1eq]; exact ht2
        exact (Set.disjoint_left.mp hUT) hz1U hzT
    · rcases h2 with ⟨z2, hz2Uc, h2eq⟩ | ⟨hs2, ht2⟩
      · have hzB : z2 ∈ B := by change z2.1.2 = c; rw [h2eq]; exact ht1
        exact hz2Uc (hBU hzB)
      · have : c = d := ht1.symm.trans ht2
        exact hcd_lt.ne this
  let px : (Fin 2 → ℝ) → ℝ := fun u => a + ((u 0 + 1) / 2) * (b - a)
  let py : (Fin 2 → ℝ) → ℝ := fun u => c + ((u 1 + 1) / 2) * (d - c)
  let p : (Fin 2 → ℝ) → ℝ × ℝ := fun u => (px u, py u)
  have hp_mem : ∀ u ∈ Set.Icc (-1 : Fin 2 → ℝ) 1, p u ∈ K := fun u hu => by
    have h0a : -1 ≤ u 0 := hu.1 0
    have h0b : u 0 ≤ 1 := hu.2 0
    have h1a : -1 ≤ u 1 := hu.1 1
    have h1b : u 1 ≤ 1 := hu.2 1
    have ht0 : 0 ≤ (u 0 + 1) / 2 ∧ (u 0 + 1) / 2 ≤ 1 := ⟨by linarith, by linarith⟩
    have ht1 : 0 ≤ (u 1 + 1) / 2 ∧ (u 1 + 1) / 2 ≤ 1 := ⟨by linarith, by linarith⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp [p, px, py] <;> nlinarith
  have hp_cont : Continuous p := by
    refine Continuous.prodMk ?_ ?_
    · exact continuous_const.add (((continuous_apply 0 |>.add continuous_const).div_const 2).mul continuous_const)
    · exact continuous_const.add (((continuous_apply 1 |>.add continuous_const).div_const 2).mul continuous_const)
  let G : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun u i =>
    if i = 0 then -F (p u) else Metric.infDist (p u) K₁ - Metric.infDist (p u) K₂
  have hG_cont : ContinuousOn G (Set.Icc (-1) 1) := by
    refine continuousOn_pi.mpr fun i => ?_
    by_cases hi : i = 0
    · simp only [G, hi, ↓reduceIte]
      exact (hF.comp hp_cont.continuousOn hp_mem).neg
    · simp only [G, hi, ↓reduceIte]
      exact ((Metric.continuous_infDist_pt K₁).comp hp_cont).continuousOn.sub
        ((Metric.continuous_infDist_pt K₂).comp hp_cont).continuousOn
  have hG_pos : ∀ i, ∀ u ∈ Set.Icc (-1 : Fin 2 → ℝ) 1, u i = 1 → 0 ≤ G u i := by
    intro i u hu hui
    fin_cases i
    · dsimp [G]
      have hui0 : u 0 = 1 := hui
      have hpx : px u = b := by dsimp [px]; rw [hui0]; ring
      have hpy : py u ∈ Set.Icc c d := (hp_mem u hu).2
      have : p u = (b, py u) := Prod.ext hpx rfl
      rw [this]; linarith [hright (py u) hpy]
    · dsimp [G]
      have hui1 : u 1 = 1 := hui
      have hpy : py u = d := by dsimp [py]; rw [hui1]; ring
      have hp2 : p u ∈ K₂ := Or.inr ⟨(hp_mem u hu).1, hpy⟩
      rw [Metric.infDist_zero_of_mem hp2, sub_zero]
      exact Metric.infDist_nonneg
  have hG_neg : ∀ i, ∀ u ∈ Set.Icc (-1 : Fin 2 → ℝ) 1, u i = -1 → G u i ≤ 0 := by
    intro i u hu hui
    fin_cases i
    · dsimp [G]
      have hui0 : u 0 = -1 := hui
      have hpx : px u = a := by dsimp [px]; rw [hui0]; ring
      have hpy : py u ∈ Set.Icc c d := (hp_mem u hu).2
      have : p u = (a, py u) := Prod.ext hpx rfl
      rw [this]; linarith [hleft (py u) hpy]
    · dsimp [G]
      have hui1 : u 1 = -1 := hui
      have hpy : py u = c := by dsimp [py]; rw [hui1]; ring
      have hp1 : p u ∈ K₁ := Or.inr ⟨(hp_mem u hu).1, hpy⟩
      rw [Metric.infDist_zero_of_mem hp1, zero_sub]
      linarith [Metric.infDist_nonneg (x := p u) (s := K₂)]
  obtain ⟨w, hw, hw0⟩ := poincare_miranda_cube G hG_cont hG_pos hG_neg
  have hFw : F (p w) = 0 := by
    have h0 := hw0 0
    dsimp [G] at h0
    linarith
  have hd_eq : Metric.infDist (p w) K₁ = Metric.infDist (p w) K₂ := by
    have h1 := hw0 1
    dsimp [G] at h1
    linarith
  have hpZ : p w ∈ Z := ⟨hp_mem w hw, hFw⟩
  rcases hZ_union hpZ with h1 | h2
  · have hpK₁ : p w ∈ K₁ := Or.inl h1
    have hz1 : Metric.infDist (p w) K₁ = 0 := Metric.infDist_zero_of_mem hpK₁
    have hz2 : Metric.infDist (p w) K₂ = 0 := hd_eq.symm.trans hz1
    have hpK₂ : p w ∈ K₂ := (hK₂_closed.mem_iff_infDist_zero hK₂_ne).mpr hz2
    exact (Set.disjoint_left.mp hK_disj) hpK₁ hpK₂
  · have hpK₂ : p w ∈ K₂ := Or.inl h2
    have hz2 : Metric.infDist (p w) K₂ = 0 := Metric.infDist_zero_of_mem hpK₂
    have hz1 : Metric.infDist (p w) K₁ = 0 := hd_eq.trans hz2
    have hpK₁ : p w ∈ K₁ := (hK₁_closed.mem_iff_infDist_zero hK₁_ne).mpr hz1
    exact (Set.disjoint_left.mp hK_disj) hpK₁ hpK₂
