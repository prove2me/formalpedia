-- Prove2me | solution 1 for MindUploadOpen.PolarBitflip.polar_collapsible_or_full
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T19:05:06.59742+00:00
-- url     : https://prove2.me/submissions/a54150f7-2d70-4aa1-8866-1ac64209ea72

import Definitions.hex_1d.hex_d3.Def_MOP_PolarBitflip

open MindUploadOpen.ConvexCodes
open MindUploadOpen.PolarBitflip

namespace PolarAuxT04
open MindUploadOpen.ShellableBalls
open Classical

abbrev Ch (m : ℕ) := Finset (Fin m) → ZMod 2

def bd {m : ℕ} (c : Ch m) : Ch m :=
  fun t => ∑ i : Fin m, if i ∈ t then 0 else c (insert i t)

theorem zz (a : ZMod 2) : a + a = 0 := by
  revert a; decide

theorem bd_add {m : ℕ} (c d : Ch m) : bd (c + d) = bd c + bd d := by
  funext t
  simp only [bd, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  split_ifs <;> simp

theorem bd_smul {m : ℕ} (k : ZMod 2) (c : Ch m) : bd (fun t => k * c t) = fun t => k * bd c t := by
  funext t
  simp only [bd]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  split_ifs <;> simp

theorem bd_bd {m : ℕ} (c : Ch m) : bd (bd c) = 0 := by
  funext t
  simp only [bd, Pi.zero_apply]
  have h1 : (∑ i : Fin m, if i ∈ t then (0 : ZMod 2) else
      ∑ j : Fin m, if j ∈ insert i t then 0 else c (insert j (insert i t)))
      = ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)),
        (if p.1 ∈ t ∨ p.2 ∈ t ∨ p.1 = p.2 then 0 else c (insert p.2 (insert p.1 t))) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases hi : i ∈ t
    · simp [hi]
    · simp only [hi, if_false, false_or]
      refine Finset.sum_congr rfl ?_
      intro j _
      by_cases hj : j ∈ t
      · simp [hj]
      · by_cases hij : i = j
        · subst hij; simp
        · have : j ∉ insert i t := by
            simp [Finset.mem_insert]; exact ⟨fun h => hij h.symm, hj⟩
          simp [this, hj, hij]
  rw [h1]
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p _
    by_cases h : p.1 ∈ t ∨ p.2 ∈ t ∨ p.1 = p.2
    · have h' : p.2 ∈ t ∨ p.1 ∈ t ∨ p.2 = p.1 := by
        rcases h with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h.symm)
      simp only [h, h', if_true]; simp
    · have h' : ¬ (p.2 ∈ t ∨ p.1 ∈ t ∨ p.2 = p.1) := by
        intro h'; apply h
        rcases h' with h' | h' | h'
        · exact Or.inr (Or.inl h')
        · exact Or.inl h'
        · exact Or.inr (Or.inr h'.symm)
      simp only [h, h', if_false]
      rw [Finset.insert_comm]
      exact zz _
  · intro p _ hne heq
    apply hne
    have : p.1 = p.2 := by
      have := congrArg Prod.fst heq; simpa using this.symm
    simp [this]
  · intro p _; simp
  · intro p _; simp


theorem sr_down {m r : ℕ} {K : Code m} (h : ShellableRank K r) :
    ∀ t ∈ K, ∀ u, u ⊆ t → u ∈ K := by
  induction h with
  | simplex s => intro t ht u hu; exact (show u ⊆ s from hu.trans ht)
  | @attach K s r hK hs hI ihK ihI =>
    intro t ht u hu
    rcases ht with ht | ht
    · exact Or.inl (ihK t ht u hu)
    · exact Or.inr (show u ⊆ s from hu.trans ht)

theorem sr_card_le {m r : ℕ} {K : Code m} (h : ShellableRank K r) :
    ∀ t ∈ K, t.card ≤ r := by
  induction h with
  | simplex s => intro t ht; exact Finset.card_le_card ht
  | @attach K s r hK hs hI ihK ihI =>
    intro t ht
    rcases ht with ht | ht
    · exact ihK t ht
    · have := Finset.card_le_card (show t ⊆ s from ht); omega

theorem sr_ext {m r : ℕ} {K : Code m} (h : ShellableRank K r) :
    ∀ t ∈ K, ∃ f ∈ K, t ⊆ f ∧ f.card = r := by
  induction h with
  | simplex s => intro t ht; exact ⟨s, (show s ⊆ s from le_refl _), ht, rfl⟩
  | @attach K s r hK hs hI ihK ihI =>
    intro t ht
    rcases ht with ht | ht
    · obtain ⟨f, hf, htf, hfc⟩ := ihK t ht
      exact ⟨f, Or.inl hf, htf, hfc⟩
    · exact ⟨s, Or.inr (show s ⊆ s from le_refl _), ht, hs⟩

theorem sr_ne {m r : ℕ} {K : Code m} (h : ShellableRank K r) :
    ∃ f ∈ K, f.card = r := by
  induction h with
  | simplex s => exact ⟨s, (show s ⊆ s from le_refl _), rfl⟩
  | @attach K s r hK hs hI ihK ihI =>
    obtain ⟨f, hf, hfc⟩ := ihK
    exact ⟨f, Or.inl hf, hfc⟩

theorem sr_notmem {m r : ℕ} {K : Code m} {s : Finset (Fin m)} (hs : s.card = r + 1)
    (hI : ShellableRank (K ∩ simplex s) r) : s ∉ K := by
  intro hsK
  have := sr_card_le hI s ⟨hsK, (show s ⊆ s from le_refl _)⟩
  omega

def dl {m : ℕ} (s : Finset (Fin m)) : Ch m := fun t => if t = s then 1 else 0

theorem sdiff_single {m : ℕ} {s t : Finset (Fin m)} (h1 : t ⊆ s) (h2 : t.card + 1 = s.card) :
    ∃ i ∈ s, t = s.erase i := by
  have hc : (s \ t).card = 1 := by rw [Finset.card_sdiff_of_subset h1]; omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
  have his : i ∈ s \ t := by rw [hi]; simp
  refine ⟨i, (Finset.mem_sdiff.mp his).1, ?_⟩
  ext x
  simp only [Finset.mem_erase]
  constructor
  · intro hx
    refine ⟨?_, h1 hx⟩
    rintro rfl; exact (Finset.mem_sdiff.mp his).2 hx
  · rintro ⟨hxi, hxs⟩
    by_contra hxt
    have : x ∈ s \ t := Finset.mem_sdiff.mpr ⟨hxs, hxt⟩
    rw [hi] at this; simp at this; exact hxi this

theorem bd_dl {m : ℕ} (s t : Finset (Fin m)) :
    bd (dl s) t = if (t ⊆ s ∧ t.card + 1 = s.card) then 1 else 0 := by
  by_cases h : t ⊆ s ∧ t.card + 1 = s.card
  · rw [if_pos h]
    obtain ⟨i, his, rfl⟩ := sdiff_single h.1 h.2
    unfold bd
    rw [Finset.sum_eq_single i]
    · simp [dl, Finset.insert_erase his]
    · intro j _ hji
      split_ifs with hj
      · rfl
      · simp only [dl]
        rw [if_neg]
        intro heq
        have : j ∈ s := by rw [← heq]; exact Finset.mem_insert_self _ _
        exact hj (Finset.mem_erase.mpr ⟨hji, this⟩)
    · simp
  · rw [if_neg h]
    unfold bd
    apply Finset.sum_eq_zero
    intro i _
    split_ifs with hi
    · rfl
    · simp only [dl]
      rw [if_neg]
      intro heq
      apply h
      refine ⟨?_, ?_⟩
      · rw [← heq]; exact Finset.subset_insert _ _
      · rw [← heq, Finset.card_insert_of_notMem hi]

theorem zeq (a b : ZMod 2) (h : a + b = 0) : a = b := by
  revert a b; decide

theorem simplex_cycle {m : ℕ} (s : Finset (Fin m)) (e : Ch m)
    (hsupp : ∀ t, e t ≠ 0 → t ⊆ s ∧ t.card + 1 = s.card) (hcyc : bd e = 0) :
    ∃ k : ZMod 2, e = fun t => k * bd (dl s) t := by
  rcases s.eq_empty_or_nonempty with hs | ⟨i0, hi0⟩
  · refine ⟨0, ?_⟩
    funext t
    by_contra hne
    have := (hsupp t (by simpa using hne)).2
    rw [hs] at this; simp at this
  · refine ⟨e (s.erase i0), ?_⟩
    funext t
    rw [bd_dl]
    split_ifs with h
    · obtain ⟨j, hjs, rfl⟩ := sdiff_single h.1 h.2
      rw [mul_one]
      by_cases hji : j = i0
      · rw [hji]
      · have hc := congrFun hcyc ((s.erase j).erase i0)
        simp only [bd, Pi.zero_apply] at hc
        rw [Finset.sum_eq_add j i0 hji] at hc
        · have h1 : j ∉ (s.erase j).erase i0 := by simp
          have h2 : i0 ∉ (s.erase j).erase i0 := by simp
          rw [if_neg h1, if_neg h2] at hc
          have e1 : insert j ((s.erase j).erase i0) = s.erase i0 := by
            ext x; simp only [Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro (rfl | ⟨h1, h2, h3⟩)
              · exact ⟨hji, hjs⟩
              · exact ⟨h1, h3⟩
            · rintro ⟨h1, h3⟩
              by_cases hxj : x = j
              · exact Or.inl hxj
              · exact Or.inr ⟨h1, hxj, h3⟩
          have e2 : insert i0 ((s.erase j).erase i0) = s.erase j := by
            rw [Finset.insert_erase]
            exact Finset.mem_erase.mpr ⟨fun h => hji h.symm, hi0⟩
          rw [e1, e2] at hc
          exact (zeq _ _ hc).symm
        · intro c _ hc2
          split_ifs with hcu
          · rfl
          · by_contra hne
            have := (hsupp _ hne).1 (Finset.mem_insert_self c _)
            apply hcu
            simp only [Finset.mem_erase]
            exact ⟨hc2.2, hc2.1, this⟩
        · intro h; simp at h
        · intro h; simp at h
    · rw [mul_zero]
      by_contra hne
      exact h (hsupp t hne)


theorem bd_supp {m r : ℕ} {K : Code m} (hdown : ∀ t ∈ K, ∀ u, u ⊆ t → u ∈ K) (c : Ch m)
    (hc : ∀ t, c t ≠ 0 → t ∈ K ∧ t.card = r) : ∀ t, bd c t ≠ 0 → t ∈ K ∧ t.card + 1 = r := by
  intro t ht
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  split_ifs at hi with hit
  · exact absurd rfl hi
  · obtain ⟨h1, h2⟩ := hc _ hi
    exact ⟨hdown _ h1 t (Finset.subset_insert _ _), by rw [← h2, Finset.card_insert_of_notMem hit]⟩

theorem add_ne_zero' {x y : ZMod 2} (h : x + y ≠ 0) : x ≠ 0 ∨ y ≠ 0 := by
  by_cases hx : x = 0
  · right; intro hy; rw [hx, hy] at h; simp at h
  · exact Or.inl hx

theorem sr_H {m r : ℕ} {K : Code m} (h : ShellableRank K r) :
    ∀ z : Ch m, (∀ t, z t ≠ 0 → t ∈ K ∧ t.card + 1 = r) → bd z = 0 →
      ∃ c : Ch m, (∀ t, c t ≠ 0 → t ∈ K ∧ t.card = r) ∧ bd c = z := by
  induction h with
  | simplex s =>
    intro z hz hcyc
    obtain ⟨k, hk⟩ := simplex_cycle s z (fun t ht => hz t ht) hcyc
    refine ⟨fun t => k * dl s t, ?_, ?_⟩
    · intro t ht
      simp only [dl] at ht
      split_ifs at ht with hts
      · subst hts; exact ⟨(show t ⊆ t from le_refl _), rfl⟩
      · simp at ht
    · rw [bd_smul, hk]
  | @attach K s r hK hs hI ihK ihI =>
    intro z hz hcyc
    have hdK := sr_down hK
    have hdS : ∀ t ∈ simplex s, ∀ u, u ⊆ t → u ∈ simplex s :=
      fun t ht u hu => (show u ⊆ s from hu.trans ht)
    let a : Ch m := fun t => if t ∈ K then z t else 0
    let b : Ch m := fun t => if t ∈ K then 0 else z t
    have hzab : ∀ t, z t = a t + b t := by
      intro t; simp only [a, b]; split_ifs <;> simp
    have hasupp : ∀ t, a t ≠ 0 → t ∈ K ∧ t.card = r := by
      intro t ht; simp only [a] at ht; split_ifs at ht with h1
      · exact ⟨h1, by have := (hz t ht).2; omega⟩
      · exact absurd rfl ht
    have hbsupp : ∀ t, b t ≠ 0 → t ∈ simplex s ∧ t.card = r := by
      intro t ht; simp only [b] at ht; split_ifs at ht with h1
      · exact absurd rfl ht
      · obtain ⟨h2, h3⟩ := hz t ht
        rcases h2 with h2 | h2
        · exact absurd h2 h1
        · exact ⟨h2, by omega⟩
    have hzab' : z = a + b := funext hzab
    have hbdab : ∀ t, bd b t = bd a t := by
      intro t
      have := congrFun (bd_add a b) t
      rw [← hzab', hcyc] at this
      simp only [Pi.zero_apply, Pi.add_apply] at this
      exact (zeq _ _ this.symm).symm
    have hbdsupp : ∀ t, bd b t ≠ 0 → t ∈ K ∩ simplex s ∧ t.card + 1 = r := by
      intro t ht
      obtain ⟨h1, h2⟩ := bd_supp hdS b hbsupp t ht
      rw [hbdab] at ht
      obtain ⟨h3, _⟩ := bd_supp hdK a hasupp t ht
      exact ⟨⟨h3, h1⟩, h2⟩
    obtain ⟨d, hdsupp, hdd⟩ := ihI (bd b) hbdsupp (bd_bd b)
    let e : Ch m := b + d
    have hesupp : ∀ t, e t ≠ 0 → t ⊆ s ∧ t.card + 1 = s.card := by
      intro t ht
      rcases add_ne_zero' ht with h1 | h1
      · obtain ⟨h2, h3⟩ := hbsupp t h1
        exact ⟨h2, by omega⟩
      · obtain ⟨h2, h3⟩ := hdsupp t h1
        exact ⟨h2.2, by omega⟩
    have hecyc : bd e = 0 := by
      funext t
      simp only [e, bd_add, Pi.add_apply, hdd, Pi.zero_apply]
      exact zz _
    obtain ⟨k, hk⟩ := simplex_cycle s e hesupp hecyc
    let g : Ch m := a + d
    have hgsupp : ∀ t, g t ≠ 0 → t ∈ K ∧ t.card + 1 = r + 1 := by
      intro t ht
      rcases add_ne_zero' ht with h1 | h1
      · obtain ⟨h2, h3⟩ := hasupp t h1
        exact ⟨h2, by omega⟩
      · obtain ⟨h2, h3⟩ := hdsupp t h1
        exact ⟨h2.1, by omega⟩
    have hgcyc : bd g = 0 := by
      funext t
      simp only [g, bd_add, Pi.add_apply, hdd, Pi.zero_apply, hbdab]
      exact zz _
    obtain ⟨c0, hc0supp, hc0⟩ := ihK g hgsupp hgcyc
    refine ⟨c0 + fun t => k * dl s t, ?_, ?_⟩
    · intro t ht
      rcases add_ne_zero' ht with h1 | h1
      · obtain ⟨h2, h3⟩ := hc0supp t h1
        exact ⟨Or.inl h2, h3⟩
      · simp only [dl] at h1
        split_ifs at h1 with hts
        · subst hts; exact ⟨Or.inr (show t ⊆ t from le_refl _), hs⟩
        · simp at h1
    · funext t
      rw [bd_add, bd_smul, hc0]
      have hkt := congrFun hk t
      simp only [Pi.add_apply, g, e] at hkt ⊢
      rw [← hkt, hzab t]
      linear_combination zz (d t)


theorem collapse_step {m r : ℕ} {K : Code m} {s : Finset (Fin m)}
    (hK : ShellableRank K (r+1)) (hs : s.card = r + 1) (hI : ShellableRank (K ∩ simplex s) r)
    (hJ : ∃ i ∈ s, s.erase i ∉ K) :
    MindUploadOpen.AlexanderUnion.ElementaryCollapse (K ∪ simplex s) K := by
  have hsK : s ∉ K := sr_notmem hs hI
  have hdK := sr_down hK
  have hdK' := sr_down (ShellableRank.attach hK hs hI)
  let J : Finset (Fin m) := s.filter (fun i => s.erase i ∈ K)
  have hJsub : J ⊆ s := Finset.filter_subset _ _
  have hJs : J ≠ s := by
    obtain ⟨i, his, hi⟩ := hJ
    intro heq
    have : i ∈ J := by rw [heq]; exact his
    exact hi (Finset.mem_filter.mp this).2
  have hJK : J ∉ K := by
    intro hJK
    obtain ⟨f, ⟨hfK, hfs⟩, hJf, hfc⟩ := sr_ext hI J ⟨hJK, hJsub⟩
    obtain ⟨i, his, rfl⟩ := sdiff_single (show f ⊆ s from hfs) (by omega)
    have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨his, hfK⟩
    have := hJf hiJ
    simp at this
  have key : ∀ t, t ⊆ s → ¬ J ⊆ t → t ∈ K := by
    intro t hts hJt
    obtain ⟨i, hiJ, hit⟩ := Finset.not_subset.mp hJt
    have hi := Finset.mem_filter.mp hiJ
    refine hdK _ hi.2 t ?_
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun h => hit (h ▸ hx), hts hx⟩
  have hfacet : MindUploadOpen.AlexanderUnion.Facet (K ∪ simplex s) s := by
    refine ⟨Or.inr (show s ⊆ s from le_refl _), ?_⟩
    intro t ht hst
    rcases ht with ht | ht
    · exact absurd (hdK t ht s hst) hsK
    · exact le_antisymm (show t ⊆ s from ht) hst
  refine ⟨fun t ht u hu => hdK' t ht u hu, J, ⟨Or.inr hJsub, ?_, ⟨s, ⟨hfacet, hJsub⟩, ?_⟩⟩, ?_⟩
  · intro hF
    exact hJs (hF.2 s (Or.inr (show s ⊆ s from le_refl _)) hJsub).symm
  · rintro t ⟨htF, hJt⟩
    have htK : t ∉ K := fun h => hJK (hdK t h J hJt)
    have hts : t ⊆ s := by
      rcases htF.1 with h | h
      · exact absurd h htK
      · exact h
    exact (htF.2 s (Or.inr (show s ⊆ s from le_refl _)) hts).symm
  · ext t
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro ht
      exact ⟨Or.inl ht, fun hJt => hJK (hdK t ht J hJt)⟩
    · rintro ⟨ht, hJt⟩
      rcases ht with ht | ht
      · exact ht
      · exact key t ht hJt

theorem collapsible_simplex {m : ℕ} (s : Finset (Fin m)) (hs : s ≠ ∅) :
    MindUploadOpen.AlexanderUnion.Collapsible (simplex s) := by
  apply Relation.ReflTransGen.single
  have hfacet : MindUploadOpen.AlexanderUnion.Facet (simplex s) s :=
    ⟨(show s ⊆ s from le_refl _), fun t ht hst => le_antisymm (show t ⊆ s from ht) hst⟩
  refine ⟨fun t ht u hu => (show u ⊆ s from hu.trans ht), ∅, ⟨(show ∅ ⊆ s from Finset.empty_subset _), ?_, ⟨s, ⟨hfacet, Finset.empty_subset _⟩, ?_⟩⟩, ?_⟩
  · intro hF
    exact hs (hF.2 s (show s ⊆ s from le_refl _) (Finset.empty_subset _))
  · rintro t ⟨htF, _⟩
    exact (htF.2 s (show s ⊆ s from le_refl _) htF.1).symm
  · ext t
    simp only [Set.mem_ofPred_eq, Finset.empty_subset, not_true_eq_false, and_false]
    simp


theorem cast_ne_nat {n : ℕ} (i j : Fin n) : Fin.castAdd n i ≠ Fin.natAdd n j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  have := i.isLt
  omega

theorem mem_pf_cast {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    Fin.castAdd n i ∈ polarFacet s ↔ i ∈ s := by
  simp only [polarFacet, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨j, hj, hji⟩ | ⟨j, hj, hji⟩)
    · have : j = i := Fin.ext (by simpa using congrArg Fin.val hji)
      exact this ▸ hj
    · exact absurd hji.symm (cast_ne_nat i j)
  · intro h; exact Or.inl ⟨i, h, rfl⟩

theorem mem_pf_nat {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    Fin.natAdd n i ∈ polarFacet s ↔ i ∉ s := by
  simp only [polarFacet, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨j, hj, hji⟩ | ⟨j, hj, hji⟩)
    · exact absurd hji (cast_ne_nat j i)
    · have : j = i := Fin.ext (by simpa using congrArg Fin.val hji)
      rw [← this]; exact (Finset.mem_sdiff.mp hj).2
  · intro h; exact Or.inr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

theorem pf_card {n : ℕ} (s : Finset (Fin n)) : (polarFacet s).card = n := by
  unfold polarFacet
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _
      (fun a b h => Fin.ext (by simpa using congrArg Fin.val h)),
    Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using congrArg Fin.val h))]
  · have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ s)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  · rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hb
    exact cast_ne_nat i j hj.symm

theorem pf_inj {n : ℕ} {u v : Finset (Fin n)} (h : polarFacet u = polarFacet v) : u = v := by
  ext i
  rw [← mem_pf_cast u i, ← mem_pf_cast v i, h]

theorem pf_flip {n : ℕ} (x : Ch (n + n)) (hsupp : ∀ t, x t ≠ 0 → ∃ v, t = polarFacet v)
    (hcyc : bd x = 0) (u : Finset (Fin n)) (j : Fin n) (hju : j ∉ u) :
    x (polarFacet (insert j u)) = x (polarFacet u) := by
  let R := (polarFacet u).erase (Fin.natAdd n j)
  have hnatu : Fin.natAdd n j ∈ polarFacet u := (mem_pf_nat u j).mpr hju
  have hcastu : Fin.castAdd n j ∉ polarFacet u := fun h => hju ((mem_pf_cast u j).mp h)
  have hc := congrFun hcyc R
  simp only [bd, Pi.zero_apply] at hc
  rw [Finset.sum_eq_add (Fin.natAdd n j) (Fin.castAdd n j) (fun h => cast_ne_nat j j h.symm)] at hc
  · have h1 : Fin.natAdd n j ∉ R := by simp [R]
    have h2 : Fin.castAdd n j ∉ R := fun h => hcastu (Finset.mem_of_mem_erase h)
    rw [if_neg h1, if_neg h2, Finset.insert_erase hnatu] at hc
    have e2 : insert (Fin.castAdd n j) R = polarFacet (insert j u) := by
      ext y
      induction y using Fin.addCases with
      | left i =>
        rw [mem_pf_cast, Finset.mem_insert, Finset.mem_erase, mem_pf_cast, Finset.mem_insert]
        constructor
        · rintro (h | ⟨_, h⟩)
          · exact Or.inl (Fin.ext (by simpa using congrArg Fin.val h))
          · exact Or.inr h
        · rintro (h | h)
          · exact Or.inl (h ▸ rfl)
          · exact Or.inr ⟨cast_ne_nat i j, h⟩
      | right i =>
        rw [mem_pf_nat, Finset.mem_insert, Finset.mem_erase, mem_pf_nat, Finset.mem_insert]
        constructor
        · rintro (h | ⟨h1, h2⟩)
          · exact absurd h.symm (cast_ne_nat j i)
          · rintro (h | h)
            · exact h1 (h ▸ rfl)
            · exact h2 h
        · intro h
          refine Or.inr ⟨?_, fun h' => h (Or.inr h')⟩
          intro h'
          apply h; left
          exact Fin.ext (by have := congrArg Fin.val h'; simp at this; omega)
    rw [e2] at hc
    exact (zeq _ _ hc).symm
  · intro k _ hk
    split_ifs with hkR
    · rfl
    · by_contra hne
      obtain ⟨v, hv⟩ := hsupp _ hne
      by_cases hjv : j ∈ v
      · have : Fin.castAdd n j ∈ insert k R := by rw [hv]; exact (mem_pf_cast v j).mpr hjv
        rcases Finset.mem_insert.mp this with h | h
        · exact hk.2 h.symm
        · exact hcastu (Finset.mem_of_mem_erase h)
      · have : Fin.natAdd n j ∈ insert k R := by rw [hv]; exact (mem_pf_nat v j).mpr hjv
        rcases Finset.mem_insert.mp this with h | h
        · exact hk.1 h.symm
        · simp [R] at h
  · intro h; simp at h
  · intro h; simp at h


theorem top_cycle {n : ℕ} (C : Code n) (x : Ch (n + n))
    (hsupp : ∀ t, x t ≠ 0 → ∃ v ∈ C, t = polarFacet v) (hcyc : bd x = 0)
    (t0 : Finset (Fin (n+n))) (ht0 : x t0 ≠ 0) : C = Set.univ := by
  have hsupp' : ∀ t, x t ≠ 0 → ∃ v, t = polarFacet v := fun t ht => by
    obtain ⟨v, _, hv⟩ := hsupp t ht; exact ⟨v, hv⟩
  have hconst : ∀ u : Finset (Fin n), x (polarFacet u) = x (polarFacet ∅) := by
    intro u
    induction u using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [pf_flip x hsupp' hcyc s a ha, ih]
  obtain ⟨v0, _, rfl⟩ := hsupp t0 ht0
  apply Set.eq_univ_of_forall
  intro u
  have : x (polarFacet u) ≠ 0 := by rw [hconst u, ← hconst v0]; exact ht0
  obtain ⟨v, hv, he⟩ := hsupp _ this
  rw [pf_inj he]; exact hv

theorem main_ind {n r : ℕ} (C : Code n) {K : Code (n+n)} (h : ShellableRank K r) :
    K ⊆ polarComplex C → r = n → 0 < n →
      C = Set.univ ∨ MindUploadOpen.AlexanderUnion.Collapsible K := by
  induction h with
  | simplex s =>
    intro _ hr hn
    right
    apply collapsible_simplex
    intro hs; rw [hs] at hr; simp at hr; omega
  | @attach K s r hK hs hI ihK ihI =>
    intro hsub hr hn
    by_cases hJ : ∃ i ∈ s, s.erase i ∉ K
    · have hstep := collapse_step hK hs hI hJ
      rcases ihK (fun t ht => hsub (Or.inl ht)) hr hn with hC | hcol
      · exact Or.inl hC
      · exact Or.inr (Relation.ReflTransGen.head hstep hcol)
    · left
      have hJ' : ∀ i ∈ s, s.erase i ∈ K := fun i his => by_contra fun h => hJ ⟨i, his, h⟩
      have hsK := sr_notmem hs hI
      have hzsupp : ∀ t, bd (dl s) t ≠ 0 → t ∈ K ∧ t.card + 1 = r + 1 := by
        intro t ht
        rw [bd_dl] at ht
        split_ifs at ht with h1
        · obtain ⟨i, his, rfl⟩ := sdiff_single h1.1 h1.2
          exact ⟨hJ' i his, by have := h1.2; omega⟩
        · exact absurd rfl ht
      obtain ⟨c0, hc0supp, hc0⟩ := sr_H hK (bd (dl s)) hzsupp (bd_bd _)
      let x : Ch (n+n) := c0 + dl s
      have hxcyc : bd x = 0 := by
        funext t; simp only [x, bd_add, Pi.add_apply, hc0, Pi.zero_apply]; exact zz _
      have hc0s : c0 s = 0 := by
        by_contra hne; exact hsK (hc0supp s hne).1
      have hxs : x s ≠ 0 := by simp [x, hc0s, dl]
      refine top_cycle C x ?_ hxcyc s hxs
      intro t ht
      have hmem : t ∈ K ∪ simplex s ∧ t.card = r + 1 := by
        rcases add_ne_zero' ht with h1 | h1
        · obtain ⟨h2, h3⟩ := hc0supp t h1; exact ⟨Or.inl h2, h3⟩
        · simp only [dl] at h1
          split_ifs at h1 with hts
          · subst hts; exact ⟨Or.inr (show t ⊆ t from le_refl _), hs⟩
          · simp at h1
      obtain ⟨v, hv, htv⟩ := hsub hmem.1
      refine ⟨v, hv, Finset.eq_of_subset_of_card_le htv ?_⟩
      rw [pf_card, hmem.2, hr]

end PolarAuxT04

theorem solution
    (n : ℕ) (C : Code n) (hC : PolarShellable C) :
    C = Set.univ ∨ MindUploadOpen.AlexanderUnion.Collapsible (polarComplex C) := by
  have hempty : C = ∅ → MindUploadOpen.AlexanderUnion.Collapsible (polarComplex C) := by
    intro hCe
    have : polarComplex C = ∅ := by
      ext t; simp [polarComplex, hCe]
    rw [this]; exact Relation.ReflTransGen.refl
  rcases hC with hCe | ⟨R, hR⟩
  · exact Or.inr (hempty hCe)
  · rcases Set.eq_empty_or_nonempty C with hCe | ⟨u0, hu0⟩
    · exact Or.inr (hempty hCe)
    · rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        left
        apply Set.eq_univ_of_forall
        intro u
        have h1 : u = u0 := by
          have : ∀ w : Finset (Fin 0), w = ∅ :=
            fun w => Finset.eq_empty_of_forall_notMem (fun x => Fin.elim0 x)
          rw [this u, this u0]
        rw [h1]; exact hu0
      · have hRn : R = n := by
          have h1 := PolarAuxT04.sr_card_le hR (polarFacet u0)
            (show polarFacet u0 ∈ polarComplex C from ⟨u0, hu0, Finset.Subset.refl _⟩)
          rw [PolarAuxT04.pf_card] at h1
          obtain ⟨f, ⟨v, _, hfv⟩, hfc⟩ := PolarAuxT04.sr_ne hR
          have := Finset.card_le_card hfv
          rw [PolarAuxT04.pf_card] at this
          omega
        exact PolarAuxT04.main_ind C hR (fun t ht => ht) hRn hn
