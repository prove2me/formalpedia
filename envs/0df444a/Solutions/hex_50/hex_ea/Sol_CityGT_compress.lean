-- Prove2me | solution 1 for CityGT.compress
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-01T12:17:03.227308+00:00
-- url     : https://prove2.me/submissions/64dcb88e-6f9c-4227-bb80-40edc9123b49

import Definitions.hex_87.hex_17.Def_CityGT

-- ===== Compress =====

namespace CityGT

open Finset

section greedy

variable {Y : Type} [LinearOrder Y]

lemma greedy (Qs : Y → Finset Y) (q : ℕ) (hQ : ∀ y, (Qs y).card ≤ q) :
    ∀ I : Finset Y, ∃ G ⊆ I, I.card ≤ (q + 1) * G.card ∧
      ∀ y ∈ G, ∀ y' ∈ Qs y, y' ∈ G → y' ≤ y := by
  intro I
  induction I using Finset.strongInduction with
  | H I ih =>
    rcases I.eq_empty_or_nonempty with h | hne
    · exact ⟨∅, by simp, by simp [h], by simp⟩
    set y1 := I.min' hne with hy1
    have hy1I : y1 ∈ I := I.min'_mem hne
    set I' := I \ insert y1 (Qs y1) with hI'
    have hsub : I' ⊂ I := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun h => ?_⟩
      have : y1 ∈ I' := h ▸ hy1I
      simp [I'] at this
    obtain ⟨G', hG'I, hcard, hprop⟩ := ih I' hsub
    have hy1G' : y1 ∉ G' := fun h => by
      have := hG'I h; simp [I'] at this
    refine ⟨insert y1 G', ?_, ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hy1I
      · exact (Finset.mem_sdiff.mp (hG'I hz)).1
    · rw [Finset.card_insert_of_notMem hy1G']
      have h1 : I.card ≤ I'.card + (insert y1 (Qs y1)).card := by
        have : I.card - (insert y1 (Qs y1)).card ≤ I'.card := Finset.le_card_sdiff _ _
        omega
      have h2 : (insert y1 (Qs y1)).card ≤ q + 1 :=
        (Finset.card_insert_le _ _).trans (by have := hQ y1; omega)
      nlinarith
    · intro y hy y' hy' hy'G
      rcases Finset.mem_insert.mp hy with rfl | hy
      · rcases Finset.mem_insert.mp hy'G with rfl | hy'G
        · exact le_rfl
        · have := hG'I hy'G
          simp [I', hy'] at this
      · rcases Finset.mem_insert.mp hy'G with rfl | hy'G
        · exact I.min'_le _ (Finset.mem_sdiff.mp (hG'I hy)).1
        · exact hprop y hy y' hy' hy'G

end greedy

variable {X : Type} [Fintype X] [DecidableEq X]

lemma run_agree {α : Type} (π π' : X → X) (Pr Pr' : X → Prop)
    (key : ∀ x, Pr x → Pr' x → π x = π' x) :
    ∀ c : OComp X α, (∀ x ∈ c.queries π, Pr x) → (∀ x ∈ c.queries π', Pr' x) →
      c.eval π = c.eval π'
  | .ret _, _, _ => rfl
  | .query x k, h, h' => by
    simp only [OComp.queries, List.mem_cons, forall_eq_or_imp] at h h'
    have hx : π x = π' x := key x h.1 h'.1
    simp only [OComp.eval]
    rw [← hx] at h' ⊢
    exact run_agree π π' Pr Pr' key (k (π x)) h.2 h'.2

/-- The decoding lemma. -/
lemma decode [LinearOrder X] {a : ℕ} (A : Inverter X a) (s : Fin (2 ^ a)) (G : Finset X)
    (π π' : Equiv.Perm X)
    (hI : G ⊆ inverted A s π) (hI' : G ⊆ inverted A s π')
    (hP : ∀ y ∈ G, ∀ x ∈ (A s y).queries π, π x ∈ G → π x ≤ y)
    (hP' : ∀ y ∈ G, ∀ x ∈ (A s y).queries π', π' x ∈ G → π' x ≤ y)
    (hout : ∀ y ∉ G, π.symm y = π'.symm y) : π = π' := by
  have hall : ∀ y, y ∈ G → π.symm y = π'.symm y := by
    intro y
    induction y using WellFoundedLT.induction with
    | ind y ih =>
      intro hyG
      have key : ∀ x, (π x ∈ G → π x ≤ y) → (π' x ∈ G → π' x ≤ y) → π x = π' x := by
        intro x h1 h2
        have aux : π.symm (π x) = π'.symm (π x) → π x = π' x := by
          intro hu
          have hx : π'.symm (π x) = x := by rw [← hu]; simp
          calc π x = π' (π'.symm (π x)) := by simp
            _ = π' x := by rw [hx]
        have aux' : π.symm (π' x) = π'.symm (π' x) → π x = π' x := by
          intro hu
          have hx : π.symm (π' x) = x := by rw [hu]; simp
          calc π x = π (π.symm (π' x)) := by rw [hx]
            _ = π' x := by simp
        by_cases hu : π x ∈ G
        · rcases lt_or_eq_of_le (h1 hu) with hlt | heq
          · exact aux (ih _ hlt hu)
          · by_cases hu' : π' x ∈ G
            · rcases lt_or_eq_of_le (h2 hu') with hlt' | heq'
              · exact aux' (ih _ hlt' hu')
              · rw [heq, heq']
            · exact aux' (hout _ hu')
        · exact aux (hout _ hu)
      have heval := run_agree π π' (fun x => π x ∈ G → π x ≤ y) (fun x => π' x ∈ G → π' x ≤ y)
        key (A s y) (hP y hyG) (hP' y hyG)
      have e1 := hI hyG
      have e2 := hI' hyG
      simp only [inverted, mem_filter, mem_univ, true_and] at e1 e2
      rw [← e1, ← e2]
      exact heval
  have : π.symm = π'.symm := by
    ext y
    by_cases hy : y ∈ G
    · rw [hall y hy]
    · rw [hout y hy]
  have := congrArg Equiv.symm this
  simpa using this

end CityGT

-- ===== Count =====

namespace CityGT

open Finset

variable {X : Type} [Fintype X] [DecidableEq X]

lemma card_event_le {a q : ℕ} (A : Inverter X a)
    (hA : ∀ s y, (A s y).QueryBounded q) (adv : Equiv.Perm X → Fin (2 ^ a)) (m g : ℕ)
    (hg : g * (q + 1) ≤ m) :
    (univ.filter fun π : Equiv.Perm X => m ≤ (inverted A (adv π) π).card).card ≤
      2 ^ a * ((Fintype.card X).choose g * (Fintype.card X).descFactorial (Fintype.card X - g)) := by
  classical
  letI : LinearOrder X := LinearOrder.lift' (Fintype.equivFin X) (Fintype.equivFin X).injective
  set E : Equiv.Perm X → Prop := fun π => m ≤ (inverted A (adv π) π).card with hE
  -- existence of a good set
  have hex : ∀ π, E π → ∃ G : Finset X, G ⊆ inverted A (adv π) π ∧ G.card = g ∧
      ∀ y ∈ G, ∀ x ∈ (A (adv π) y).queries π, π x ∈ G → π x ≤ y := by
    intro π hπ
    let Qs : X → Finset X := fun y => ((A (adv π) y).queries π).toFinset.image π
    have hQ : ∀ y, (Qs y).card ≤ q := fun y =>
      (card_image_le).trans ((List.toFinset_card_le _).trans (hA _ _ π))
    obtain ⟨G0, hG0I, hcard, hprop⟩ := greedy Qs q hQ (inverted A (adv π) π)
    have hgG0 : g ≤ G0.card := by
      have : g * (q + 1) ≤ (q + 1) * G0.card := hg.trans (hπ.trans hcard)
      rw [mul_comm] at this
      exact Nat.le_of_mul_le_mul_left this (Nat.succ_pos q)
    obtain ⟨G, hGG0, hGc⟩ := Finset.exists_subset_card_eq hgG0
    refine ⟨G, hGG0.trans hG0I, hGc, ?_⟩
    intro y hy x hx hxG
    exact hprop y (hGG0 hy) (π x) (Finset.mem_image.mpr ⟨x, List.mem_toFinset.mpr hx, rfl⟩) (hGG0 hxG)
  let Gf : Equiv.Perm X → Finset X := fun π => if h : E π then Classical.choose (hex π h) else ∅
  have hGf : ∀ π (h : E π), Gf π ⊆ inverted A (adv π) π ∧ (Gf π).card = g ∧
      ∀ y ∈ Gf π, ∀ x ∈ (A (adv π) y).queries π, π x ∈ Gf π → π x ≤ y := by
    intro π h
    simp only [Gf, dif_pos h]
    exact Classical.choose_spec (hex π h)
  set T := (univ : Finset (Fin (2 ^ a))) ×ˢ (univ : Finset X).powersetCard g
  have hmaps : ∀ π ∈ univ.filter E, (adv π, Gf π) ∈ T := by
    intro π hπ
    have h := (mem_filter.mp hπ).2
    simp [T, mem_powersetCard, (hGf π h).2.1]
  rw [card_eq_sum_card_fiberwise hmaps]
  set D := (Fintype.card X).descFactorial (Fintype.card X - g)
  have hfiber : ∀ b ∈ T, ((univ.filter E).filter fun π => (adv π, Gf π) = b).card ≤ D := by
    rintro ⟨s, G⟩ hb
    have hGc : G.card = g := (mem_powersetCard.mp (mem_product.mp hb).2).2
    let f : Equiv.Perm X → ({y // y ∉ G} ↪ X) := fun π =>
      ⟨fun y => π.symm y.1, fun y y' h => Subtype.ext (π.symm.injective h)⟩
    calc _ ≤ (univ : Finset ({y // y ∉ G} ↪ X)).card := by
          apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
          intro π hπ π' hπ' hff
          simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq,
            Prod.mk.injEq] at hπ hπ'
          obtain ⟨hEπ, hs, hG⟩ := hπ
          obtain ⟨hEπ', hs', hG'⟩ := hπ'
          have h1 := hGf π hEπ
          have h2 := hGf π' hEπ'
          rw [hs, hG] at h1
          rw [hs', hG'] at h2
          apply decode A s G π π' h1.1 h2.1 h1.2.2 h2.2.2
          intro y hy
          exact DFunLike.congr_fun hff ⟨y, hy⟩
      _ = D := by
          rw [card_univ, Fintype.card_embedding_eq]
          congr 1
          rw [Fintype.card_subtype_compl, Fintype.card_coe, hGc]
  calc ∑ b ∈ T, ((univ.filter E).filter fun π => (adv π, Gf π) = b).card
      ≤ ∑ _b ∈ T, D := sum_le_sum hfiber
    _ = 2 ^ a * ((Fintype.card X).choose g * D) := by
        rw [sum_const, smul_eq_mul]
        simp [T, card_product, card_powersetCard]
        ring

lemma probPerm_eq (E : Equiv.Perm X → Prop) [DecidablePred E] :
    probPerm E = ((univ.filter E).card : ℝ) / (Fintype.card (Equiv.Perm X) : ℝ) := by
  unfold probPerm
  congr 3
  ext x; simp

theorem compress' {a q : ℕ} (A : Inverter X a)
    (hA : ∀ s y, (A s y).QueryBounded q) (adv : Equiv.Perm X → Fin (2 ^ a)) (m g : ℕ)
    (hg : g * (q + 1) ≤ m) :
    probPerm (fun π => m ≤ (inverted A (adv π) π).card) ≤
      2 ^ a * ((Fintype.card X).choose g : ℝ) / (g.factorial : ℝ) := by
  have h := card_event_le A hA adv m g hg
  rw [probPerm_eq, Fintype.card_perm]
  set N := Fintype.card X
  have hNf : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast N.factorial_pos
  have hgf : (0 : ℝ) < (g.factorial : ℝ) := by exact_mod_cast g.factorial_pos
  rw [div_le_div_iff₀ hNf hgf]
  rcases le_or_gt g N with hgN | hgN
  · have hfd : g.factorial * N.descFactorial (N - g) = N.factorial := by
      have := Nat.factorial_mul_descFactorial (Nat.sub_le N g)
      rwa [Nat.sub_sub_self hgN] at this
    have h' : ((univ.filter fun π : Equiv.Perm X => m ≤ (inverted A (adv π) π).card).card : ℝ) ≤
        2 ^ a * ((N.choose g : ℝ) * (N.descFactorial (N - g) : ℝ)) := by exact_mod_cast h
    have hfd' : (g.factorial : ℝ) * (N.descFactorial (N - g) : ℝ) = N.factorial := by
      exact_mod_cast hfd
    calc _ ≤ 2 ^ a * ((N.choose g : ℝ) * (N.descFactorial (N - g) : ℝ)) * g.factorial :=
          mul_le_mul_of_nonneg_right h' hgf.le
      _ = 2 ^ a * (N.choose g : ℝ) * N.factorial := by rw [← hfd']; ring
  · have : N.choose g = 0 := Nat.choose_eq_zero_of_lt hgN
    rw [this, Nat.zero_mul, mul_zero] at h
    have h0 := Nat.le_zero.mp h
    rw [h0]; simp only [Nat.cast_zero, zero_mul]; positivity

end CityGT

-- ===== OneWay =====

namespace CityGT

open Finset

lemma choose_div_fact_le (N g : ℕ) (hN : 16 * N ≤ g ^ 2) :
    (N.choose g : ℝ) / (g.factorial : ℝ) ≤ 1 / 2 ^ g := by
  have hgf : (0 : ℝ) < g.factorial := by exact_mod_cast g.factorial_pos
  have hc : (N.choose g : ℝ) ≤ (N : ℝ) ^ g / g.factorial := Nat.choose_le_pow_div g N
  have he : Real.exp 1 ^ 2 ≤ 8 := by
    have := Real.exp_one_lt_d9
    have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    nlinarith
  have hep : 0 < Real.exp 1 := Real.exp_pos 1
  have hfac : ((g : ℝ) / Real.exp 1) ^ g ≤ g.factorial := by
    have := Real.pow_div_factorial_le_exp (x := (g : ℝ)) (by positivity) g
    rw [div_le_iff₀ hgf] at this
    rw [div_pow, div_le_iff₀ (by positivity), ← Real.exp_nat_mul, mul_one, mul_comm]
    exact this
  have key : (2 * (N : ℝ)) ^ g ≤ (g.factorial : ℝ) ^ 2 := by
    have h1 : 2 * (N : ℝ) ≤ ((g : ℝ) / Real.exp 1) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      have : (16 * N : ℝ) ≤ (g : ℝ) ^ 2 := by exact_mod_cast hN
      have hN0 : (0 : ℝ) ≤ N := by positivity
      nlinarith
    calc (2 * (N : ℝ)) ^ g ≤ (((g : ℝ) / Real.exp 1) ^ 2) ^ g :=
          pow_le_pow_left₀ (by positivity) h1 g
      _ = (((g : ℝ) / Real.exp 1) ^ g) ^ 2 := by ring
      _ ≤ (g.factorial : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hfac 2
  calc (N.choose g : ℝ) / g.factorial ≤ ((N : ℝ) ^ g / g.factorial) / g.factorial :=
        div_le_div_of_nonneg_right hc hgf.le
    _ = (N : ℝ) ^ g / (g.factorial : ℝ) ^ 2 := by ring
    _ ≤ 1 / 2 ^ g := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        calc (N : ℝ) ^ g * 2 ^ g = (2 * (N : ℝ)) ^ g := by ring
          _ ≤ _ := key

theorem one_way' {X : Type} [Fintype X] [DecidableEq X] {a q : ℕ} (A : Inverter X a)
    (hA : ∀ s y, (A s y).QueryBounded q) (adv : Equiv.Perm X → Fin (2 ^ a)) (m g : ℕ)
    (hg : g * (q + 1) ≤ m) (hN : 16 * Fintype.card X ≤ g ^ 2) :
    probPerm (fun π => m ≤ (inverted A (adv π) π).card) ≤ (2 : ℝ) ^ a / 2 ^ g := by
  refine (compress' A hA adv m g hg).trans ?_
  have := choose_div_fact_le (Fintype.card X) g hN
  calc (2 : ℝ) ^ a * ((Fintype.card X).choose g : ℝ) / (g.factorial : ℝ)
      = 2 ^ a * (((Fintype.card X).choose g : ℝ) / g.factorial) := by ring
    _ ≤ 2 ^ a * (1 / 2 ^ g) := mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

theorem main' (t : ℕ) (ht : 6 ≤ t) {a q : ℕ} (ha : a ≤ 2 ^ t) (hq : q ≤ 2 ^ t)
    (A : Inverter (Fin (5 * t) → Bool) a) (hA : ∀ s y, (A s y).QueryBounded q)
    (adv : Equiv.Perm (Fin (5 * t) → Bool) → Fin (2 ^ a)) :
    probPerm (fun π => 2 ^ (4 * t) ≤ (inverted A (adv π) π).card) ≤ 1 / 2 ^ (2 ^ t) := by
  set g := 2 ^ (3 * t - 1) with hgdef
  have hg : g * (q + 1) ≤ 2 ^ (4 * t) := by
    have h1 : q + 1 ≤ 2 ^ (t + 1) := by
      have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      rw [pow_succ]; omega
    calc g * (q + 1) ≤ 2 ^ (3 * t - 1) * 2 ^ (t + 1) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (4 * t) := by rw [← pow_add]; congr 1; omega
  have hN : 16 * Fintype.card (Fin (5 * t) → Bool) ≤ g ^ 2 := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hgdef]
    rw [← pow_mul, show 16 = 2 ^ 4 by rfl, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  refine (one_way' A hA adv _ g hg hN).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have h3 : 2 ^ (t + 1) ≤ g := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ]; ring
  omega

end CityGT

open CityGT in
theorem solution {X : Type} [Fintype X] [DecidableEq X] {a q : ℕ} (A : Inverter X a)
    (hA : ∀ s y, (A s y).QueryBounded q) (adv : Equiv.Perm X → Fin (2 ^ a)) (m g : ℕ)
    (hg : g * (q + 1) ≤ m) :
    probPerm (fun π => m ≤ (inverted A (adv π) π).card) ≤
      2 ^ a * ((Fintype.card X).choose g : ℝ) / (g.factorial : ℝ) := by
  exact CityGT.compress' A hA adv m g hg
