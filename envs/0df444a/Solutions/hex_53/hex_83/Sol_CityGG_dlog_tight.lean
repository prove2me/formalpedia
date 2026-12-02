-- Prove2me | solution 1 for CityGG.dlog_tight
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-01T12:17:08.042421+00:00
-- url     : https://prove2.me/submissions/d48e9298-cc28-4c35-95f0-1e951d65c9a0

import Definitions.hex_c5.hex_bc.Def_CityGG

-- ===== Sim =====


namespace CityGG

open Finset

namespace GAlg

variable {α : Type}

lemma read_map {R S : Type} [Sub R] [Inhabited R] [DecidableEq R] [Sub S] [Inhabited S]
    [DecidableEq S] (f : R → S) (l : List R) (hne : l ≠ []) (i : ℕ) :
    read (l.map f) i = f (read l i) := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [read, List.map_cons, List.headD_cons]
  simp only [List.getD_eq_getElem?_getD]
  rw [← List.map_cons, List.getElem?_map]
  rcases ((x :: xs)[i]?) with _ | y <;> rfl

lemma read_mem {R : Type} [Sub R] [Inhabited R] [DecidableEq R] (l : List R) (hne : l ≠ [])
    (i : ℕ) : read l i ∈ l := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [read, List.headD_cons]
  rw [List.getD_eq_getElem?_getD]
  rcases h : (x :: xs)[i]? with _ | y
  · simp
  · simp only [Option.getD_some]; exact List.mem_of_getElem? h

variable {R : Type} [Sub R] [Inhabited R] [DecidableEq R]

/-- Pairs of formally distinct registers compared on the formal path. -/
def badPairs : List R → GAlg α → Finset (Sym2 R)
  | _, out _ => ∅
  | regs, sub i j T => badPairs (regs ++ [read regs i - read regs j]) T
  | regs, eq i j k =>
      (if read regs i = read regs j then ∅ else {s(read regs i, read regs j)}) ∪
        badPairs regs (k (decide (read regs i = read regs j)))

lemma badPairs_card : ∀ (T : GAlg α) (regs : List R) (m e : ℕ), T.Bounded m e →
    (badPairs regs T).card ≤ e
  | out _, _, _, _, _ => by simp [badPairs]
  | sub i j T, regs, m, e, h => badPairs_card T _ (m - 1) e h.2
  | eq i j k, regs, m, e, h => by
    simp only [badPairs]
    refine (card_union_le _ _).trans ?_
    have := badPairs_card (k (decide (read regs i = read regs j))) regs m (e - 1) (h.2 _)
    have h1 : (if read regs i = read regs j then (∅ : Finset (Sym2 R))
        else {s(read regs i, read regs j)}).card ≤ 1 := by split_ifs <;> simp
    have := h.1
    omega

lemma badPairs_offdiag : ∀ (T : GAlg α) (regs : List R) (z : Sym2 R), z ∈ badPairs regs T →
    ∃ a b, a ≠ b ∧ z = s(a, b)
  | out _, _, z, hz => by simp [badPairs] at hz
  | sub i j T, regs, z, hz => badPairs_offdiag T _ z hz
  | eq i j k, regs, z, hz => by
    simp only [badPairs, mem_union] at hz
    rcases hz with hz | hz
    · split_ifs at hz with h
      · simp at hz
      · exact ⟨_, _, h, mem_singleton.mp hz⟩
    · exact badPairs_offdiag _ regs z hz

lemma run_prefix : ∀ (T : GAlg α) (regs : List R), regs <+: (T.run regs).2
  | out _, regs => List.prefix_refl _
  | sub i j T, regs => (List.prefix_append _ _).trans (run_prefix T _)
  | eq i j k, regs => run_prefix (k (decide (read regs i = read regs j))) regs

lemma run_length : ∀ (T : GAlg α) (regs : List R) (m e : ℕ), T.Bounded m e →
    (T.run regs).2.length ≤ regs.length + m
  | out _, regs, m, e, _ => by simp [run]
  | sub i j T, regs, m, e, h => by
    have := run_length T (regs ++ [read regs i - read regs j]) (m - 1) e h.2
    simp only [run, List.length_append, List.length_singleton] at this ⊢
    have := h.1
    omega
  | eq i j k, regs, m, e, h =>
    run_length (k (decide (read regs i = read regs j))) regs m (e - 1) (h.2 _)

lemma badPairs_sub : ∀ (T : GAlg α) (regs : List R), regs ≠ [] →
    badPairs regs T ⊆ ((T.run regs).2.toFinset).sym2
  | out _, regs, _ => by simp [badPairs]
  | sub i j T, regs, hne => badPairs_sub T _ (by simp)
  | eq i j k, regs, hne => by
    intro z hz
    simp only [badPairs, mem_union] at hz
    rcases hz with hz | hz
    · split_ifs at hz with h
      · simp at hz
      · rw [mem_singleton.mp hz, Finset.mk_mem_sym2_iff]
        have hp := run_prefix (k (decide (read regs i = read regs j))) regs
        constructor
        · exact List.mem_toFinset.mpr (hp.subset (read_mem regs hne i))
        · exact List.mem_toFinset.mpr (hp.subset (read_mem regs hne j))
    · exact badPairs_sub (k (decide (read regs i = read regs j))) regs hne hz

end GAlg

variable (p : ℕ) [Fact p.Prime]

open GAlg in
lemma run_agree {α Ω : Type} {k : ℕ} (ev : (Fin k → ZMod p) →+ (Ω → ZMod p)) (ω : Ω) :
    ∀ (T : GAlg α) (regs : List (Fin k → ZMod p)), regs ≠ [] →
      (∀ a b, s(a, b) ∈ badPairs regs T → ev a ω ≠ ev b ω) →
      T.run (regs.map fun c => ev c ω) = ((T.run regs).1, (T.run regs).2.map fun c => ev c ω)
  | .out _, regs, _, _ => rfl
  | .sub i j T, regs, hne, h => by
    simp only [run]
    rw [read_map _ _ hne, read_map _ _ hne]
    have : (regs.map fun c => ev c ω) ++ [ev (read regs i) ω - ev (read regs j) ω] =
        (regs ++ [read regs i - read regs j]).map fun c => ev c ω := by
      simp [map_sub]
    rw [this]
    exact run_agree ev ω T _ (by simp) h
  | .eq i j k, regs, hne, h => by
    simp only [run]
    rw [read_map _ _ hne, read_map _ _ hne]
    have hd : decide (ev (read regs i) ω = ev (read regs j) ω) =
        decide (read regs i = read regs j) := by
      by_cases hab : read regs i = read regs j
      · simp [hab]
      · have := h (read regs i) (read regs j) (by simp [badPairs, hab])
        simp [hab, this]
    rw [hd]
    exact run_agree ev ω (k (decide (read regs i = read regs j))) regs hne (fun a b hab => h a b (by
      simp only [badPairs, mem_union]; exact Or.inr hab))

open GAlg in
theorem sim' {α Ω : Type} [DecidableEq α] [Fintype Ω] {k : ℕ}
    (ev : (Fin k → ZMod p) →+ (Ω → ZMod p)) (init : List (Fin k → ZMod p)) (hinit : init ≠ [])
    (T : GAlg α) (m e : ℕ) (hT : T.Bounded m e) (β : ℕ)
    (hβ : ∀ c : Fin k → ZMod p, c ≠ 0 → (Finset.univ.filter fun ω => ev c ω = 0).card ≤ β) :
    (Finset.univ.filter fun ω =>
      T.run (init.map fun c => ev c ω) ≠
        ((T.run init).1, (T.run init).2.map fun c => ev c ω)).card ≤
      min e ((init.length + m + 1).choose 2) * β := by
  classical
  set B := badPairs init T
  let Zs : Sym2 (Fin k → ZMod p) → Finset Ω := fun z =>
    univ.filter fun ω => ∃ a b, z = s(a, b) ∧ ev a ω = ev b ω
  have hsub : (univ.filter fun ω =>
      T.run (init.map fun c => ev c ω) ≠
        ((T.run init).1, (T.run init).2.map fun c => ev c ω)) ⊆ B.biUnion Zs := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω
    by_contra hc
    apply hω
    apply run_agree p ev ω T init hinit
    intro a b hab heq
    apply hc
    simp only [mem_biUnion]
    exact ⟨_, hab, by simp only [Zs, mem_filter, mem_univ, true_and]; exact ⟨a, b, rfl, heq⟩⟩
  have hZ : ∀ z ∈ B, (Zs z).card ≤ β := by
    intro z hz
    obtain ⟨a, b, hab, rfl⟩ := badPairs_offdiag T init z hz
    refine le_trans (card_le_card ?_) (hβ (a - b) (sub_ne_zero.mpr hab))
    intro ω hω
    simp only [Zs, mem_filter, mem_univ, true_and, Sym2.eq_iff] at hω ⊢
    obtain ⟨a', b', h', he⟩ := hω
    rw [map_sub, Pi.sub_apply, sub_eq_zero]
    rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact he
    · exact he.symm
  have hB : B.card ≤ min e ((init.length + m + 1).choose 2) := by
    refine le_min (badPairs_card T init m e hT) ?_
    calc B.card ≤ (((T.run init).2.toFinset).sym2).card := card_le_card (badPairs_sub T init hinit)
      _ = ((T.run init).2.toFinset.card + 1).choose 2 := card_sym2 _
      _ ≤ (init.length + m + 1).choose 2 := by
          apply Nat.choose_le_choose
          have := List.toFinset_card_le (T.run init).2
          have := run_length T init m e hT
          omega
  calc _ ≤ (B.biUnion Zs).card := card_le_card hsub
    _ ≤ ∑ z ∈ B, (Zs z).card := card_biUnion_le
    _ ≤ ∑ _z ∈ B, β := sum_le_sum hZ
    _ = B.card * β := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hB

end CityGG

-- ===== Count =====


namespace CityGG

open Finset

variable {p : ℕ} [Fact p.Prime]

lemma card_zmod : Fintype.card (ZMod p) = p := ZMod.card p

lemma count1 (a b : ZMod p) (h : ¬ (a = 0 ∧ b = 0)) :
    (univ.filter fun x : ZMod p => a + b * x = 0).card ≤ 1 := by
  rw [card_le_one]
  intro x hx y hy
  simp only [mem_filter, mem_univ, true_and] at hx hy
  by_cases hb : b = 0
  · subst hb; simp at hx; exact absurd ⟨hx, rfl⟩ h
  · have : b * (x - y) = 0 := by linear_combination hx - hy
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 hb
    · exact sub_eq_zero.mp h1

lemma count2_aff (a b c : ZMod p) (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) :
    (univ.filter fun w : ZMod p × ZMod p => a + b * w.1 + c * w.2 = 0).card ≤ p := by
  by_cases hc : c = 0
  · by_cases hb : b = 0
    · subst hb hc
      have ha : a ≠ 0 := fun ha => h ⟨ha, rfl, rfl⟩
      simp [ha]
    · calc _ ≤ (univ : Finset (ZMod p)).card := by
            apply card_le_card_of_injOn (fun w => w.2) (fun _ _ => mem_univ _)
            intro u hu v hv huv
            simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
            simp only at huv
            have : b * (u.1 - v.1) = 0 := by rw [huv] at hu; linear_combination hu - hv
            rcases mul_eq_zero.mp this with h1 | h1
            · exact absurd h1 hb
            · exact Prod.ext (sub_eq_zero.mp h1) huv
        _ = p := by rw [card_univ, card_zmod]
  · calc _ ≤ (univ : Finset (ZMod p)).card := by
          apply card_le_card_of_injOn (fun w => w.1) (fun _ _ => mem_univ _)
          intro u hu v hv huv
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
          simp only at huv
          have : c * (u.2 - v.2) = 0 := by rw [huv] at hu; linear_combination hu - hv
          rcases mul_eq_zero.mp this with h1 | h1
          · exact absurd h1 hc
          · exact Prod.ext huv (sub_eq_zero.mp h1)
      _ = p := by rw [card_univ, card_zmod]

lemma count2_bil (a b c d : ZMod p) (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)) :
    (univ.filter fun w : ZMod p × ZMod p => a + b * w.1 + c * w.2 + d * (w.1 * w.2) = 0).card ≤
      2 * p := by
  set S := univ.filter fun w : ZMod p × ZMod p => a + b * w.1 + c * w.2 + d * (w.1 * w.2) = 0
  have hsplit : S ⊆ S.filter (fun w => c + d * w.1 = 0) ∪ S.filter (fun w => c + d * w.1 ≠ 0) := by
    intro w hw; by_cases h' : c + d * w.1 = 0 <;> simp [h', hw]
  have h2 : (S.filter (fun w => c + d * w.1 ≠ 0)).card ≤ p := by
    calc _ ≤ (univ : Finset (ZMod p)).card := by
          apply card_le_card_of_injOn (fun w => w.1) (fun _ _ => mem_univ _)
          intro u hu v hv huv
          simp only [S, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
          simp only at huv
          have : (c + d * u.1) * (u.2 - v.2) = 0 := by
            rw [huv] at hu ⊢; linear_combination hu.1 - hv.1
          rcases mul_eq_zero.mp this with h1 | h1
          · exact absurd h1 hu.2
          · exact Prod.ext huv (sub_eq_zero.mp h1)
      _ = p := by rw [card_univ, card_zmod]
  have h1 : (S.filter (fun w => c + d * w.1 = 0)).card ≤ p := by
    by_cases hbd : b = 0 ∧ d = 0
    · obtain ⟨rfl, rfl⟩ := hbd
      have : S.filter (fun w => c + 0 * w.1 = 0) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro w hw hc
        simp only [S, mem_filter, mem_univ, true_and] at hw
        simp at hc
        subst hc
        simp at hw
        exact h ⟨hw, rfl, rfl, rfl⟩
      rw [this]; simp
    · calc _ ≤ (univ : Finset (ZMod p)).card := by
            apply card_le_card_of_injOn (fun w => w.2) (fun _ _ => mem_univ _)
            intro u hu v hv huv
            simp only [S, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
            simp only at huv
            have hu' : a + b * u.1 = 0 := by linear_combination hu.1 - u.2 * hu.2
            have hv' : a + b * v.1 = 0 := by linear_combination hv.1 - v.2 * hv.2
            refine Prod.ext ?_ huv
            by_cases hd : d = 0
            · have hb : b ≠ 0 := fun hb => hbd ⟨hb, hd⟩
              have : b * (u.1 - v.1) = 0 := by linear_combination hu' - hv'
              rcases mul_eq_zero.mp this with h1 | h1
              · exact absurd h1 hb
              · exact sub_eq_zero.mp h1
            · have : d * (u.1 - v.1) = 0 := by linear_combination hu.2 - hv.2
              rcases mul_eq_zero.mp this with h1 | h1
              · exact absurd h1 hd
              · exact sub_eq_zero.mp h1
        _ = p := by rw [card_univ, card_zmod]
  calc S.card ≤ _ := card_le_card hsplit
    _ ≤ _ := card_union_le _ _
    _ ≤ p + p := Nat.add_le_add h1 h2
    _ = 2 * p := by ring

lemma count3_aff (a b c d : ZMod p) (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)) :
    (univ.filter fun w : ZMod p × ZMod p × ZMod p =>
      a + b * w.1 + c * w.2.1 + d * w.2.2 = 0).card ≤ p ^ 2 := by
  have hcard : (univ : Finset (ZMod p × ZMod p)).card = p ^ 2 := by
    rw [card_univ, Fintype.card_prod, card_zmod, sq]
  by_cases hd : d ≠ 0
  · rw [← hcard]
    apply card_le_card_of_injOn (fun w => (w.1, w.2.1)) (fun _ _ => mem_univ _)
    intro u hu v hv huv
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Prod.mk.injEq] at hu hv huv
    have : d * (u.2.2 - v.2.2) = 0 := by rw [huv.1, huv.2] at hu; linear_combination hu - hv
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 hd
    · exact Prod.ext huv.1 (Prod.ext huv.2 (sub_eq_zero.mp h1))
  push_neg at hd
  by_cases hc : c ≠ 0
  · rw [← hcard]
    apply card_le_card_of_injOn (fun w => (w.1, w.2.2)) (fun _ _ => mem_univ _)
    intro u hu v hv huv
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Prod.mk.injEq] at hu hv huv
    have : c * (u.2.1 - v.2.1) = 0 := by
      rw [huv.1, huv.2, hd] at hu; rw [hd] at hv; linear_combination hu - hv
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 hc
    · exact Prod.ext huv.1 (Prod.ext (sub_eq_zero.mp h1) huv.2)
  push_neg at hc
  by_cases hb : b ≠ 0
  · rw [← hcard]
    apply card_le_card_of_injOn (fun w => (w.2.1, w.2.2)) (fun _ _ => mem_univ _)
    intro u hu v hv huv
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Prod.mk.injEq] at hu hv huv
    have : b * (u.1 - v.1) = 0 := by
      rw [hd, hc] at hu hv; linear_combination hu - hv
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 hb
    · exact Prod.ext (sub_eq_zero.mp h1) (Prod.ext huv.1 huv.2)
  push_neg at hb
  subst hb hc hd
  have ha : a ≠ 0 := fun ha => h ⟨ha, rfl, rfl, rfl⟩
  simp [ha]

end CityGG

-- ===== Bounds =====


namespace CityGG

open Finset GAlg

variable (p : ℕ) [Fact p.Prime]

lemma prob_eq' {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = ((univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold prob; congr 3; ext; simp

lemma p_pos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos

/-! ### DLOG -/

def evD : (Fin 2 → ZMod p) →+ (ZMod p → ZMod p) where
  toFun c x := c 0 + c 1 * x
  map_zero' := by funext x; simp
  map_add' a b := by funext x; simp; ring

def initD : List (Fin 2 → ZMod p) := [Pi.single 0 1, Pi.single 1 1]

lemma initD_map (x : ZMod p) : (initD p).map (fun c => evD p c x) = [1, x] := by
  simp [initD, evD]

lemma fin2_ne (c : Fin 2 → ZMod p) (hc : c ≠ 0) : ¬ (c 0 = 0 ∧ c 1 = 0) := by
  rintro ⟨h0, h1⟩; apply hc; funext i; fin_cases i <;> simp [h0, h1]

theorem dlog' (T : GAlg (ZMod p)) (m e : ℕ) (hT : T.Bounded m e) :
    dlogSucc p T ≤ ((min e ((m + 3).choose 2) : ℕ) + 1 : ℝ) / p := by
  have hs := sim' p (evD p) (initD p) (by simp [initD]) T m e hT 1 (fun c hc =>
    count1 (c 0) (c 1) (fin2_ne p c hc))
  rw [show (initD p).length = 2 from rfl, mul_one] at hs
  set z := (T.run (initD p)).1
  set Bad := univ.filter fun x : ZMod p => T.run ((initD p).map fun c => evD p c x) ≠
      ((T.run (initD p)).1, (T.run (initD p)).2.map fun c => evD p c x)
  have hsub : (univ.filter fun x : ZMod p => (T.run [1, x]).1 = x) ⊆ Bad ∪ {z} := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    by_cases hb : x ∈ Bad
    · exact mem_union_left _ hb
    · apply mem_union_right
      simp only [Bad, mem_filter, mem_univ, true_and, not_not, initD_map] at hb
      rw [hb] at hx
      simp [← hx, z]
  unfold dlogSucc
  rw [prob_eq', card_zmod]
  apply div_le_div_of_nonneg_right _ (p_pos p).le
  have := (card_le_card hsub).trans (card_union_le _ _)
  have hB : Bad.card ≤ min e ((m + 3).choose 2) := by
    have : 2 + m + 1 = m + 3 := by ring
    rw [this] at hs
    exact hs
  simp only [card_singleton] at this
  exact_mod_cast this.trans (by omega)

theorem main' (T : GAlg (ZMod p)) (m e : ℕ) (hT : T.Bounded m e)
    (hs : 1 / 2 ≤ dlogSucc p T) : p ≤ (m + 3) ^ 2 := by
  have h := hs.trans (dlog' p T m e hT)
  rw [le_div_iff₀ (p_pos p)] at h
  have h2 : ((min e ((m + 3).choose 2) : ℕ) : ℝ) ≤ ((m + 3).choose 2 : ℕ) := by
    exact_mod_cast min_le_right _ _
  have hc : (((m + 3).choose 2 : ℕ) : ℝ) * 2 = ((m + 3) * (m + 2) : ℕ) := by
    rw [Nat.choose_two_right]
    have : 2 ∣ (m + 3) * (m + 3 - 1) := by
      rcases Nat.even_or_odd (m + 3) with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact Dvd.dvd.mul_right ⟨r, by omega⟩ _
      · exact Dvd.dvd.mul_left ⟨r, by omega⟩ _
    rw [Nat.cast_div this (by norm_num)]
    have : m + 3 - 1 = m + 2 := by omega
    rw [this]; push_cast; ring
  have : (p : ℝ) ≤ ((m + 3) ^ 2 : ℕ) := by
    push_cast at hc ⊢
    nlinarith
  exact_mod_cast this

/-! ### CDH -/

def evC : (Fin 3 → ZMod p) →+ (ZMod p × ZMod p → ZMod p) where
  toFun c w := c 0 + c 1 * w.1 + c 2 * w.2
  map_zero' := by funext x; simp
  map_add' a b := by funext x; simp; ring

def initC : List (Fin 3 → ZMod p) := [Pi.single 0 1, Pi.single 1 1, Pi.single 2 1]

lemma initC_map (w : ZMod p × ZMod p) :
    (initC p).map (fun c => evC p c w) = [1, w.1, w.2] := by
  simp [initC, evC]

lemma fin3_ne (c : Fin 3 → ZMod p) (hc : c ≠ 0) : ¬ (c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0) := by
  rintro ⟨h0, h1, h2⟩; apply hc; funext i; fin_cases i <;> simp [h0, h1, h2]

theorem cdh' (T : GAlg ℕ) (m e : ℕ) (hT : T.Bounded m e) :
    cdhSucc p T ≤ ((min e ((m + 4).choose 2) : ℕ) + 2 : ℝ) / p := by
  have hs := sim' p (evC p) (initC p) (by simp [initC]) T m e hT p (fun c hc =>
    count2_aff (c 0) (c 1) (c 2) (fin3_ne p c hc))
  rw [show (initC p).length = 3 from rfl] at hs
  have h34 : 3 + m + 1 = m + 4 := by ring
  rw [h34] at hs
  set fr := T.run (initC p)
  set c := read fr.2 fr.1
  set Bad := univ.filter fun w : ZMod p × ZMod p => T.run ((initC p).map fun c => evC p c w) ≠
      (fr.1, fr.2.map fun c => evC p c w)
  set Good := univ.filter fun w : ZMod p × ZMod p =>
      (-(c 0)) + (-(c 1)) * w.1 + (-(c 2)) * w.2 + 1 * (w.1 * w.2) = 0
  have hfrne : fr.2 ≠ [] := by
    intro h
    have := (run_prefix T (initC p)).length_le
    rw [show fr.2 = (T.run (initC p)).2 from rfl, h] at this
    simp [initC] at this
  have hsub : (univ.filter fun w : ZMod p × ZMod p =>
      read (T.run [1, w.1, w.2]).2 (T.run [1, w.1, w.2]).1 = w.1 * w.2) ⊆ Bad ∪ Good := by
    intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    by_cases hb : w ∈ Bad
    · exact mem_union_left _ hb
    · apply mem_union_right
      simp only [Bad, mem_filter, mem_univ, true_and, not_not, initC_map] at hb
      rw [hb] at hw
      simp only at hw
      rw [read_map _ _ hfrne] at hw
      simp only [Good, mem_filter, mem_univ, true_and]
      change evC p c w = w.1 * w.2 at hw
      simp only [evC, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hw
      linear_combination -hw
  have hG : Good.card ≤ 2 * p := count2_bil _ _ _ _ (by simp)
  have hB : Bad.card ≤ min e ((m + 4).choose 2) * p := by
    refine le_trans (le_of_eq ?_) hs
    rfl
  unfold cdhSucc
  rw [prob_eq', Fintype.card_prod, card_zmod]
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have : ((univ.filter fun w : ZMod p × ZMod p =>
      read (T.run [1, w.1, w.2]).2 (T.run [1, w.1, w.2]).1 = w.1 * w.2).card : ℝ) ≤
      (min e ((m + 4).choose 2) : ℕ) * p + 2 * p := by
    have := hc.trans (Nat.add_le_add hB hG)
    exact_mod_cast this
  have hp := p_pos p
  push_cast
  rw [div_le_div_iff₀ (mul_pos hp hp) hp]
  push_cast at this ⊢
  nlinarith

/-! ### DDH -/

def evR : (Fin 4 → ZMod p) →+ (ZMod p × ZMod p → ZMod p) where
  toFun c w := c 0 + c 1 * w.1 + c 2 * w.2 + c 3 * (w.1 * w.2)
  map_zero' := by funext x; simp
  map_add' a b := by funext x; simp; ring

def evZ : (Fin 4 → ZMod p) →+ (ZMod p × ZMod p × ZMod p → ZMod p) where
  toFun c w := c 0 + c 1 * w.1 + c 2 * w.2.1 + c 3 * w.2.2
  map_zero' := by funext x; simp
  map_add' a b := by funext x; simp; ring

def init4 : List (Fin 4 → ZMod p) :=
  [Pi.single 0 1, Pi.single 1 1, Pi.single 2 1, Pi.single 3 1]

lemma init4_mapR (w : ZMod p × ZMod p) :
    (init4 p).map (fun c => evR p c w) = [1, w.1, w.2, w.1 * w.2] := by
  simp [init4, evR]

lemma init4_mapZ (w : ZMod p × ZMod p × ZMod p) :
    (init4 p).map (fun c => evZ p c w) = [1, w.1, w.2.1, w.2.2] := by
  simp [init4, evZ]

lemma fin4_ne (c : Fin 4 → ZMod p) (hc : c ≠ 0) :
    ¬ (c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 0) := by
  rintro ⟨h0, h1, h2, h3⟩; apply hc; funext i; fin_cases i <;> simp [h0, h1, h2, h3]

/-- an event that agrees with a constant outside a bad set -/
lemma prob_near {Ω : Type} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) [DecidablePred E]
    (Bad : Finset Ω) (b : Prop) [Decidable b] (h : ∀ ω, ω ∉ Bad → (E ω ↔ b)) :
    |prob E - (if b then 1 else 0)| ≤ (Bad.card : ℝ) / Fintype.card Ω := by
  rw [prob_eq']
  have hN : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hle : (univ.filter E).card ≤ Fintype.card Ω := card_le_univ _
  by_cases hb : b
  · rw [if_pos hb]
    have hsub : (univ.filter fun ω => ¬ E ω) ⊆ Bad := by
      intro ω hω; by_contra hc
      simp only [mem_filter, mem_univ, true_and] at hω
      exact hω ((h ω hc).mpr hb)
    have hsum := card_filter_add_card_filter_not (s := (univ : Finset Ω)) E
    rw [card_univ] at hsum
    have h1 := card_le_card hsub
    rw [abs_sub_comm, abs_of_nonneg (by rw [sub_nonneg, div_le_one hN]; exact_mod_cast hle)]
    rw [one_sub_div hN.ne', div_le_div_iff_of_pos_right hN]
    have : (Fintype.card Ω : ℝ) = (univ.filter E).card + (univ.filter fun ω => ¬ E ω).card := by
      exact_mod_cast hsum.symm
    have h1' : ((univ.filter fun ω => ¬ E ω).card : ℝ) ≤ Bad.card := by exact_mod_cast h1
    linarith
  · rw [if_neg hb, sub_zero, abs_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_right _ hN.le
    have hsub : univ.filter E ⊆ Bad := by
      intro ω hω; by_contra hc
      simp only [mem_filter, mem_univ, true_and] at hω
      exact hb ((h ω hc).mp hω)
    exact_mod_cast card_le_card hsub

theorem ddh' (T : GAlg Bool) (m e : ℕ) (hT : T.Bounded m e) :
    ddhAdv p T ≤ 3 * (min e ((m + 5).choose 2) : ℕ) / (p : ℝ) := by
  have h45 : (init4 p).length + m + 1 = m + 5 := by simp [init4]; ring
  have hsR := sim' p (evR p) (init4 p) (by simp [init4]) T m e hT (2 * p) (fun c hc => by
    have := count2_bil (c 0) (c 1) (c 2) (c 3) (fin4_ne p c hc)
    refine le_trans (le_of_eq ?_) this; congr 1)
  have hsZ := sim' p (evZ p) (init4 p) (by simp [init4]) T m e hT (p ^ 2) (fun c hc => by
    have := count3_aff (c 0) (c 1) (c 2) (c 3) (fin4_ne p c hc)
    refine le_trans (le_of_eq ?_) this; congr 1)
  rw [h45] at hsR hsZ
  set M := min e ((m + 5).choose 2)
  set b := (T.run (init4 p)).1
  set BadR := univ.filter fun w : ZMod p × ZMod p => T.run ((init4 p).map fun c => evR p c w) ≠
      (b, (T.run (init4 p)).2.map fun c => evR p c w)
  set BadZ := univ.filter fun w : ZMod p × ZMod p × ZMod p =>
      T.run ((init4 p).map fun c => evZ p c w) ≠ (b, (T.run (init4 p)).2.map fun c => evZ p c w)
  have hR := prob_near (fun w : ZMod p × ZMod p => (T.run [1, w.1, w.2, w.1 * w.2]).1 = true)
    BadR (b = true) (fun w hw => by
      simp only [BadR, mem_filter, mem_univ, true_and, not_not, init4_mapR] at hw
      rw [hw])
  have hZ := prob_near (fun w : ZMod p × ZMod p × ZMod p => (T.run [1, w.1, w.2.1, w.2.2]).1 = true)
    BadZ (b = true) (fun w hw => by
      simp only [BadZ, mem_filter, mem_univ, true_and, not_not, init4_mapZ] at hw
      rw [hw])
  have cR : (BadR.card : ℝ) ≤ M * (2 * p) := by
    have : BadR.card ≤ M * (2 * p) := by
      refine le_trans (le_of_eq ?_) hsR
      rfl
    exact_mod_cast this
  have cZ : (BadZ.card : ℝ) ≤ M * p ^ 2 := by
    have : BadZ.card ≤ M * p ^ 2 := by
      refine le_trans (le_of_eq ?_) hsZ
      rfl
    exact_mod_cast this
  rw [Fintype.card_prod, card_zmod] at hR
  rw [Fintype.card_prod, Fintype.card_prod, card_zmod] at hZ
  have hp := p_pos p
  unfold ddhAdv
  have e1 : (BadR.card : ℝ) / ((p * p : ℕ) : ℝ) ≤ 2 * M / p := by
    rw [div_le_div_iff₀ (by push_cast; positivity) hp]; push_cast; nlinarith
  have e2 : (BadZ.card : ℝ) / ((p * (p * p) : ℕ) : ℝ) ≤ M / p := by
    rw [div_le_div_iff₀ (by push_cast; positivity) hp]; push_cast; nlinarith
  calc _ ≤ |prob (fun w : ZMod p × ZMod p => (T.run [1, w.1, w.2, w.1 * w.2]).1 = true) -
        (if b = true then 1 else 0)| +
      |prob (fun w : ZMod p × ZMod p × ZMod p => (T.run [1, w.1, w.2.1, w.2.2]).1 = true) -
        (if b = true then 1 else 0)| := by
        refine (abs_sub_le _ (if b = true then (1 : ℝ) else 0) _).trans (le_of_eq ?_)
        rw [abs_sub_comm (if b = true then (1 : ℝ) else 0)]
    _ ≤ 2 * M / p + M / p := add_le_add (hR.trans e1) (hZ.trans e2)
    _ = 3 * (M : ℝ) / p := by ring

end CityGG

-- ===== Tight =====


namespace CityGG

open Finset GAlg

variable (p : ℕ) [Fact p.Prime]

/-- test `x - c = 0`, `x - (c+1) = 0`, ... -/
def loop : ℕ → ℕ → ℕ → ℕ → GAlg (ZMod p)
  | 0, c, _, _ => .out (c : ZMod p)
  | r + 1, c, cur, next => .eq cur 2 fun b =>
      if b then .out (c : ZMod p) else .sub cur 0 (loop r (c + 1) next (next + 1))

def tight (e : ℕ) : GAlg (ZMod p) := .sub 0 0 (loop p e 0 1 3)

lemma loop_bounded : ∀ r c cur next, (loop p r c cur next).Bounded r r
  | 0, c, cur, next => trivial
  | r + 1, c, cur, next => by
    refine ⟨Nat.succ_pos r, fun b => ?_⟩
    cases b
    · exact ⟨Nat.succ_pos r, by simpa using loop_bounded r (c + 1) next (next + 1)⟩
    · trivial

lemma read_append_lt (regs : List (ZMod p)) (v : ZMod p) (i : ℕ) (hi : i < regs.length) :
    GAlg.read (regs ++ [v]) i = GAlg.read regs i := by
  have hne : regs ≠ [] := by rintro rfl; simp at hi
  obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hne
  unfold GAlg.read
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  rfl

lemma read_append_eq (regs : List (ZMod p)) (v : ZMod p) (hne : regs ≠ []) :
    GAlg.read (regs ++ [v]) regs.length = v := by
  unfold GAlg.read
  rw [List.getD_eq_getElem?_getD, List.getElem?_concat_length]
  rfl

lemma run_loop (x : ZMod p) : ∀ (r c cur : ℕ) (regs : List (ZMod p)),
    GAlg.read regs cur = x - (c : ZMod p) → GAlg.read regs 2 = 0 → GAlg.read regs 0 = 1 →
    2 < regs.length → cur < regs.length →
    ((run regs (loop p r c cur regs.length)).1 = x ↔
      ∃ j ≤ r, x = ((c + j : ℕ) : ZMod p))
  | 0, c, cur, regs, _, _, _, _, _ => by
    simp only [loop, run, Nat.le_zero, exists_eq_left, add_zero]
    exact eq_comm
  | r + 1, c, cur, regs, hcur, h2, h0, hl2, hlc => by
    simp only [loop, run, hcur, h2]
    by_cases hx : x - (c : ZMod p) = 0
    · have hx' : x = c := sub_eq_zero.mp hx
      simp only [hx, decide_true, if_true, run]
      constructor
      · intro _; exact ⟨0, Nat.zero_le _, by simp [hx']⟩
      · intro _; exact hx'.symm
    · simp only [hx, decide_false, Bool.false_eq_true, if_false, run, hcur, h0]
      have hne : regs ≠ [] := by rintro rfl; simp at hl2
      have := run_loop x r (c + 1) regs.length (regs ++ [x - c - 1])
        (by rw [read_append_eq p regs _ hne]; push_cast; ring)
        (by rw [read_append_lt p regs _ 2 hl2, h2])
        (by rw [read_append_lt p regs _ 0 (by omega), h0])
        (by simp; omega) (by simp)
      simp only [List.length_append, List.length_singleton] at this
      rw [this]
      constructor
      · rintro ⟨j, hj, hxj⟩; exact ⟨j + 1, by omega, by rw [hxj]; push_cast; ring⟩
      · rintro ⟨j, hj, hxj⟩
        rcases j with _ | j
        · exact absurd (by rw [hxj]; simp) hx
        · exact ⟨j, by omega, by rw [hxj]; push_cast; ring⟩

theorem dlog_tight' (e : ℕ) (he : e < p) :
    ∃ T : GAlg (ZMod p), T.Bounded (e + 1) e ∧ dlogSucc p T = ((e : ℝ) + 1) / p := by
  refine ⟨tight p e, ⟨Nat.succ_pos e, by simpa using loop_bounded p e 0 1 3⟩, ?_⟩
  have key : ∀ x : ZMod p, (run [1, x] (tight p e)).1 = x ↔ ∃ j ≤ e, x = ((j : ℕ) : ZMod p) := by
    intro x
    simp only [tight, run]
    have := run_loop p x e 0 1 ([1, x] ++ [GAlg.read [1, x] 0 - GAlg.read [1, x] 0])
      (by simp [GAlg.read]) (by simp [GAlg.read]) (by simp [GAlg.read]) (by simp) (by simp)
    simpa using this
  unfold dlogSucc
  rw [prob_eq', card_zmod]
  congr 1
  have hset : (univ.filter fun x : ZMod p => (run [1, x] (tight p e)).1 = x) =
      (range (e + 1)).image (fun j : ℕ => (j : ZMod p)) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, key, mem_image, mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩
  rw [hset, card_image_of_injOn]
  · simp
  · intro i hi j hj hij
    simp only [coe_range, Set.mem_Iio] at hi hj
    simp only at hij
    rw [ZMod.natCast_eq_natCast_iff'] at hij
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hij

end CityGG

open CityGG in
theorem solution (p : ℕ) [Fact p.Prime] (e : ℕ) (he : e < p) :
    ∃ T : GAlg (ZMod p), T.Bounded (e + 1) e ∧ dlogSucc p T = ((e : ℝ) + 1) / p := by
  exact CityGG.dlog_tight' p e he

