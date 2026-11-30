-- Prove2me | solution 1 for IOM.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-27T15:29:39.164709+00:00
-- url     : https://prove2.me/submissions/9c3ac693-9648-44ba-b5a0-6f814628607d

import Definitions.hex_98.hex_24.Def_IOM_GCM

namespace IOM.P1

def Dv (v r y : ℕ) : ℕ := ((y + r) % 2 ^ v) ^^^ y
def cout (v r y : ℕ) : ℕ := (y + r % 2 ^ v) / 2 ^ v
def E (v r : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (2 ^ v)).image (fun y => (Dv v r y, cout v r y))
def Sset (v r : ℕ) : Finset ℕ := (Finset.range (2 ^ v)).image (Dv v r)

lemma xor_split {v a b x z : ℕ} (ha : a < 2 ^ v) (hb : b < 2 ^ v) :
    (a + 2 ^ v * x) ^^^ (b + 2 ^ v * z) = (a ^^^ b) + 2 ^ v * (x ^^^ z) := by
  have hpos : 0 < 2 ^ v := by positivity
  have h1 : ((a + 2 ^ v * x) ^^^ (b + 2 ^ v * z)) % 2 ^ v = a ^^^ b := by
    rw [Nat.xor_mod_two_pow]
    simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  have h2 : ((a + 2 ^ v * x) ^^^ (b + 2 ^ v * z)) / 2 ^ v = x ^^^ z := by
    rw [Nat.xor_div_two_pow]
    have e1 : (a + 2 ^ v * x) / 2 ^ v = x := by
      rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt ha]; simp
    have e2 : (b + 2 ^ v * z) / 2 ^ v = z := by
      rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hb]; simp
    rw [e1, e2]
  have := Nat.mod_add_div ((a + 2 ^ v * x) ^^^ (b + 2 ^ v * z)) (2 ^ v)
  rw [h1, h2] at this
  exact this.symm

lemma divmod2 (l q v : ℕ) (hl : l < 2 ^ v) :
    (l + 2 ^ v * q) % 2 ^ (v + 1) = l + 2 ^ v * (q % 2) ∧
    (l + 2 ^ v * q) / 2 ^ (v + 1) = q / 2 := by
  have hpos : 0 < 2 ^ (v + 1) := by positivity
  refine And.symm ((Nat.div_mod_unique hpos).2 ⟨?_, ?_⟩)
  · have hq := Nat.mod_add_div q 2
    have : 2 ^ (v + 1) = 2 ^ v * 2 := pow_succ 2 v
    rw [this]
    calc l + 2 ^ v * (q % 2) + 2 ^ v * 2 * (q / 2)
        = l + 2 ^ v * (q % 2 + 2 * (q / 2)) := by ring
      _ = _ := by rw [hq]
  · have : 2 ^ (v + 1) = 2 ^ v * 2 := pow_succ 2 v
    rw [this]
    rcases Nat.mod_two_eq_zero_or_one q with h | h <;> rw [h] <;> omega

lemma xor_aux (c x w : ℕ) (hc : c < 2) (hx : x < 2) (hw : w < 2) :
    ((c + x + w) % 2) ^^^ x = (c + w) % 2 := by
  interval_cases c <;> interval_cases x <;> interval_cases w <;> decide

lemma cout_lt (v r y : ℕ) (hy : y < 2 ^ v) : cout v r y < 2 := by
  unfold cout
  have : r % 2 ^ v < 2 ^ v := Nat.mod_lt _ (by positivity)
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  omega

lemma step_both (v r y x : ℕ) (hy : y < 2 ^ v) (hx : x < 2) :
    cout (v + 1) r (y + 2 ^ v * x) = (cout v r y + x + r / 2 ^ v % 2) / 2 ∧
    Dv (v + 1) r (y + 2 ^ v * x) = Dv v r y + 2 ^ v * ((cout v r y + r / 2 ^ v % 2) % 2) := by
  have hpos : 0 < 2 ^ v := by positivity
  have hm : r % 2 ^ v < 2 ^ v := Nat.mod_lt _ hpos
  have hc := cout_lt v r y hy
  have hR : r % 2 ^ (v + 1) = r % 2 ^ v + 2 ^ v * (r / 2 ^ v % 2) := Nat.mod_pow_succ
  have hL : (y + r % 2 ^ v) % 2 ^ v + 2 ^ v * cout v r y = y + r % 2 ^ v :=
    Nat.mod_add_div (y + r % 2 ^ v) (2 ^ v)
  set l := (y + r % 2 ^ v) % 2 ^ v with hl
  have hlt : l < 2 ^ v := Nat.mod_lt _ hpos
  have hsum : y + 2 ^ v * x + r % 2 ^ (v + 1) = l + 2 ^ v * (cout v r y + x + r / 2 ^ v % 2) := by
    rw [hR]
    calc y + 2 ^ v * x + (r % 2 ^ v + 2 ^ v * (r / 2 ^ v % 2))
        = (y + r % 2 ^ v) + 2 ^ v * x + 2 ^ v * (r / 2 ^ v % 2) := by ring
      _ = _ := by rw [← hL]; ring
  have hdm := divmod2 l (cout v r y + x + r / 2 ^ v % 2) v hlt
  have hw : r / 2 ^ v % 2 < 2 := Nat.mod_lt _ (by norm_num)
  constructor
  · unfold cout at *
    show (y + 2 ^ v * x + r % 2 ^ (v + 1)) / 2 ^ (v + 1) = _
    rw [hsum, hdm.2]
  · unfold Dv
    have e1 : (y + 2 ^ v * x + r) % 2 ^ (v + 1) = (y + 2 ^ v * x + r % 2 ^ (v + 1)) % 2 ^ (v + 1) := by
      rw [Nat.add_mod_mod]
    have e2 : (y + r) % 2 ^ v = l := by
      rw [hl, Nat.add_mod_mod]
    rw [e1, hsum, hdm.1, e2, xor_split hlt hy, xor_aux _ _ _ hc hx hw]


lemma E_bounds {v r d c : ℕ} (h : (d, c) ∈ E v r) : d < 2 ^ v ∧ c < 2 := by
  unfold E at h
  simp only [Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h
  obtain ⟨y, hy, rfl, rfl⟩ := h
  exact ⟨Nat.xor_lt_two_pow (Nat.mod_lt _ (by positivity)) hy, cout_lt v r y hy⟩

lemma E_succ (v r d c : ℕ) : (d, c) ∈ E (v + 1) r ↔
    ∃ d0 c0 x, (d0, c0) ∈ E v r ∧ x < 2 ∧ d = d0 + 2 ^ v * ((c0 + r / 2 ^ v % 2) % 2) ∧
      c = (c0 + x + r / 2 ^ v % 2) / 2 := by
  constructor
  · intro h
    unfold E at h
    simp only [Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h
    obtain ⟨Y, hY, hd, hc⟩ := h
    have hpos : 0 < 2 ^ v := by positivity
    have hy : Y % 2 ^ v < 2 ^ v := Nat.mod_lt _ hpos
    have hx : Y / 2 ^ v < 2 := by
      rw [Nat.div_lt_iff_lt_mul hpos]; rw [pow_succ] at hY; omega
    have hYe : Y = Y % 2 ^ v + 2 ^ v * (Y / 2 ^ v) := (Nat.mod_add_div Y (2 ^ v)).symm
    have hs := step_both v r (Y % 2 ^ v) (Y / 2 ^ v) hy hx
    rw [← hYe] at hs
    refine ⟨Dv v r (Y % 2 ^ v), cout v r (Y % 2 ^ v), Y / 2 ^ v, ?_, hx, ?_, ?_⟩
    · unfold E
      simp only [Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
      exact ⟨_, hy, rfl, rfl⟩
    · rw [← hd, hs.2]
    · rw [← hc, hs.1]
  · rintro ⟨d0, c0, x, h0, hx, rfl, rfl⟩
    unfold E at h0 ⊢
    simp only [Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h0 ⊢
    obtain ⟨y, hy, rfl, rfl⟩ := h0
    have hs := step_both v r y x hy hx
    refine ⟨y + 2 ^ v * x, ?_, hs.2, hs.1⟩
    rw [pow_succ]
    nlinarith


lemma F0_w0 (v r : ℕ) (hw : r / 2 ^ v % 2 = 0) :
    (E (v + 1) r).filter (fun q => q.2 = 0) =
      (E v r).filter (fun q => q.2 = 0) ∪
        ((E v r).filter (fun q => q.2 = 1)).image (fun q => (q.1 + 2 ^ v, 0)) := by
  ext ⟨d, c⟩
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, E_succ, hw, Prod.exists,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨d0, c0, x, h0, hx, hd, hc⟩, hc0⟩
    have hb := (E_bounds h0).2
    subst hc0
    interval_cases c0 <;> interval_cases x <;> simp at hd hc
    · exact Or.inl ⟨by rw [hd]; exact h0, rfl⟩
    · exact Or.inl ⟨by rw [hd]; exact h0, rfl⟩
    · exact Or.inr ⟨d0, 1, ⟨h0, rfl⟩, hd.symm, rfl⟩
  · rintro (⟨h, hc⟩ | ⟨a, b, ⟨h, hb⟩, ha, hc⟩)
    · subst hc
      exact ⟨⟨d, 0, 0, h, by norm_num, by simp, by simp⟩, rfl⟩
    · subst hb ha hc
      exact ⟨⟨a, 1, 0, h, by norm_num, by simp, by simp⟩, rfl⟩


lemma F1_w0 (v r : ℕ) (hw : r / 2 ^ v % 2 = 0) :
    (E (v + 1) r).filter (fun q => q.2 = 1) =
        ((E v r).filter (fun q => q.2 = 1)).image (fun q => (q.1 + 2 ^ v, 1)) := by
  ext ⟨d, c⟩
  simp only [Finset.mem_filter, Finset.mem_image, E_succ, hw, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨d0, c0, x, h0, hx, hd, hc⟩, hc0⟩
    have hb := (E_bounds h0).2
    subst hc0
    interval_cases c0 <;> interval_cases x <;> simp at hd hc
    exact ⟨d0, 1, ⟨h0, rfl⟩, hd.symm, rfl⟩
  · rintro ⟨a, b, ⟨h, hb⟩, ha, hc⟩
    subst hb ha hc
    exact ⟨⟨a, 1, 1, h, by norm_num, by simp, by simp⟩, rfl⟩

lemma F0_w1 (v r : ℕ) (hw : r / 2 ^ v % 2 = 1) :
    (E (v + 1) r).filter (fun q => q.2 = 0) =
        ((E v r).filter (fun q => q.2 = 0)).image (fun q => (q.1 + 2 ^ v, 0)) := by
  ext ⟨d, c⟩
  simp only [Finset.mem_filter, Finset.mem_image, E_succ, hw, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨d0, c0, x, h0, hx, hd, hc⟩, hc0⟩
    have hb := (E_bounds h0).2
    subst hc0
    interval_cases c0 <;> interval_cases x <;> simp at hd hc
    exact ⟨d0, 0, ⟨h0, rfl⟩, hd.symm, rfl⟩
  · rintro ⟨a, b, ⟨h, hb⟩, ha, hc⟩
    subst hb ha hc
    exact ⟨⟨a, 0, 0, h, by norm_num, by simp, by simp⟩, rfl⟩

lemma F1_w1 (v r : ℕ) (hw : r / 2 ^ v % 2 = 1) :
    (E (v + 1) r).filter (fun q => q.2 = 1) =
      ((E v r).filter (fun q => q.2 = 0)).image (fun q => (q.1 + 2 ^ v, 1)) ∪
        (E v r).filter (fun q => q.2 = 1) := by
  ext ⟨d, c⟩
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, E_succ, hw, Prod.exists,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨d0, c0, x, h0, hx, hd, hc⟩, hc0⟩
    have hb := (E_bounds h0).2
    subst hc0
    interval_cases c0 <;> interval_cases x <;> simp at hd hc
    · exact Or.inl ⟨d0, 0, ⟨h0, rfl⟩, hd.symm, rfl⟩
    · exact Or.inr ⟨by rw [hd]; exact h0, rfl⟩
    · exact Or.inr ⟨by rw [hd]; exact h0, rfl⟩
  · rintro (⟨a, b, ⟨h, hb⟩, ha, hc⟩ | ⟨h, hc⟩)
    · subst hb ha hc
      exact ⟨⟨a, 0, 1, h, by norm_num, by simp, by simp⟩, rfl⟩
    · subst hc
      exact ⟨⟨d, 1, 0, h, by norm_num, by simp, by simp⟩, rfl⟩


def step (p : ℕ × ℕ) (b : Bool) : ℕ × ℕ :=
  if b then (p.1, p.1 + p.2) else (p.1 + p.2, p.2)

def ab (r : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | v + 1 => step (ab r v) (r.testBit v)

lemma disj_shift (v : ℕ) (F : Finset (ℕ × ℕ)) (hF : ∀ q ∈ F, q.1 < 2 ^ v) (c : ℕ) (G : Finset (ℕ × ℕ)) :
    Disjoint F (G.image (fun q => (q.1 + 2 ^ v, c))) := by
  rw [Finset.disjoint_left]
  intro q hq hq'
  simp only [Finset.mem_image] at hq'
  obtain ⟨a, _, rfl⟩ := hq'
  have := hF _ hq
  simp at this

lemma inj_shift (v c k : ℕ) (F : Finset (ℕ × ℕ)) (hF : ∀ q ∈ F, q.2 = k) :
    Set.InjOn (fun q : ℕ × ℕ => (q.1 + 2 ^ v, c)) (F : Set (ℕ × ℕ)) := by
  intro a ha b hb h
  simp only [Prod.mk.injEq, and_true] at h
  have h1 := hF a ha
  have h2 := hF b hb
  exact Prod.ext (by omega) (by omega)

lemma E_zero (r : ℕ) : E 0 r = {(0, 0)} := by
  simp [E, Dv, cout, Nat.mod_one]

lemma E_card (r : ℕ) : ∀ v, (((E v r).filter (fun q => q.2 = 0)).card,
    ((E v r).filter (fun q => q.2 = 1)).card) = ab r v := by
  intro v
  induction v with
  | zero => simp [E_zero, ab, Finset.filter_singleton]
  | succ v ih =>
    have hb := fun q (hq : q ∈ E v r) => E_bounds (d := q.1) (c := q.2) hq
    have hF0 : ∀ q ∈ (E v r).filter (fun q => q.2 = 0), q.1 < 2 ^ v := by
      intro q hq; exact (hb q (Finset.mem_filter.1 hq).1).1
    have hF1 : ∀ q ∈ (E v r).filter (fun q => q.2 = 1), q.1 < 2 ^ v := by
      intro q hq; exact (hb q (Finset.mem_filter.1 hq).1).1
    have hk0 : ∀ q ∈ (E v r).filter (fun q => q.2 = 0), q.2 = 0 := fun q hq => (Finset.mem_filter.1 hq).2
    have hk1 : ∀ q ∈ (E v r).filter (fun q => q.2 = 1), q.2 = 1 := fun q hq => (Finset.mem_filter.1 hq).2
    have ih1 := congrArg Prod.fst ih
    have ih2 := congrArg Prod.snd ih
    simp only at ih1 ih2
    rw [ab, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (r / 2 ^ v) with hw | hw
    · rw [F0_w0 v r hw, F1_w0 v r hw, Finset.card_union_of_disjoint (disj_shift v _ hF0 0 _),
        Finset.card_image_of_injOn (inj_shift v 0 1 _ hk1), Finset.card_image_of_injOn (inj_shift v 1 1 _ hk1)]
      simp [hw, step, ih1, ih2]
    · rw [F0_w1 v r hw, F1_w1 v r hw, Finset.card_union_of_disjoint (disj_shift v _ hF1 1 _).symm,
        Finset.card_image_of_injOn (inj_shift v 0 0 _ hk0), Finset.card_image_of_injOn (inj_shift v 1 0 _ hk0)]
      simp [hw, step, ih1, ih2]


lemma Sset_succ (v r : ℕ) : Sset (v + 1) r =
    (E v r).image (fun q => q.1 + 2 ^ v * ((q.2 + r / 2 ^ v % 2) % 2)) := by
  ext d
  have hm : d ∈ Sset (v + 1) r ↔ ∃ c, (d, c) ∈ E (v + 1) r := by
    unfold Sset E
    simp only [Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨Y, hY, rfl⟩; exact ⟨_, Y, hY, rfl, rfl⟩
    · rintro ⟨c, Y, hY, rfl, _⟩; exact ⟨Y, hY, rfl⟩
  rw [hm]
  simp only [Finset.mem_image, Prod.exists, E_succ]
  constructor
  · rintro ⟨c, d0, c0, x, h0, hx, hd, hc⟩
    exact ⟨d0, c0, h0, hd.symm⟩
  · rintro ⟨d0, c0, h0, hd⟩
    exact ⟨_, d0, c0, 0, h0, by norm_num, hd.symm, rfl⟩

lemma Sset_card (v r : ℕ) : (Sset (v + 1) r).card = (ab r v).1 + (ab r v).2 := by
  rw [Sset_succ, Finset.card_image_of_injOn]
  · have := E_card r v
    have h := Finset.card_filter_add_card_filter_not (s := E v r) (fun q => q.2 = 0)
    have hc : (E v r).filter (fun q => ¬ q.2 = 0) = (E v r).filter (fun q => q.2 = 1) :=
      Finset.filter_congr (fun q hq => by
        have := (E_bounds (d := q.1) (c := q.2) hq).2
        omega)
    rw [hc] at h
    rw [← h]
    have h1 := congrArg Prod.fst this
    have h2 := congrArg Prod.snd this
    simp only at h1 h2
    rw [h1, h2]
  · rintro ⟨d1, c1⟩ ha ⟨d2, c2⟩ hb h
    have ba := E_bounds (Finset.mem_coe.1 ha)
    have bb := E_bounds (Finset.mem_coe.1 hb)
    simp only at h
    have hw : r / 2 ^ v % 2 < 2 := Nat.mod_lt _ (by norm_num)
    generalize 2 ^ v = P at *
    rcases Nat.mod_two_eq_zero_or_one (c1 + r / P % 2) with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one (c2 + r / P % 2) with h2 | h2 <;>
    · rw [h1, h2] at h
      simp only [Prod.mk.injEq]
      omega


lemma foldl_int (X : IOM.Bits) (acc : ℕ) :
    X.foldl (fun a b => 2 * a + b.toNat) acc = acc * 2 ^ X.length + IOM.int X := by
  induction X generalizing acc with
  | nil => simp [IOM.int]
  | cons b X ih =>
    have h0 : IOM.int (b :: X) = b.toNat * 2 ^ X.length + IOM.int X := by
      unfold IOM.int
      simp only [List.foldl_cons]
      simp only [Nat.mul_zero, Nat.zero_add]
      rw [ih b.toNat]; rfl
    rw [h0]
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, pow_succ]
    ring

lemma int_cons (b : Bool) (X : IOM.Bits) :
    IOM.int (b :: X) = b.toNat * 2 ^ X.length + IOM.int X := by
  unfold IOM.int
  simp only [List.foldl_cons]
  rw [foldl_int, foldl_int]; simp

lemma int_nil : IOM.int [] = 0 := rfl

lemma int_lt (X : IOM.Bits) : IOM.int X < 2 ^ X.length := by
  induction X with
  | nil => simp [int_nil]
  | cons b X ih =>
    rw [int_cons, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

lemma length_str (v a : ℕ) : (IOM.str v a).length = v := by simp [IOM.str]

lemma str_succ (v a : ℕ) : IOM.str (v + 1) a = a.testBit v :: IOM.str v a := by
  unfold IOM.str
  rw [List.ofFn_succ]
  congr 1
  congr 1
  funext i
  simp only [Fin.val_succ]
  congr 1
  omega

lemma int_str (v a : ℕ) : IOM.int (IOM.str v a) = a % 2 ^ v := by
  induction v with
  | zero => simp [IOM.str, int_nil, Nat.mod_one]
  | succ v ih =>
    rw [str_succ, int_cons, length_str, ih, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ v) with h | h <;> simp [h] <;> ring


lemma str_mod (v a : ℕ) : IOM.str v (a % 2 ^ v) = IOM.str v a := by
  unfold IOM.str
  congr 1
  funext i
  rw [Nat.testBit_mod_two_pow]
  have := i.2
  simp only [Bool.and_eq_right_iff_imp, decide_eq_true_eq]
  have : (v - 1 - (i : ℕ)) < v := by omega
  simp [this]

lemma str_int (Y : IOM.Bits) : IOM.str Y.length (IOM.int Y) = Y := by
  induction Y with
  | nil => simp [IOM.str]
  | cons b X ih =>
    have hl := int_lt X
    rw [List.length_cons, str_succ, int_cons]
    have e1 : (b.toNat * 2 ^ X.length + IOM.int X) % 2 ^ X.length = IOM.int X := by
      rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hl
    have e2 : (b.toNat * 2 ^ X.length + IOM.int X).testBit X.length = b := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have : (b.toNat * 2 ^ X.length + IOM.int X) / 2 ^ X.length = b.toNat := by
        rw [Nat.mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hl]; simp
      rw [this]
      cases b <;> simp
    rw [e2, ← str_mod, e1, ih]

lemma xorBits_str (v a b : ℕ) : IOM.xorBits (IOM.str v a) (IOM.str v b) = IOM.str v (a ^^^ b) := by
  unfold IOM.xorBits IOM.str
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [Nat.testBit_xor]


lemma carry_eq (v r : ℕ) : IOM.carrySetCard v r = (Sset v r).card := by
  unfold IOM.carrySetCard
  have hS : {D : IOM.Bits | ∃ Y : IOM.Bits, Y.length = v ∧
      D = IOM.xorBits (IOM.str v ((IOM.int Y + r) % 2 ^ v)) Y} =
      (fun n => IOM.str v n) '' ((Sset v r : Finset ℕ) : Set ℕ) := by
    ext D
    simp only [Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe, Sset, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨Y, hY, rfl⟩
      subst hY
      refine ⟨_, ⟨IOM.int Y, int_lt Y, rfl⟩, ?_⟩
      have := xorBits_str Y.length ((IOM.int Y + r) % 2 ^ Y.length) (IOM.int Y)
      rw [str_int] at this
      rw [this]
      rfl
    · rintro ⟨n, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨IOM.str v y, length_str v y, ?_⟩
      rw [int_str, Nat.mod_eq_of_lt hy, xorBits_str]
      rfl
  rw [hS, Set.InjOn.ncard_image, Set.ncard_coe_finset]
  intro a ha b hb h
  simp only [Finset.mem_coe, Sset, Finset.mem_image, Finset.mem_range] at ha hb
  obtain ⟨y1, _, rfl⟩ := ha
  obtain ⟨y2, _, rfl⟩ := hb
  have h' := congrArg IOM.int h
  simp only [int_str] at h'
  have l1 : Dv v r y1 < 2 ^ v := Nat.xor_lt_two_pow (Nat.mod_lt _ (by positivity)) ‹_›
  have l2 : Dv v r y2 < 2 ^ v := Nat.xor_lt_two_pow (Nat.mod_lt _ (by positivity)) ‹_›
  rwa [Nat.mod_eq_of_lt l1, Nat.mod_eq_of_lt l2] at h'


def dp (l : List Bool) : ℕ × ℕ := l.foldl step (1, 0)

lemma ab_dp (r : ℕ) : ∀ v, ab r v = dp (List.ofFn fun i : Fin v => r.testBit i) := by
  intro v
  induction v with
  | zero => simp [ab, dp]
  | succ v ih =>
    rw [List.ofFn_succ', List.concat_eq_append]
    unfold dp at *
    rw [List.foldl_append]
    simp only [Fin.val_castSucc, Fin.val_last, ← ih, ab]
    simp

lemma foldl_true (p : ℕ × ℕ) (n : ℕ) :
    (List.replicate n true).foldl step p = (p.1, n * p.1 + p.2) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons, ih]
    simp [step]
    ring

lemma foldl_false (p : ℕ × ℕ) (n : ℕ) :
    (List.replicate n false).foldl step p = (p.1 + n * p.2, p.2) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons, ih]
    simp [step]
    ring

def M (s t : ℕ → ℕ) (j : ℕ) : List Bool :=
  (List.range j).flatMap fun i => IOM.zeros (s i) ++ List.replicate (t (i + 1)) true

lemma M_succ (s t : ℕ → ℕ) (j : ℕ) :
    M s t (j + 1) = M s t j ++ (IOM.zeros (s j) ++ List.replicate (t (j + 1)) true) := by
  simp [M, List.range_succ]

lemma dp_M (s t : ℕ → ℕ) : ∀ j, dp (M s t j ++ IOM.zeros (s j)) = IOM.propOneAB s t j := by
  intro j
  induction j with
  | zero => simp [M, dp, IOM.zeros, foldl_false, IOM.propOneAB]
  | succ j ih =>
    have : M s t (j + 1) ++ IOM.zeros (s (j + 1)) =
        (M s t j ++ IOM.zeros (s j)) ++ List.replicate (t (j + 1)) true ++ IOM.zeros (s (j + 1)) := by
      rw [M_succ]; simp
    rw [this]
    unfold dp at *
    rw [List.foldl_append, List.foldl_append, ih, foldl_true]
    unfold IOM.zeros
    rw [foldl_false]
    simp [IOM.propOneAB]
    ring

lemma rev_runWord (ℓ : ℕ) (s t : ℕ → ℕ) :
    (IOM.runWord ℓ s t).reverse = M s t ℓ ++ IOM.zeros (s ℓ) := by
  unfold IOM.runWord M
  rw [List.reverse_append, List.reverse_flatMap]
  simp [IOM.zeros, Function.comp_def]

lemma rev_str (v r : ℕ) : (IOM.str v r).reverse = List.ofFn fun i : Fin v => r.testBit i := by
  apply List.ext_getElem
  · simp [length_str]
  · intro i h1 h2
    have : i < v := by simpa [length_str] using h1
    simp only [List.getElem_reverse, IOM.str, List.getElem_ofFn, List.length_ofFn]
    congr 1
    omega


lemma count_main (r v : ℕ) (L : List Bool) (hL : L = List.ofFn fun i : Fin (v + 1) => r.testBit i) :
    IOM.carrySetCard (v + 1) r = (dp L.dropLast).1 + (dp L.dropLast).2 := by
  rw [carry_eq, Sset_card, ab_dp]
  have : L.dropLast = List.ofFn fun i : Fin v => r.testBit i := by
    rw [hL, List.ofFn_succ', List.concat_eq_append, List.dropLast_concat]
    simp
  rw [this]

end IOM.P1

theorem solution (r ℓ v : ℕ) (s t : ℕ → ℕ) (hℓ : 1 ≤ ℓ)
    (hs : ∀ j, 1 ≤ j → j ≤ ℓ - 1 → 1 ≤ s j) (ht : ∀ j, 1 ≤ j → j ≤ ℓ → 1 ≤ t j)
    (hv : v = ∑ j ∈ Finset.range (ℓ + 1), s j + ∑ j ∈ Finset.Icc 1 ℓ, t j)
    (hr : r ≤ 2 ^ v - 1) (hstr : IOM.str v r = IOM.runWord ℓ s t) :
    IOM.carrySetCard v r =
      if s ℓ = 0 then t ℓ * (IOM.propOneAB s t (ℓ - 1)).1 + (IOM.propOneAB s t (ℓ - 1)).2
      else s ℓ * (IOM.propOneAB s t ℓ).2 + (IOM.propOneAB s t (ℓ - 1)).1 := by
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  have hrev := IOM.P1.rev_str v r
  rw [hstr, IOM.P1.rev_runWord] at hrev
  have hlen : v = (IOM.P1.M s t (k + 1) ++ IOM.zeros (s (k + 1))).length := by
    have := congrArg List.length hrev
    simpa [IOM.P1.length_str] using this.symm
  have htk := ht (k + 1) (by omega) le_rfl
  have hne : (IOM.P1.M s t (k + 1) ++ IOM.zeros (s (k + 1))) ≠ [] := by
    rw [IOM.P1.M_succ]
    intro h
    have := congrArg List.length h
    simp [IOM.zeros] at this
    omega
  obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := by
    have : 0 < (IOM.P1.M s t (k + 1) ++ IOM.zeros (s (k + 1))).length := List.length_pos_iff.2 hne
    exact ⟨v - 1, by omega⟩
  rw [IOM.P1.count_main r v' _ hrev]
  simp only [Nat.add_sub_cancel]
  have hM := IOM.P1.dp_M s t k
  by_cases h0 : s (k + 1) = 0
  · rw [if_pos h0]
    obtain ⟨u, hu⟩ : ∃ u, t (k + 1) = u + 1 := ⟨t (k + 1) - 1, by omega⟩
    have : IOM.P1.M s t (k + 1) ++ IOM.zeros (s (k + 1)) =
        (IOM.P1.M s t k ++ IOM.zeros (s k)) ++ List.replicate (u + 1) true := by
      rw [IOM.P1.M_succ, h0, hu]; simp [IOM.zeros]
    rw [this, List.dropLast_append_of_ne_nil (by simp), List.dropLast_replicate]
    unfold IOM.P1.dp at hM ⊢
    rw [List.foldl_append, hM, IOM.P1.foldl_true, hu]
    simp only [Nat.add_sub_cancel]
    ring
  · rw [if_neg h0]
    obtain ⟨u, hu⟩ : ∃ u, s (k + 1) = u + 1 := ⟨s (k + 1) - 1, by omega⟩
    have : IOM.P1.M s t (k + 1) ++ IOM.zeros (s (k + 1)) =
        ((IOM.P1.M s t k ++ IOM.zeros (s k)) ++ List.replicate (t (k + 1)) true) ++
          List.replicate (u + 1) false := by
      rw [IOM.P1.M_succ, hu]; simp [IOM.zeros]
    rw [this, List.dropLast_append_of_ne_nil (by simp), List.dropLast_replicate]
    unfold IOM.P1.dp at hM ⊢
    rw [List.foldl_append, List.foldl_append, hM, IOM.P1.foldl_true, IOM.P1.foldl_false]
    simp only [Nat.add_sub_cancel, IOM.propOneAB, hu]
    ring
