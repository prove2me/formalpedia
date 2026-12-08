-- Prove2me | solution 1 for CityTwinDH.twin_pke_cca
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:46:50.755681+00:00
-- url     : https://prove2.me/submissions/61059312-4aed-4299-863b-38f5b7c7e757

import Mathlib
import Definitions.hex_45.hex_e5.Def_CityTwinDH

-- ===== Basic =====
namespace CityTwinDH.PSol

set_option linter.unusedSectionVars false

/-! ## Probability lemmas -/

theorem prob_eq {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold prob; congr!

theorem prob_eq_sum {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = (∑ w, if E w then (1:ℝ) else 0) / (Fintype.card Ω : ℝ) := by
  rw [prob_eq]; congr 1; simp

theorem prob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  classical
  rw [prob_eq]; positivity

theorem prob_mono {Ω : Type*} [Fintype Ω] {E E' : Ω → Prop} (h : ∀ w, E w → E' w) :
    prob E ≤ prob E' := by
  classical
  have h1 : (Finset.univ.filter E).card ≤ (Finset.univ.filter E').card :=
    Finset.card_le_card (fun w hw => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact h w hw)
  rw [prob_eq, prob_eq]
  have h2 : ((Finset.univ.filter E).card : ℝ) ≤ ((Finset.univ.filter E').card : ℝ) := by
    exact_mod_cast h1
  gcongr

theorem prob_congr {Ω : Type*} [Fintype Ω] {E E' : Ω → Prop} (h : ∀ w, E w ↔ E' w) :
    prob E = prob E' :=
  le_antisymm (prob_mono fun w => (h w).1) (prob_mono fun w => (h w).2)

theorem prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω' ≃ Ω) (E : Ω → Prop) :
    prob (fun w => E (e w)) = prob E := by
  classical
  rw [prob_eq, prob_eq, Fintype.card_congr e]
  congr 2
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))

theorem prob_fst {Ω T : Type*} [Fintype Ω] [Fintype T] [Nonempty T] (E : Ω → Prop) :
    prob (fun w : Ω × T => E w.1) = prob E := by
  classical
  rw [prob_eq, prob_eq]
  have h : (Finset.univ.filter (fun w : Ω × T => E w.1)) =
      (Finset.univ.filter E) ×ˢ (Finset.univ : Finset T) := by
    ext ⟨a, b⟩; simp
  rw [h, Finset.card_product, Fintype.card_prod, Finset.card_univ]
  push_cast
  have ht : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mul_div_mul_right _ _ ht]

theorem prob_union {Ω : Type*} [Fintype Ω] (E E' : Ω → Prop) :
    prob (fun w => E w ∨ E' w) ≤ prob E + prob E' := by
  classical
  rw [prob_eq, prob_eq, prob_eq, ← add_div, Finset.filter_or]
  have h : (((Finset.univ.filter E) ∪ (Finset.univ.filter E')).card : ℝ) ≤
      ((Finset.univ.filter E).card : ℝ) + ((Finset.univ.filter E').card : ℝ) := by
    exact_mod_cast Finset.card_union_le _ _
  gcongr

theorem prob_abs_sub_le {Ω : Type*} [Fintype Ω] {E E' B : Ω → Prop}
    (h : ∀ w, (E w ↔ E' w) ∨ B w) : |prob E - prob E'| ≤ prob B := by
  have h1 : prob E ≤ prob E' + prob B :=
    (prob_mono (fun w hw => by rcases h w with h' | h'; exact Or.inl (h'.1 hw); exact Or.inr h')).trans
      (prob_union _ _)
  have h2 : prob E' ≤ prob E + prob B :=
    (prob_mono (fun w hw => by rcases h w with h' | h'; exact Or.inl (h'.2 hw); exact Or.inr h')).trans
      (prob_union _ _)
  rw [abs_sub_le_iff]; constructor <;> linarith

theorem prob_bool {Ω : Type*} [Fintype Ω] (E : Bool × Ω → Prop) :
    prob E = (prob (fun w => E (false, w)) + prob (fun w => E (true, w))) / 2 := by
  classical
  rw [prob_eq_sum, prob_eq_sum, prob_eq_sum, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.card_prod, Fintype.card_bool]
  push_cast
  ring

theorem prob_fiber_le {Ω R : Type*} [Fintype Ω] [Fintype R] (B : Ω × R → Prop) (n : ℕ)
    (h : ∀ w, ∃ s : Finset R, s.card ≤ n ∧ ∀ r, B (w, r) → r ∈ s) :
    prob B ≤ (n : ℝ) / (Fintype.card R : ℝ) := by
  classical
  rw [prob_eq_sum, Fintype.sum_prod_type]
  have h1 : ∀ w : Ω, (∑ r : R, if B (w, r) then (1:ℝ) else 0) ≤ n := by
    intro w
    obtain ⟨s, hs, hB⟩ := h w
    calc (∑ r : R, if B (w, r) then (1:ℝ) else 0)
        ≤ ∑ r : R, if r ∈ s then (1:ℝ) else 0 := by
          apply Finset.sum_le_sum; intro r _
          by_cases hb : B (w, r)
          · simp [hb, hB r hb]
          · simp only [hb, if_false]; split_ifs <;> norm_num
      _ = (s.card : ℝ) := by simp
      _ ≤ n := by exact_mod_cast hs
  have h2 : (∑ w : Ω, ∑ r : R, if B (w, r) then (1:ℝ) else 0) ≤ Fintype.card Ω * n := by
    calc (∑ w : Ω, ∑ r : R, if B (w, r) then (1:ℝ) else 0)
        ≤ ∑ _w : Ω, (n:ℝ) := Finset.sum_le_sum (fun w _ => h1 w)
      _ = _ := by simp
  rw [Fintype.card_prod]; push_cast
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h0 | h0
  · simp only [h0, Nat.cast_zero, zero_mul, div_zero]; positivity
  · have hpos : (0:ℝ) < Fintype.card Ω := by exact_mod_cast h0
    calc _ ≤ ((Fintype.card Ω : ℝ) * n) / ((Fintype.card Ω : ℝ) * Fintype.card R) := by gcongr
      _ = n / Fintype.card R := by rw [mul_div_mul_left _ _ hpos.ne']

theorem prob_le_add {Ω Ω' R : Type*} [Fintype Ω] [Fintype Ω'] [Fintype R] [Nonempty R]
    (e : Ω × R ≃ Ω') (E : Ω → Prop) (E' : Ω' → Prop) (B : Ω × R → Prop) (n : ℕ)
    (h1 : ∀ w r, E w → ¬ B (w, r) → E' (e (w, r)))
    (h2 : ∀ w, ∃ s : Finset R, s.card ≤ n ∧ ∀ r, B (w, r) → r ∈ s) :
    prob E ≤ prob E' + (n : ℝ) / (Fintype.card R : ℝ) := by
  classical
  calc prob E = prob (fun wr : Ω × R => E wr.1) := (prob_fst E).symm
    _ ≤ prob (fun wr : Ω × R => E' (e wr) ∨ B wr) :=
        prob_mono (fun wr hw => by
          by_cases hb : B wr
          · exact Or.inr hb
          · exact Or.inl (h1 wr.1 wr.2 hw hb))
    _ ≤ prob (fun wr : Ω × R => E' (e wr)) + prob B := prob_union _ _
    _ = prob E' + prob B := by rw [prob_equiv e E']
    _ ≤ _ := by gcongr; exact prob_fiber_le B n h2

/-! ## Oracle computations -/

theorem run_bind {Q R α β S : Type} (O : S → Q → R × S) (c : OComp Q R α)
    (f : α → OComp Q R β) (s : S) :
    (c.bind f).run O s = (f (c.run O s).1).run O (c.run O s).2 := by
  induction c generalizing s with
  | ret a => rfl
  | query q k ih => simp only [OComp.bind, OComp.run]; exact ih _ _

/-! ## Exponent arithmetic -/

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

theorem pw_add (x : G) (a b : Zq G) : pw x (a + b) = pw x a * pw x b := by
  unfold pw
  rw [ZMod.val_add, pow_mod_card, pow_add]

theorem pw_mul (x : G) (a b : Zq G) : pw (pw x a) b = pw x (a * b) := by
  unfold pw
  rw [ZMod.val_mul, pow_mod_card, pow_mul]

theorem pw_zero (x : G) : pw x 0 = 1 := by simp [pw]

theorem pw_one_base (a : Zq G) : pw (1 : G) a = 1 := by simp [pw]

theorem pw_mul_base (x y : G) (a : Zq G) : pw (x * y) a = pw x a * pw y a := mul_pow _ _ _

theorem pw_inv_base (x : G) (a : Zq G) : pw x⁻¹ a = (pw x a)⁻¹ := inv_pow _ _

theorem pw_sub (x : G) (a b : Zq G) : pw x (a - b) = pw x a * (pw x b)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, ← pw_add, sub_add_cancel]

theorem pw_eq_one (hp : (Fintype.card G).Prime) {x : G} (hx : x ≠ 1) {a : Zq G}
    (h : pw x a = 1) : a = 0 := by
  have h1 : orderOf x ∣ a.val := orderOf_dvd_of_pow_eq_one h
  have h2 : orderOf x = Fintype.card G := by
    rcases (Nat.dvd_prime hp).mp (orderOf_dvd_card (x := x)) with h3 | h3
    · exact absurd (orderOf_eq_one_iff.mp h3) hx
    · exact h3
  rw [h2] at h1
  have h4 : a.val = 0 := Nat.eq_zero_of_dvd_of_lt h1 (ZMod.val_lt a)
  exact (ZMod.val_eq_zero a).mp h4

end CityTwinDH.PSol

-- ===== Twin =====
namespace CityTwinDH.PSol

set_option linter.unusedSectionVars false

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

/-! ## The trapdoor test -/

theorem tdTest_iff (r x1 x2 : Zq G) (Y Z1 Z2 : G) :
    tdTest r (x2 + r * x1) Y Z1 Z2 = true ↔
      pw (Z1 * (pw Y x1)⁻¹) r = pw Y x2 * Z2⁻¹ := by
  unfold tdTest
  rw [decide_eq_true_iff, pw_add, mul_comm r x1, ← pw_mul Y x1 r, pw_mul_base, pw_inv_base,
    mul_inv_eq_iff_eq_mul, mul_right_comm, eq_mul_inv_iff_mul_eq]

theorem tdX2_eq (g : G) (x1 x2 r : Zq G) : tdX2 g (pw g x1) r (x2 + r * x1) = pw g x2 := by
  unfold tdX2
  rw [pw_add, pw_mul, mul_comm x1 r, mul_inv_cancel_right]

theorem bad_r (hp : (Fintype.card G).Prime) (x1 x2 : Zq G) (Y Z1 Z2 : G) :
    ∃ s : Finset (Zq G), s.card ≤ 1 ∧ ∀ r : Zq G,
      tdTest r (x2 + r * x1) Y Z1 Z2 ≠ twinP x1 x2 Y Z1 Z2 → r ∈ s := by
  classical
  refine ⟨Finset.univ.filter (fun r : Zq G =>
    tdTest r (x2 + r * x1) Y Z1 Z2 ≠ twinP x1 x2 Y Z1 Z2), ?_, fun r hr => by simpa using hr⟩
  rw [Finset.card_le_one]
  intro r hr r' hr'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr hr'
  by_cases hP : twinP x1 x2 Y Z1 Z2 = true
  · exfalso
    have h := hP
    unfold twinP at h
    rw [decide_eq_true_iff] at h
    apply hr
    rw [hP, tdTest_iff, h.1, h.2]
    simp [pw_one_base]
  · have hP' : twinP x1 x2 Y Z1 Z2 = false := by simpa using hP
    rw [hP'] at hr hr'
    have h1 : tdTest r (x2 + r * x1) Y Z1 Z2 = true := by simpa using hr
    have h2 : tdTest r' (x2 + r' * x1) Y Z1 Z2 = true := by simpa using hr'
    rw [tdTest_iff] at h1 h2
    by_cases hu : Z1 * (pw Y x1)⁻¹ = 1
    · exfalso
      apply hP
      rw [hu, pw_one_base] at h1
      unfold twinP
      rw [decide_eq_true_iff]
      exact ⟨mul_inv_eq_one.mp hu, (mul_inv_eq_one.mp h1.symm).symm⟩
    · have h3 : pw (Z1 * (pw Y x1)⁻¹) (r - r') = 1 := by
        rw [pw_sub, h1, h2, mul_inv_cancel]
      exact sub_eq_zero.mp (pw_eq_one hp hu h3)

theorem stO_twin (g : G) (qd : ℕ) (x1 x2 : Zq G) (v : ℕ) (q : G × (G × G)) :
    stO (twinFam g) qd (x1, x2) v q =
      if v < qd then (twinP x1 x2 q.1 q.2.1 q.2.2, v + 1) else (false, v) := by
  rcases q with ⟨Y, Z1, Z2⟩
  simp [stO, twinP, Prod.ext_iff]

theorem run_diff (g : G) (hp : (Fintype.card G).Prime) (qd : ℕ) (x1 x2 : Zq G) {α : Type}
    (c : OComp (G × (G × G)) Bool α) (v : ℕ) :
    ∃ s : Finset (Zq G), s.card ≤ qd - v ∧ ∀ r : Zq G,
      c.run (tdO qd r (x2 + r * x1)) v ≠ c.run (stO (twinFam g) qd (x1, x2)) v → r ∈ s := by
  induction c generalizing v with
  | ret a => exact ⟨∅, by simp, fun r h => absurd rfl h⟩
  | query q k ih =>
    by_cases hv : v < qd
    · obtain ⟨s1, hs1, h1⟩ := bad_r hp x1 x2 q.1 q.2.1 q.2.2
      obtain ⟨s2, hs2, h2⟩ := ih (twinP x1 x2 q.1 q.2.1 q.2.2) (v + 1)
      refine ⟨s1 ∪ s2, (Finset.card_union_le _ _).trans (by omega), fun r hr => ?_⟩
      rw [Finset.mem_union]
      by_cases ht : tdTest r (x2 + r * x1) q.1 q.2.1 q.2.2 = twinP x1 x2 q.1 q.2.1 q.2.2
      · right
        apply h2
        have e1 : (OComp.query q k).run (tdO qd r (x2 + r * x1)) v =
            (k (twinP x1 x2 q.1 q.2.1 q.2.2)).run (tdO qd r (x2 + r * x1)) (v + 1) := by
          simp [OComp.run, tdO, hv, ht]
        have e2 : (OComp.query q k).run (stO (twinFam g) qd (x1, x2)) v =
            (k (twinP x1 x2 q.1 q.2.1 q.2.2)).run (stO (twinFam g) qd (x1, x2)) (v + 1) := by
          simp [OComp.run, stO_twin, hv]
        rwa [e1, e2] at hr
      · left
        exact h1 r ht
    · obtain ⟨s2, hs2, h2⟩ := ih false v
      refine ⟨s2, hs2, fun r hr => h2 r ?_⟩
      have e1 : (OComp.query q k).run (tdO qd r (x2 + r * x1)) v =
          (k false).run (tdO qd r (x2 + r * x1)) v := by
        simp [OComp.run, tdO, hv]
      have e2 : (OComp.query q k).run (stO (twinFam g) qd (x1, x2)) v =
          (k false).run (stO (twinFam g) qd (x1, x2)) v := by
        simp [OComp.run, stO_twin, hv]
      rwa [e1, e2] at hr

theorem twinRed_run_eq (g : G) (qd : ℕ) (A : StAdv (twinFam g)) (ω : A.Ω) (r x1 x2 y : Zq G)
    (hB : (A.comp ω ((pw g x1, pw g x2), pw g y)).run (tdO qd r (x2 + r * x1)) 0 =
      (A.comp ω ((pw g x1, pw g x2), pw g y)).run (stO (twinFam g) qd (x1, x2)) 0)
    (hE : ((A.comp ω ((pw g x1, pw g x2), pw g y)).run (stO (twinFam g) qd (x1, x2)) 0).1 =
      (pw (pw g y) x1, pw (pw g y) x2)) :
    (twinRed g qd A).run (ω, r, x2 + r * x1) (pw g x1) (pw g y) = pw g (x1 * y) := by
  have hX : tdX2 g (pw g x1) r (x2 + r * x1) = pw g x2 := tdX2_eq g x1 x2 r
  have hT : tdTest r (x2 + r * x1) (pw g y) (pw (pw g y) x1) (pw (pw g y) x2) = true := by
    rw [tdTest_iff]; simp [pw_one_base]
  simp only [twinRed, hX, hB, hE, hT, if_true]
  rw [pw_mul, mul_comm]

def twinEquiv (Ω : Type) (G : Type) [CommGroup G] [Fintype G] :
    (Ω × (Zq G × Zq G) × Zq G) × Zq G ≃ (Ω × Zq G × Zq G) × Zq G × Zq G where
  toFun p := ((p.1.1, p.2, p.1.2.1.2 + p.2 * p.1.2.1.1), p.1.2.1.1, p.1.2.2)
  invFun p := ((p.1.1, (p.2.1, p.1.2.2 - p.1.2.1 * p.2.1), p.2.2), p.1.2.1)
  left_inv := by rintro ⟨⟨ω, ⟨x1, x2⟩, y⟩, r⟩; simp
  right_inv := by rintro ⟨⟨ω, r, s⟩, x1, y⟩; simp

theorem twin_dh (g : G) (hp : (Fintype.card G).Prime) (qd : ℕ) (A : StAdv (twinFam g)) :
    advStrong g (twinFam g) qd A ≤
      advCDH g (twinRed g qd A) + (qd : ℝ) / (Fintype.card G : ℝ) := by
  have key := prob_le_add (twinEquiv A.Ω G)
    (fun w : A.Ω × (Zq G × Zq G) × Zq G =>
      ((A.comp w.1 ((twinFam g).pk w.2.1, pw g w.2.2)).run (stO (twinFam g) qd w.2.1) 0).1 =
        (twinFam g).sh w.2.1 (pw g w.2.2))
    (fun p : (A.Ω × Zq G × Zq G) × Zq G × Zq G =>
      (twinRed g qd A).run p.1 (pw g p.2.1) (pw g p.2.2) = pw g (p.2.1 * p.2.2))
    (fun wr : (A.Ω × (Zq G × Zq G) × Zq G) × Zq G =>
      (A.comp wr.1.1 ((pw g wr.1.2.1.1, pw g wr.1.2.1.2), pw g wr.1.2.2)).run
          (tdO qd wr.2 (wr.1.2.1.2 + wr.2 * wr.1.2.1.1)) 0 ≠
        (A.comp wr.1.1 ((pw g wr.1.2.1.1, pw g wr.1.2.1.2), pw g wr.1.2.2)).run
          (stO (twinFam g) qd (wr.1.2.1.1, wr.1.2.1.2)) 0)
    qd
    (by
      rintro ⟨ω, ⟨x1, x2⟩, y⟩ r hE hB
      simp only [not_not] at hB
      exact twinRed_run_eq g qd A ω r x1 x2 y hB hE)
    (by
      rintro ⟨ω, ⟨x1, x2⟩, y⟩
      obtain ⟨s, hs, h⟩ := run_diff g hp qd x1 x2 (A.comp ω ((pw g x1, pw g x2), pw g y)) 0
      exact ⟨s, by simpa using hs, fun r hr => h r hr⟩)
  rw [ZMod.card] at key
  exact key

/-! ## Trapdoor test, full statement -/

def rsEquiv (G : Type) [CommGroup G] [Fintype G] (x1 : Zq G) :
    Zq G × Zq G ≃ Zq G × Zq G where
  toFun p := (p.2, p.1 + p.2 * x1)
  invFun p := (p.2 - p.1 * x1, p.1)
  left_inv := by rintro ⟨a, b⟩; simp
  right_inv := by rintro ⟨a, b⟩; simp

theorem trapdoor_test (g : G) (hp : (Fintype.card G).Prime) (hg : g ≠ 1) :
    (∀ (X1 : G) (r : Zq G), Function.Bijective (fun s : Zq G => tdX2 g X1 r s)) ∧
    (∀ (x1 r s : Zq G) (Y Z1 Z2 : G),
      twinP x1 (s - r * x1) Y Z1 Z2 = true → tdTest r s Y Z1 Z2 = true) ∧
    (∀ (x1 : Zq G) (F : G → G → G × G × G),
      prob (fun rs : Zq G × Zq G =>
        tdTest rs.1 rs.2
            (F (pw g x1) (tdX2 g (pw g x1) rs.1 rs.2)).1
            (F (pw g x1) (tdX2 g (pw g x1) rs.1 rs.2)).2.1
            (F (pw g x1) (tdX2 g (pw g x1) rs.1 rs.2)).2.2 ≠
          twinP x1 (rs.2 - rs.1 * x1)
            (F (pw g x1) (tdX2 g (pw g x1) rs.1 rs.2)).1
            (F (pw g x1) (tdX2 g (pw g x1) rs.1 rs.2)).2.1
            (F (pw g x1) (tdX2 g (pw g x1) rs.1 rs.2)).2.2) ≤
        1 / (Fintype.card G : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X1 r
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ZMod.card _⟩
    intro s s' h
    simp only [tdX2] at h
    have h1 : pw g s = pw g s' := mul_right_cancel h
    have h2 : pw g (s - s') = 1 := by rw [pw_sub, h1, mul_inv_cancel]
    exact sub_eq_zero.mp (pw_eq_one hp hg h2)
  · intro x1 r s Y Z1 Z2 h
    unfold twinP at h
    rw [decide_eq_true_iff] at h
    have h3 : tdTest r ((s - r * x1) + r * x1) Y Z1 Z2 = true := by
      rw [tdTest_iff, h.1, h.2]; simp [pw_one_base]
    rwa [sub_add_cancel] at h3
  · intro x1 F
    rw [← prob_equiv (rsEquiv G x1)]
    have key := prob_fiber_le (Ω := Zq G) (R := Zq G)
      (fun p : Zq G × Zq G =>
        tdTest p.2 (p.1 + p.2 * x1) (F (pw g x1) (pw g p.1)).1 (F (pw g x1) (pw g p.1)).2.1
            (F (pw g x1) (pw g p.1)).2.2 ≠
          twinP x1 p.1 (F (pw g x1) (pw g p.1)).1 (F (pw g x1) (pw g p.1)).2.1
            (F (pw g x1) (pw g p.1)).2.2) 1
      (fun x2 => bad_r hp x1 x2 (F (pw g x1) (pw g x2)).1 (F (pw g x1) (pw g x2)).2.1
        (F (pw g x1) (pw g x2)).2.2)
    rw [ZMod.card] at key
    refine le_trans (le_of_eq ?_) (by simpa using key)
    apply prob_congr
    rintro ⟨x2, r⟩
    simp only [rsEquiv, Equiv.coe_fn_mk, tdX2_eq, add_sub_cancel_right]

/-! ## Twin DH versus CDH -/

theorem prob_sq_le {A B : Type*} [Fintype A] [Fintype B] (W : A × B → Prop) :
    prob W ^ 2 ≤ prob (fun w : (A × A) × B => W (w.1.1, w.2) ∧ W (w.1.2, w.2)) := by
  classical
  rw [prob_eq_sum, prob_eq_sum, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  set f : B → ℝ := fun b => ∑ a : A, if W (a, b) then (1:ℝ) else 0 with hf
  have h1 : ∀ b : B, (∑ aa : A × A, if W (aa.1, b) ∧ W (aa.2, b) then (1:ℝ) else 0) = f b ^ 2 := by
    intro b
    rw [Fintype.sum_prod_type, sq, hf]
    simp only
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun a1 _ => Finset.sum_congr rfl (fun a2 _ => ?_))
    by_cases h1 : W (a1, b) <;> by_cases h2 : W (a2, b) <;> simp [h1, h2]
  simp only [h1]
  have cs : (∑ b : B, f b) ^ 2 ≤ (Fintype.card B : ℝ) * ∑ b : B, f b ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset B)) (f := f)
    simpa using this
  have hS2 : 0 ≤ ∑ b : B, f b ^ 2 := Finset.sum_nonneg (fun b _ => sq_nonneg _)
  simp only [Fintype.card_prod]
  push_cast
  rcases Nat.eq_zero_or_pos (Fintype.card A) with ha | ha
  · simp [ha]
  rcases Nat.eq_zero_or_pos (Fintype.card B) with hb | hb
  · simp [hb]
  have ha' : (0:ℝ) < Fintype.card A := by exact_mod_cast ha
  have hb' : (0:ℝ) < Fintype.card B := by exact_mod_cast hb
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (∑ b : B, f b) ^ 2 * ((Fintype.card A : ℝ) * Fintype.card A * Fintype.card B)
      ≤ ((Fintype.card B : ℝ) * ∑ b : B, f b ^ 2) *
          ((Fintype.card A : ℝ) * Fintype.card A * Fintype.card B) := by gcongr
    _ = (∑ b : B, f b ^ 2) * ((Fintype.card A : ℝ) * Fintype.card B) ^ 2 := by ring

theorem stO_zero (F : Fam G) (sk : F.S) :
    stO F 0 sk = fun (v : ℕ) (_ : G × F.Z) => (false, v) := by
  funext v q; simp [stO]

theorem cdh_twin_equiv (g : G) :
    (∀ A : StAdv (twinFam g), advStrong g (twinFam g) 0 A ≤ advCDH g (cdhOfTwin g A)) ∧
    (∀ (qd : ℕ) (C : CDHAdv G),
      advCDH g C ^ 2 ≤ advStrong g (twinFam g) qd (twinOfCDH g C)) := by
  constructor
  · intro A
    let e : A.Ω × (Zq G × Zq G) × Zq G ≃ (A.Ω × Zq G) × Zq G × Zq G :=
      ⟨fun p => ((p.1, p.2.1.2), p.2.1.1, p.2.2), fun p => (p.1.1, (p.2.1, p.1.2), p.2.2),
        fun _ => rfl, fun _ => rfl⟩
    have h := prob_equiv e (fun p : (A.Ω × Zq G) × Zq G × Zq G =>
      (cdhOfTwin g A).run p.1 (pw g p.2.1) (pw g p.2.2) = pw g (p.2.1 * p.2.2))
    unfold advStrong
    refine le_trans ?_ (le_of_eq h)
    apply prob_mono
    rintro ⟨ω, ⟨x1, x2⟩, y⟩ hw
    simp only [stO_zero] at hw
    show ((A.comp ω ((pw g x1, pw g x2), pw g y)).run
      (fun (v : ℕ) (_ : G × (G × G)) => (false, v)) 0).1.1 = pw g (x1 * y)
    rw [hw]
    show pw (pw g y) x1 = pw g (x1 * y)
    rw [pw_mul, mul_comm]
  · intro qd C
    let W : (C.Ω × Zq G) × Zq G → Prop := fun p =>
      C.run p.1.1 (pw g p.1.2) (pw g p.2) = pw g (p.1.2 * p.2)
    let e1 : C.Ω × Zq G × Zq G ≃ (C.Ω × Zq G) × Zq G :=
      ⟨fun p => ((p.1, p.2.1), p.2.2), fun p => (p.1.1, p.1.2, p.2), fun _ => rfl, fun _ => rfl⟩
    let e2 : (C.Ω × C.Ω) × (Zq G × Zq G) × Zq G ≃ ((C.Ω × Zq G) × (C.Ω × Zq G)) × Zq G :=
      ⟨fun p => (((p.1.1, p.2.1.1), (p.1.2, p.2.1.2)), p.2.2),
        fun p => ((p.1.1.1, p.1.2.1), (p.1.1.2, p.1.2.2), p.2), fun _ => rfl, fun _ => rfl⟩
    have h1 : advCDH g C = prob W := prob_equiv e1 W
    have h2 := prob_equiv e2 (fun w : ((C.Ω × Zq G) × (C.Ω × Zq G)) × Zq G =>
      W (w.1.1, w.2) ∧ W (w.1.2, w.2))
    rw [h1]
    refine (prob_sq_le W).trans ?_
    refine le_trans (le_of_eq h2.symm) ?_
    unfold advStrong
    apply prob_mono
    rintro ⟨⟨ω1, ω2⟩, ⟨x1, x2⟩, y⟩ ⟨hw1, hw2⟩
    show (C.run ω1 (pw g x1) (pw g y), C.run ω2 (pw g x2) (pw g y)) =
      (pw (pw g y) x1, pw (pw g y) x2)
    have hw1' : C.run ω1 (pw g x1) (pw g y) = pw g (x1 * y) := hw1
    have hw2' : C.run ω2 (pw g x2) (pw g y) = pw g (x2 * y) := hw2
    rw [hw1', hw2', pw_mul, pw_mul, mul_comm y x1, mul_comm y x2]

end CityTwinDH.PSol

-- ===== Kem =====
namespace CityTwinDH.PSol

set_option linter.unusedSectionVars false

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

theorem prob_empty {Ω : Type*} [Fintype Ω] [IsEmpty Ω] (E : Ω → Prop) : prob E = 0 := by
  classical
  rw [prob_eq]; simp

theorem run_query {Q R α S : Type} (O : S → Q → R × S) (q : Q) (k : R → OComp Q R α) (s : S) :
    (OComp.query q k).run O s = (k (O s q).1).run O (O s q).2 := rfl

theorem sim_query_run {Q R Q' R' α S T : Type} (h : S → Q → OComp Q' R' (R × S))
    (O : T → Q' → R' × T) (q : Q) (k : R → OComp Q R α) (s : S) (t : T) :
    (OComp.sim h (.query q k) s).run O t =
      (OComp.sim h (k ((h s q).run O t).1.1) ((h s q).run O t).1.2).run O
        ((h s q).run O t).2 := by
  show ((h s q).bind _).run O t = _
  rw [run_bind]

/-- The patched random oracle of the reductions. -/
def patchH (F : Fam G) {K : Type} (h : G × F.Z → K) (h' : G → K) (sk : F.S) : G × F.Z → K :=
  fun q => if q.2 = F.sh sk q.1 then h' q.1 else h q

def patchCore (F : Fam G) (K : Type) (sk : F.S) :
    (G × F.Z → K) × (G → K) ≃ (G × F.Z → K) × (G → K) where
  toFun p := (patchH F p.1 p.2 sk, fun Yh => p.1 (Yh, F.sh sk Yh))
  invFun p := (fun q => if q.2 = F.sh sk q.1 then p.2 q.1 else p.1 q,
    fun Yh => p.1 (Yh, F.sh sk Yh))
  left_inv := by
    rintro ⟨h, h'⟩
    refine Prod.ext (funext fun q => ?_) (funext fun Yh => ?_)
    · show (if q.2 = F.sh sk q.1 then h (q.1, F.sh sk q.1) else patchH F h h' sk q) = h q
      by_cases hq : q.2 = F.sh sk q.1
      · rw [if_pos hq, ← hq]
      · rw [if_neg hq]; simp [patchH, hq]
    · show patchH F h h' sk (Yh, F.sh sk Yh) = h' Yh
      simp [patchH]
  right_inv := by
    rintro ⟨H, t⟩
    refine Prod.ext (funext fun q => ?_) (funext fun Yh => ?_)
    · show (if q.2 = F.sh sk q.1 then H (q.1, F.sh sk q.1)
        else (if q.2 = F.sh sk q.1 then t q.1 else H q)) = H q
      by_cases hq : q.2 = F.sh sk q.1
      · rw [if_pos hq, ← hq]
      · rw [if_neg hq, if_neg hq]
    · show (if F.sh sk Yh = F.sh sk Yh then t Yh else H (Yh, F.sh sk Yh)) = t Yh
      exact if_pos rfl

def swapEquiv (g : G) (F : Fam G) (K : Type) (Ω : Type) :
    Ω × F.S × Zq G × (G × F.Z → K) × K ≃ Ω × F.S × Zq G × (G × F.Z → K) × K where
  toFun w := (w.1, w.2.1, w.2.2.1,
    Function.update w.2.2.2.1 (pw g w.2.2.1, F.sh w.2.1 (pw g w.2.2.1)) w.2.2.2.2,
    w.2.2.2.1 (pw g w.2.2.1, F.sh w.2.1 (pw g w.2.2.1)))
  invFun w := (w.1, w.2.1, w.2.2.1,
    Function.update w.2.2.2.1 (pw g w.2.2.1, F.sh w.2.1 (pw g w.2.2.1)) w.2.2.2.2,
    w.2.2.2.1 (pw g w.2.2.1, F.sh w.2.1 (pw g w.2.2.1)))
  left_inv := by rintro ⟨ω, sk, y, H, k⟩; simp
  right_inv := by rintro ⟨ω, sk, y, H, k⟩; simp

def kemEquiv (F : Fam G) (K : Type) (Ω : Type) :
    (Ω × (G × F.Z → K) × (G → K) × K) × F.S × Zq G ≃
      (Ω × F.S × Zq G × (G × F.Z → K) × K) × (G → K) where
  toFun p := ((p.1.1, p.2.1, p.2.2, (patchCore F K p.2.1 (p.1.2.1, p.1.2.2.1)).1, p.1.2.2.2),
    (patchCore F K p.2.1 (p.1.2.1, p.1.2.2.1)).2)
  invFun p := ((p.1.1, ((patchCore F K p.1.2.1).symm (p.1.2.2.2.1, p.2)).1,
    ((patchCore F K p.1.2.1).symm (p.1.2.2.2.1, p.2)).2, p.1.2.2.2.2), p.1.2.1, p.1.2.2.1)
  left_inv := by rintro ⟨⟨ω, h, h', k⟩, sk, y⟩; simp
  right_inv := by rintro ⟨⟨ω, sk, y, H, k⟩, t⟩; simp

section KEM

variable (F : Fam G) (K : Type) [Fintype K]

/-- The KEM oracle instrumented with the "challenge point was hashed" flag. -/
def kemOI (H : G × F.Z → K) (qh qd : ℕ) (sk : F.S) (Y : G) :
    (ℕ × ℕ) × Option F.Z → KQ F → Option K × ((ℕ × ℕ) × Option F.Z)
  | ((u, v), f), .inl q =>
    if u < qh then (some (H q), ((u + 1, v),
      if decide (q.2 = F.sh sk q.1) && decide (q.1 = Y) then some q.2 else f))
    else (none, ((u, v), f))
  | ((u, v), f), .inr Yh =>
    if v < qd then (if Yh = Y then none else some (H (Yh, F.sh sk Yh)), ((u, v + 1), f))
    else (none, ((u, v), f))

theorem kemOI_proj (H : G × F.Z → K) (qh qd : ℕ) (sk : F.S) (Y : G) {α : Type}
    (c : OComp (KQ F) (Option K) α) (u v : ℕ) (f : Option F.Z) :
    (c.run (kemOI F K H qh qd sk Y) ((u, v), f)).1 =
      (c.run (kemO F K H qh qd sk Y) (u, v)).1 := by
  induction c generalizing u v f with
  | ret a => rfl
  | query q k ih =>
    rcases q with q | Yh
    · by_cases hu : u < qh
      · simp only [OComp.run, kemOI, kemO, hu, if_true]; exact ih _ _ _ _
      · simp only [OComp.run, kemOI, kemO, hu, if_false]; exact ih _ _ _ _
    · by_cases hv : v < qd
      · simp only [OComp.run, kemOI, kemO, hv, if_true]; exact ih _ _ _ _
      · simp only [OComp.run, kemOI, kemO, hv, if_false]; exact ih _ _ _ _

theorem kemOI_flag (H : G × F.Z → K) (qh qd : ℕ) (sk : F.S) (Y : G) {α : Type}
    (c : OComp (KQ F) (Option K) α) (u v : ℕ) (f : Option F.Z) :
    ((c.run (kemOI F K H qh qd sk Y) ((u, v), f)).2.2 = f ∨
      (c.run (kemOI F K H qh qd sk Y) ((u, v), f)).2.2 = some (F.sh sk Y)) ∧
    (f ≠ none → (c.run (kemOI F K H qh qd sk Y) ((u, v), f)).2.2 ≠ none) := by
  induction c generalizing u v f with
  | ret a => exact ⟨Or.inl rfl, fun h => h⟩
  | query q k ih =>
    rcases q with q | Yh
    · by_cases hu : u < qh
      · simp only [OComp.run, kemOI, hu, if_true]
        by_cases hc : (decide (q.2 = F.sh sk q.1) && decide (q.1 = Y)) = true
        · have hc' := hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
          obtain ⟨h1, h2⟩ := hc'
          rw [if_pos hc]
          have ih' := ih (some (H q)) (u + 1) v (some q.2)
          refine ⟨Or.inr ?_, fun _ => ih'.2 (by simp)⟩
          rcases ih'.1 with h3 | h3
          · rw [h3, h1, h2]
          · exact h3
        · rw [if_neg hc]; exact ih _ _ _ _
      · simp only [OComp.run, kemOI, hu, if_false]; exact ih _ _ _ _
    · by_cases hv : v < qd
      · simp only [OComp.run, kemOI, hv, if_true]; exact ih _ _ _ _
      · simp only [OComp.run, kemOI, hv, if_false]; exact ih _ _ _ _

theorem kemOI_until_bad (qh qd : ℕ) (sk : F.S) (Y : G) (H H2 : G × F.Z → K)
    (hH : ∀ q, q ≠ (Y, F.sh sk Y) → H2 q = H q) {α : Type}
    (c : OComp (KQ F) (Option K) α) (u v : ℕ) (f : Option F.Z)
    (hn : (c.run (kemOI F K H qh qd sk Y) ((u, v), f)).2.2 = none) :
    c.run (kemOI F K H2 qh qd sk Y) ((u, v), f) =
      c.run (kemOI F K H qh qd sk Y) ((u, v), f) := by
  induction c generalizing u v f with
  | ret a => rfl
  | query q k ih =>
    rcases q with q | Yh
    · by_cases hu : u < qh
      · simp only [OComp.run, kemOI, hu, if_true] at hn ⊢
        by_cases hq : q = (Y, F.sh sk Y)
        · exfalso
          have hc : (decide (q.2 = F.sh sk q.1) && decide (q.1 = Y)) = true := by
            rw [hq]; simp
          rw [if_pos hc] at hn
          exact (kemOI_flag F K H qh qd sk Y _ _ _ _).2 (by simp) hn
        · rw [hH q hq]; exact ih _ _ _ _ hn
      · simp only [OComp.run, kemOI, hu, if_false] at hn ⊢; exact ih _ _ _ _ hn
    · by_cases hv : v < qd
      · simp only [OComp.run, kemOI, hv, if_true] at hn ⊢
        by_cases hY : Yh = Y
        · simp only [if_pos hY] at hn ⊢; exact ih _ _ _ _ hn
        · have e : H2 (Yh, F.sh sk Yh) = H (Yh, F.sh sk Yh) :=
            hH _ (fun h => hY (congrArg Prod.fst h))
          rw [e]; exact ih _ _ _ _ hn
      · simp only [OComp.run, kemOI, hv, if_false] at hn ⊢; exact ih _ _ _ _ hn

theorem sim_kemH (qh qd : ℕ) (h : G × F.Z → K) (h' : G → K) (sk : F.S) (Y : G) {α : Type}
    (c : OComp (KQ F) (Option K) α) (u v : ℕ) (f : Option F.Z) :
    (OComp.sim (kemH F K qh qd h h' Y) c ((u, v), f)).run (stO F qh sk) u =
      (c.run (kemOI F K (patchH F h h' sk) qh qd sk Y) ((u, v), f),
        (c.run (kemOI F K (patchH F h h' sk) qh qd sk Y) ((u, v), f)).2.1.1) := by
  induction c generalizing u v f with
  | ret a => rfl
  | query q k ih =>
    rw [sim_query_run, run_query]
    rcases q with q | Yh
    · by_cases hu : u < qh
      · have step : (kemH F K qh qd h h' Y ((u, v), f) (.inl q)).run (stO F qh sk) u =
            ((some (patchH F h h' sk q), ((u + 1, v),
              if decide (q.2 = F.sh sk q.1) && decide (q.1 = Y) then some q.2 else f)),
              u + 1) := by
          simp [kemH, hu, OComp.run, stO, patchH]
        have step2 : kemOI F K (patchH F h h' sk) qh qd sk Y ((u, v), f) (.inl q) =
            (some (patchH F h h' sk q), ((u + 1, v),
              if decide (q.2 = F.sh sk q.1) && decide (q.1 = Y) then some q.2 else f)) := by
          simp [kemOI, hu]
        rw [step, step2]; exact ih _ _ _ _
      · have step : (kemH F K qh qd h h' Y ((u, v), f) (.inl q)).run (stO F qh sk) u =
            ((none, ((u, v), f)), u) := by
          simp [kemH, hu, OComp.run]
        have step2 : kemOI F K (patchH F h h' sk) qh qd sk Y ((u, v), f) (.inl q) =
            (none, ((u, v), f)) := by
          simp [kemOI, hu]
        rw [step, step2]; exact ih _ _ _ _
    · by_cases hv : v < qd
      · have step : (kemH F K qh qd h h' Y ((u, v), f) (.inr Yh)).run (stO F qh sk) u =
            ((if Yh = Y then none else some (h' Yh), ((u, v + 1), f)), u) := by
          simp [kemH, hv, OComp.run]
        have step2 : kemOI F K (patchH F h h' sk) qh qd sk Y ((u, v), f) (.inr Yh) =
            (if Yh = Y then none else some (h' Yh), ((u, v + 1), f)) := by
          simp [kemOI, hv, patchH]
        rw [step, step2]; exact ih _ _ _ _
      · have step : (kemH F K qh qd h h' Y ((u, v), f) (.inr Yh)).run (stO F qh sk) u =
            ((none, ((u, v), f)), u) := by
          simp [kemH, hv, OComp.run]
        have step2 : kemOI F K (patchH F h h' sk) qh qd sk Y ((u, v), f) (.inr Yh) =
            (none, ((u, v), f)) := by
          simp [kemOI, hv]
        rw [step, step2]; exact ih _ _ _ _

theorem kemRed_out (qh qd : ℕ) (A : OAdv (F.P × G × K) (KQ F) (Option K) Bool) (ω : A.Ω)
    (h : G × F.Z → K) (h' : G → K) (k : K) (sk : F.S) (pk : F.P) (Y : G) :
    (((kemRed F K qh qd A).comp (ω, h, h', k) (pk, Y)).run (stO F qh sk) 0).1 =
      ((A.comp ω (pk, Y, k)).run (kemOI F K (patchH F h h' sk) qh qd sk Y)
        ((0, 0), none)).2.2.getD F.z0 := by
  show (((OComp.sim (kemH F K qh qd h h' Y) (A.comp ω (pk, Y, k)) ((0, 0), none)).bind
    (fun r => .ret (r.2.2.getD F.z0))).run (stO F qh sk) 0).1 = _
  rw [run_bind, sim_kemH]
  rfl

theorem kemOut_true (g : G) (qh qd : ℕ) (A : OAdv (F.P × G × K) (KQ F) (Option K) Bool)
    (ω : A.Ω) (sk : F.S) (y : Zq G) (H : G × F.Z → K) (k : K) :
    kemOut F K g qh qd A true (ω, sk, y, H, k) =
      ((A.comp ω (F.pk sk, pw g y, k)).run (kemO F K H qh qd sk (pw g y)) (0, 0)).1 := rfl

theorem kemOut_false_swap (g : G) (qh qd : ℕ)
    (A : OAdv (F.P × G × K) (KQ F) (Option K) Bool)
    (ω : A.Ω) (sk : F.S) (y : Zq G) (H : G × F.Z → K) (k : K) :
    kemOut F K g qh qd A false (swapEquiv g F K A.Ω (ω, sk, y, H, k)) =
      ((A.comp ω (F.pk sk, pw g y, k)).run
        (kemO F K (Function.update H (pw g y, F.sh sk (pw g y)) k) qh qd sk (pw g y))
        (0, 0)).1 := by
  simp [kemOut, swapEquiv]

theorem kem_generic (g : G) (qh qd : ℕ) (A : OAdv (F.P × G × K) (KQ F) (Option K) Bool) :
    advKEM F K g qh qd A ≤ advStrong g F qh (kemRed F K qh qd A) := by
  rcases isEmpty_or_nonempty K with hK | hK
  · unfold advKEM
    rw [prob_empty, prob_empty]
    rw [sub_zero, abs_zero]
    exact prob_nonneg _
  let Bad : A.Ω × F.S × Zq G × (G × F.Z → K) × K → Prop := fun w =>
    ((A.comp w.1 (F.pk w.2.1, pw g w.2.2.1, w.2.2.2.2)).run
      (kemOI F K w.2.2.2.1 qh qd w.2.1 (pw g w.2.2.1)) ((0, 0), none)).2.2 ≠ none
  have hA : prob (fun w => kemOut F K g qh qd A false w = true) =
      prob (fun w => kemOut F K g qh qd A false (swapEquiv g F K A.Ω w) = true) :=
    (prob_equiv (swapEquiv g F K A.Ω) (fun w => kemOut F K g qh qd A false w = true)).symm
  have hB : ∀ w, (kemOut F K g qh qd A false (swapEquiv g F K A.Ω w) = true ↔
      kemOut F K g qh qd A true w = true) ∨ Bad w := by
    rintro ⟨ω, sk, y, H, k⟩
    by_cases hb : Bad (ω, sk, y, H, k)
    · exact Or.inr hb
    · left
      have hn : ((A.comp ω (F.pk sk, pw g y, k)).run
          (kemOI F K H qh qd sk (pw g y)) ((0, 0), none)).2.2 = none := not_not.mp hb
      rw [kemOut_false_swap, kemOut_true,
        ← kemOI_proj F K _ qh qd sk (pw g y) _ 0 0 none,
        ← kemOI_proj F K H qh qd sk (pw g y) _ 0 0 none,
        kemOI_until_bad F K qh qd sk (pw g y) H _
          (fun q hq => Function.update_of_ne hq _ _) _ 0 0 none hn]
  have hC := prob_abs_sub_le hB
  unfold advKEM
  rw [hA]
  refine hC.trans ?_
  calc prob Bad
      = prob (fun p : (A.Ω × F.S × Zq G × (G × F.Z → K) × K) × (G → K) => Bad p.1) :=
        (prob_fst Bad).symm
    _ = prob (fun w' => Bad (kemEquiv F K A.Ω w').1) :=
        (prob_equiv (kemEquiv F K A.Ω) _).symm
    _ ≤ advStrong g F qh (kemRed F K qh qd A) := by
        unfold advStrong
        apply prob_mono
        rintro ⟨⟨ω, h, h', k⟩, sk, y⟩ hbad
        have hbad' : ((A.comp ω (F.pk sk, pw g y, k)).run
            (kemOI F K (patchH F h h' sk) qh qd sk (pw g y)) ((0, 0), none)).2.2 ≠ none := hbad
        show (((kemRed F K qh qd A).comp (ω, h, h', k) (F.pk sk, pw g y)).run
          (stO F qh sk) 0).1 = F.sh sk (pw g y)
        rw [kemRed_out]
        rcases (kemOI_flag F K (patchH F h h' sk) qh qd sk (pw g y)
          (A.comp ω (F.pk sk, pw g y, k)) 0 0 none).1 with h1 | h1
        · exact absurd h1 hbad'
        · rw [h1]; rfl

end KEM

end CityTwinDH.PSol

-- ===== Pke =====
namespace CityTwinDH.PSol

set_option linter.unusedSectionVars false

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

/-- Key function of the intermediate game: `k` at `Y`, the hashed secret elsewhere. -/
def kfG1 (F : Fam G) {K : Type} (H : G × F.Z → K) (k : K) (sk : F.S) (Y : G) : G → K :=
  fun Yh => if Yh = Y then k else H (Yh, F.sh sk Yh)

theorem kf_update (F : Fam G) {K : Type} (H : G × F.Z → K) (k : K) (sk : F.S) (Y : G) :
    (fun Yh => Function.update H (Y, F.sh sk Y) k (Yh, F.sh sk Yh)) = kfG1 F H k sk Y := by
  funext Yh
  unfold kfG1
  by_cases h : Yh = Y
  · subst h; simp
  · rw [if_neg h, Function.update_of_ne]
    intro h'
    exact h (congrArg Prod.fst h')

theorem kf_patch (F : Fam G) {K : Type} (h : G × F.Z → K) (h' : G → K) (k : K) (sk : F.S)
    (Y : G) :
    kfG1 F (patchH F h h' sk) k sk Y = fun Yh => if Yh = Y then k else h' Yh := by
  funext Yh
  simp [kfG1, patchH]

def dropK (F : Fam G) (K : Type) (Ω : Type) :
    Ω × F.S × Zq G × (G × F.Z → K) × K ≃ (Ω × F.S × Zq G × (G × F.Z → K)) × K :=
  ⟨fun w => ((w.1, w.2.1, w.2.2.1, w.2.2.2.1), w.2.2.2.2),
    fun p => (p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2, p.2), fun _ => rfl, fun _ => rfl⟩

def pkeEquiv (F : Fam G) (K : Type) (Ω : Type) :
    (Ω × Bool × (G × F.Z → K) × (G → K) × K) × F.S × Zq G ≃
      Bool × ((Ω × F.S × Zq G × (G × F.Z → K) × K) × (G → K)) where
  toFun p := (p.1.2.1, ((p.1.1, p.2.1, p.2.2,
    (patchCore F K p.2.1 (p.1.2.2.1, p.1.2.2.2.1)).1, p.1.2.2.2.2),
    (patchCore F K p.2.1 (p.1.2.2.1, p.1.2.2.2.1)).2))
  invFun q := ((q.2.1.1, q.1, ((patchCore F K q.2.1.2.1).symm (q.2.1.2.2.2.1, q.2.2)).1,
    ((patchCore F K q.2.1.2.1).symm (q.2.1.2.2.2.1, q.2.2)).2, q.2.1.2.2.2.2),
    q.2.1.2.1, q.2.1.2.2.1)
  left_inv := by rintro ⟨⟨ω, b, h, h', k⟩, sk, y⟩; simp
  right_inv := by rintro ⟨b, ⟨ω, sk, y, H, k⟩, t⟩; simp

section PKE

variable (F : Fam G) {K : Type} [Fintype K] (D : SE K)

/-- The PKE oracle with separate hash function `Hh` and key function `kf`, instrumented
with the "challenge point was hashed" flag. -/
def pkeOI (Hh : G × F.Z → K) (kf : G → K) (qh qd : ℕ) (sk : F.S) (Y : G) (b : Bool) :
    (Option D.C × ℕ × ℕ) × Option F.Z → PQ F D →
      PR G D × ((Option D.C × ℕ × ℕ) × Option F.Z)
  | ((none, u, v), f), .inl mm =>
    (.inl (some (Y, D.enc (kf Y) (if b then mm.2 else mm.1))),
      ((some (D.enc (kf Y) (if b then mm.2 else mm.1)), u, v), f))
  | ((some c, u, v), f), .inl _ => (.inl none, ((some c, u, v), f))
  | ((ch, u, v), f), .inr (.inl q) =>
    if u < qh then (.inr (.inl (some (Hh q))), ((ch, u + 1, v),
      if decide (q.2 = F.sh sk q.1) && decide (q.1 = Y) then some q.2 else f))
    else (.inr (.inl none), ((ch, u, v), f))
  | ((ch, u, v), f), .inr (.inr c) =>
    if v < qd then
      (.inr (.inr (if ch = some c.2 ∧ c.1 = Y then none else D.dec (kf c.1) c.2)),
        ((ch, u, v + 1), f))
    else (.inr (.inr none), ((ch, u, v), f))

theorem pkeOI_proj (H : G × F.Z → K) (qh qd : ℕ) (sk : F.S) (Y : G) (b : Bool) {α : Type}
    (c : OComp (PQ F D) (PR G D) α) (ch : Option D.C) (u v : ℕ) (f : Option F.Z) :
    (c.run (pkeOI F D H (fun Yh => H (Yh, F.sh sk Yh)) qh qd sk Y b) ((ch, u, v), f)).1 =
      (c.run (pkeO F D H qh qd sk Y b) (ch, u, v)).1 := by
  induction c generalizing ch u v f with
  | ret a => rfl
  | query q k ih =>
    rcases q with mm | q | c
    · cases ch with
      | none => simp only [OComp.run, pkeOI, pkeO]; exact ih _ _ _ _ _
      | some c0 => simp only [OComp.run, pkeOI, pkeO]; exact ih _ _ _ _ _
    · by_cases hu : u < qh
      · simp only [OComp.run, pkeOI, pkeO, hu, if_true]; exact ih _ _ _ _ _
      · simp only [OComp.run, pkeOI, pkeO, hu, if_false]; exact ih _ _ _ _ _
    · by_cases hv : v < qd
      · simp only [OComp.run, pkeOI, pkeO, hv, if_true]; exact ih _ _ _ _ _
      · simp only [OComp.run, pkeOI, pkeO, hv, if_false]; exact ih _ _ _ _ _

theorem pkeOI_flag (Hh : G × F.Z → K) (kf : G → K) (qh qd : ℕ) (sk : F.S) (Y : G) (b : Bool)
    {α : Type} (c : OComp (PQ F D) (PR G D) α) (ch : Option D.C) (u v : ℕ) (f : Option F.Z) :
    ((c.run (pkeOI F D Hh kf qh qd sk Y b) ((ch, u, v), f)).2.2 = f ∨
      (c.run (pkeOI F D Hh kf qh qd sk Y b) ((ch, u, v), f)).2.2 = some (F.sh sk Y)) ∧
    (f ≠ none → (c.run (pkeOI F D Hh kf qh qd sk Y b) ((ch, u, v), f)).2.2 ≠ none) := by
  induction c generalizing ch u v f with
  | ret a => exact ⟨Or.inl rfl, fun h => h⟩
  | query q k ih =>
    rcases q with mm | q | c
    · cases ch with
      | none => simp only [OComp.run, pkeOI]; exact ih _ _ _ _ _
      | some c0 => simp only [OComp.run, pkeOI]; exact ih _ _ _ _ _
    · by_cases hu : u < qh
      · simp only [OComp.run, pkeOI, hu, if_true]
        by_cases hc : (decide (q.2 = F.sh sk q.1) && decide (q.1 = Y)) = true
        · have hc' := hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
          obtain ⟨h1, h2⟩ := hc'
          rw [if_pos hc]
          have ih' := ih (.inr (.inl (some (Hh q)))) ch (u + 1) v (some q.2)
          refine ⟨Or.inr ?_, fun _ => ih'.2 (by simp)⟩
          rcases ih'.1 with h3 | h3
          · rw [h3, h1, h2]
          · exact h3
        · rw [if_neg hc]; exact ih _ _ _ _ _
      · simp only [OComp.run, pkeOI, hu, if_false]; exact ih _ _ _ _ _
    · by_cases hv : v < qd
      · simp only [OComp.run, pkeOI, hv, if_true]; exact ih _ _ _ _ _
      · simp only [OComp.run, pkeOI, hv, if_false]; exact ih _ _ _ _ _

theorem pkeOI_until_bad (kf : G → K) (qh qd : ℕ) (sk : F.S) (Y : G) (b : Bool)
    (Hh Hh2 : G × F.Z → K) (hH : ∀ q, q ≠ (Y, F.sh sk Y) → Hh2 q = Hh q) {α : Type}
    (c : OComp (PQ F D) (PR G D) α) (ch : Option D.C) (u v : ℕ) (f : Option F.Z)
    (hn : (c.run (pkeOI F D Hh kf qh qd sk Y b) ((ch, u, v), f)).2.2 = none) :
    c.run (pkeOI F D Hh2 kf qh qd sk Y b) ((ch, u, v), f) =
      c.run (pkeOI F D Hh kf qh qd sk Y b) ((ch, u, v), f) := by
  induction c generalizing ch u v f with
  | ret a => rfl
  | query q k ih =>
    rcases q with mm | q | c
    · cases ch with
      | none => simp only [OComp.run, pkeOI] at hn ⊢; exact ih _ _ _ _ _ hn
      | some c0 => simp only [OComp.run, pkeOI] at hn ⊢; exact ih _ _ _ _ _ hn
    · by_cases hu : u < qh
      · simp only [OComp.run, pkeOI, hu, if_true] at hn ⊢
        by_cases hq : q = (Y, F.sh sk Y)
        · exfalso
          have hc : (decide (q.2 = F.sh sk q.1) && decide (q.1 = Y)) = true := by
            rw [hq]; simp
          rw [if_pos hc] at hn
          exact (pkeOI_flag F D Hh kf qh qd sk Y b _ _ _ _ _).2 (by simp) hn
        · rw [hH q hq]; exact ih _ _ _ _ _ hn
      · simp only [OComp.run, pkeOI, hu, if_false] at hn ⊢; exact ih _ _ _ _ _ hn
    · by_cases hv : v < qd
      · simp only [OComp.run, pkeOI, hv, if_true] at hn ⊢; exact ih _ _ _ _ _ hn
      · simp only [OComp.run, pkeOI, hv, if_false] at hn ⊢; exact ih _ _ _ _ _ hn

theorem sim_pkeH (qh qd : ℕ) (b : Bool) (h : G × F.Z → K) (h' : G → K) (k : K) (sk : F.S)
    (Y : G) {α : Type} (c : OComp (PQ F D) (PR G D) α) (ch : Option D.C) (u v : ℕ)
    (f : Option F.Z) :
    (OComp.sim (pkeH F D qh qd b h h' k Y) c ((ch, u, v), f)).run (stO F qh sk) u =
      (c.run (pkeOI F D (patchH F h h' sk) (fun Yh => if Yh = Y then k else h' Yh)
          qh qd sk Y b) ((ch, u, v), f),
        (c.run (pkeOI F D (patchH F h h' sk) (fun Yh => if Yh = Y then k else h' Yh)
          qh qd sk Y b) ((ch, u, v), f)).2.1.2.1) := by
  induction c generalizing ch u v f with
  | ret a => rfl
  | query q kk ih =>
    rw [sim_query_run, run_query]
    rcases q with mm | q | c
    · cases ch with
      | none =>
        have step : (pkeH F D qh qd b h h' k Y ((none, u, v), f) (.inl mm)).run
            (stO F qh sk) u =
            ((.inl (some (Y, D.enc k (if b then mm.2 else mm.1))),
              ((some (D.enc k (if b then mm.2 else mm.1)), u, v), f)), u) := rfl
        have step2 : pkeOI F D (patchH F h h' sk) (fun Yh => if Yh = Y then k else h' Yh)
            qh qd sk Y b ((none, u, v), f) (.inl mm) =
            (.inl (some (Y, D.enc k (if b then mm.2 else mm.1))),
              ((some (D.enc k (if b then mm.2 else mm.1)), u, v), f)) := by
          simp [pkeOI]
        rw [step, step2]; exact ih _ _ _ _ _
      | some c0 =>
        have step : (pkeH F D qh qd b h h' k Y ((some c0, u, v), f) (.inl mm)).run
            (stO F qh sk) u = ((.inl none, ((some c0, u, v), f)), u) := rfl
        have step2 : pkeOI F D (patchH F h h' sk) (fun Yh => if Yh = Y then k else h' Yh)
            qh qd sk Y b ((some c0, u, v), f) (.inl mm) =
            (.inl none, ((some c0, u, v), f)) := rfl
        rw [step, step2]; exact ih _ _ _ _ _
    · by_cases hu : u < qh
      · have step : (pkeH F D qh qd b h h' k Y ((ch, u, v), f) (.inr (.inl q))).run
            (stO F qh sk) u =
            ((.inr (.inl (some (patchH F h h' sk q))), ((ch, u + 1, v),
              if decide (q.2 = F.sh sk q.1) && decide (q.1 = Y) then some q.2 else f)),
              u + 1) := by
          simp [pkeH, hu, OComp.run, stO, patchH]
        have step2 : pkeOI F D (patchH F h h' sk) (fun Yh => if Yh = Y then k else h' Yh)
            qh qd sk Y b ((ch, u, v), f) (.inr (.inl q)) =
            (.inr (.inl (some (patchH F h h' sk q))), ((ch, u + 1, v),
              if decide (q.2 = F.sh sk q.1) && decide (q.1 = Y) then some q.2 else f)) := by
          simp [pkeOI, hu]
        rw [step, step2]; exact ih _ _ _ _ _
      · have step : (pkeH F D qh qd b h h' k Y ((ch, u, v), f) (.inr (.inl q))).run
            (stO F qh sk) u = ((.inr (.inl none), ((ch, u, v), f)), u) := by
          simp [pkeH, hu, OComp.run]
        have step2 : pkeOI F D (patchH F h h' sk) (fun Yh => if Yh = Y then k else h' Yh)
            qh qd sk Y b ((ch, u, v), f) (.inr (.inl q)) =
            (.inr (.inl none), ((ch, u, v), f)) := by
          simp [pkeOI, hu]
        rw [step, step2]; exact ih _ _ _ _ _
    · by_cases hv : v < qd
      · have step : (pkeH F D qh qd b h h' k Y ((ch, u, v), f) (.inr (.inr c))).run
            (stO F qh sk) u =
            ((.inr (.inr (if ch = some c.2 ∧ c.1 = Y then none
              else D.dec (if c.1 = Y then k else h' c.1) c.2)), ((ch, u, v + 1), f)), u) := by
          simp [pkeH, hv, OComp.run]
        have step2 : pkeOI F D (patchH F h h' sk) (fun Yh => if Yh = Y then k else h' Yh)
            qh qd sk Y b ((ch, u, v), f) (.inr (.inr c)) =
            (.inr (.inr (if ch = some c.2 ∧ c.1 = Y then none
              else D.dec (if c.1 = Y then k else h' c.1) c.2)), ((ch, u, v + 1), f)) := by
          simp [pkeOI, hv]
        rw [step, step2]; exact ih _ _ _ _ _
      · have step : (pkeH F D qh qd b h h' k Y ((ch, u, v), f) (.inr (.inr c))).run
            (stO F qh sk) u = ((.inr (.inr none), ((ch, u, v), f)), u) := by
          simp [pkeH, hv, OComp.run]
        have step2 : pkeOI F D (patchH F h h' sk) (fun Yh => if Yh = Y then k else h' Yh)
            qh qd sk Y b ((ch, u, v), f) (.inr (.inr c)) =
            (.inr (.inr none), ((ch, u, v), f)) := by
          simp [pkeOI, hv]
        rw [step, step2]; exact ih _ _ _ _ _

theorem sim_seH (qh qd : ℕ) (sk : F.S) (H : G × F.Z → K) (Y : G) (k : K) (b : Bool)
    {α : Type} (c : OComp (PQ F D) (PR G D) α) (ch : Option D.C) (u v v' : ℕ)
    (f : Option F.Z) (hv' : v' ≤ v) :
    ((OComp.sim (seH F D qh qd sk H Y) c (ch, u, v)).run (seO D qd k b) (ch, v')).1.1 =
      (c.run (pkeOI F D H (kfG1 F H k sk Y) qh qd sk Y b) ((ch, u, v), f)).1 := by
  induction c generalizing ch u v v' f with
  | ret a => rfl
  | query q kk ih =>
    rw [sim_query_run, run_query]
    rcases q with mm | q | c
    · cases ch with
      | none =>
        have step : (seH F D qh qd sk H Y (none, u, v) (.inl mm)).run (seO D qd k b)
            (none, v') =
            ((.inl (some (Y, D.enc k (if b then mm.2 else mm.1))),
              (some (D.enc k (if b then mm.2 else mm.1)), u, v)),
              (some (D.enc k (if b then mm.2 else mm.1)), v')) := rfl
        have step2 : pkeOI F D H (kfG1 F H k sk Y) qh qd sk Y b ((none, u, v), f) (.inl mm) =
            (.inl (some (Y, D.enc k (if b then mm.2 else mm.1))),
              ((some (D.enc k (if b then mm.2 else mm.1)), u, v), f)) := by
          simp [pkeOI, kfG1]
        rw [step, step2]; exact ih _ _ _ _ _ _ hv'
      | some c0 =>
        have step : (seH F D qh qd sk H Y (some c0, u, v) (.inl mm)).run (seO D qd k b)
            (some c0, v') = ((.inl none, (some c0, u, v)), (some c0, v')) := rfl
        have step2 : pkeOI F D H (kfG1 F H k sk Y) qh qd sk Y b ((some c0, u, v), f)
            (.inl mm) = (.inl none, ((some c0, u, v), f)) := rfl
        rw [step, step2]; exact ih _ _ _ _ _ _ hv'
    · by_cases hu : u < qh
      · have step : (seH F D qh qd sk H Y (ch, u, v) (.inr (.inl q))).run (seO D qd k b)
            (ch, v') = ((.inr (.inl (some (H q))), (ch, u + 1, v)), (ch, v')) := by
          simp [seH, hu, OComp.run]
        have step2 : pkeOI F D H (kfG1 F H k sk Y) qh qd sk Y b ((ch, u, v), f)
            (.inr (.inl q)) = (.inr (.inl (some (H q))), ((ch, u + 1, v),
              if decide (q.2 = F.sh sk q.1) && decide (q.1 = Y) then some q.2 else f)) := by
          simp [pkeOI, hu]
        rw [step, step2]; exact ih _ _ _ _ _ _ hv'
      · have step : (seH F D qh qd sk H Y (ch, u, v) (.inr (.inl q))).run (seO D qd k b)
            (ch, v') = ((.inr (.inl none), (ch, u, v)), (ch, v')) := by
          simp [seH, hu, OComp.run]
        have step2 : pkeOI F D H (kfG1 F H k sk Y) qh qd sk Y b ((ch, u, v), f)
            (.inr (.inl q)) = (.inr (.inl none), ((ch, u, v), f)) := by
          simp [pkeOI, hu]
        rw [step, step2]; exact ih _ _ _ _ _ _ hv'
    · by_cases hv : v < qd
      · by_cases h1 : ch = some c.2 ∧ c.1 = Y
        · have step : (seH F D qh qd sk H Y (ch, u, v) (.inr (.inr c))).run (seO D qd k b)
              (ch, v') = ((.inr (.inr none), (ch, u, v + 1)), (ch, v')) := by
            simp [seH, hv, h1.1, h1.2, OComp.run]
          have step2 : pkeOI F D H (kfG1 F H k sk Y) qh qd sk Y b ((ch, u, v), f)
              (.inr (.inr c)) = (.inr (.inr none), ((ch, u, v + 1), f)) := by
            simp [pkeOI, hv, h1.1, h1.2]
          rw [step, step2]; exact ih _ _ _ _ _ _ (Nat.le_succ_of_le hv')
        · by_cases h2 : c.1 = Y
          · have h3 : ¬ ch = some c.2 := fun h => h1 ⟨h, h2⟩
            have hv2 : v' < qd := lt_of_le_of_lt hv' hv
            have step : (seH F D qh qd sk H Y (ch, u, v) (.inr (.inr c))).run (seO D qd k b)
                (ch, v') = ((.inr (.inr (D.dec k c.2)), (ch, u, v + 1)), (ch, v' + 1)) := by
              simp [seH, hv, h2, h3, OComp.run, seO, hv2]
            have step2 : pkeOI F D H (kfG1 F H k sk Y) qh qd sk Y b ((ch, u, v), f)
                (.inr (.inr c)) = (.inr (.inr (D.dec k c.2)), ((ch, u, v + 1), f)) := by
              simp [pkeOI, hv, h2, h3, kfG1]
            rw [step, step2]; exact ih _ _ _ _ _ _ (Nat.succ_le_succ hv')
          · have step : (seH F D qh qd sk H Y (ch, u, v) (.inr (.inr c))).run (seO D qd k b)
                (ch, v') = ((.inr (.inr (D.dec (H (c.1, F.sh sk c.1)) c.2)), (ch, u, v + 1)),
                  (ch, v')) := by
              simp [seH, hv, h2, OComp.run]
            have step2 : pkeOI F D H (kfG1 F H k sk Y) qh qd sk Y b ((ch, u, v), f)
                (.inr (.inr c)) =
                (.inr (.inr (D.dec (H (c.1, F.sh sk c.1)) c.2)), ((ch, u, v + 1), f)) := by
              simp [pkeOI, hv, h2, kfG1]
            rw [step, step2]; exact ih _ _ _ _ _ _ (Nat.le_succ_of_le hv')
      · have step : (seH F D qh qd sk H Y (ch, u, v) (.inr (.inr c))).run (seO D qd k b)
            (ch, v') = ((.inr (.inr none), (ch, u, v)), (ch, v')) := by
          simp [seH, hv, OComp.run]
        have step2 : pkeOI F D H (kfG1 F H k sk Y) qh qd sk Y b ((ch, u, v), f)
            (.inr (.inr c)) = (.inr (.inr none), ((ch, u, v), f)) := by
          simp [pkeOI, hv]
        rw [step, step2]; exact ih _ _ _ _ _ _ hv'

/-- The instrumented run of the intermediate game `G₁^b` on coins `(ω, sk, y, H, k)`. -/
def pkeRunI (g : G) (qh qd : ℕ) (A : OAdv F.P (PQ F D) (PR G D) Bool) (b : Bool)
    (w : A.Ω × F.S × Zq G × (G × F.Z → K) × K) :
    Bool × ((Option D.C × ℕ × ℕ) × Option F.Z) :=
  (A.comp w.1 (F.pk w.2.1)).run
    (pkeOI F D w.2.2.2.1 (kfG1 F w.2.2.2.1 w.2.2.2.2 w.2.1 (pw g w.2.2.1)) qh qd w.2.1
      (pw g w.2.2.1) b) ((none, 0, 0), none)

def pkeBad (g : G) (qh qd : ℕ) (A : OAdv F.P (PQ F D) (PR G D) Bool) (b : Bool)
    (w : A.Ω × F.S × Zq G × (G × F.Z → K) × K) : Prop :=
  (pkeRunI F D g qh qd A b w).2.2 ≠ none

def pkeBadB (g : G) (qh qd : ℕ) (A : OAdv F.P (PQ F D) (PR G D) Bool)
    (q : Bool × ((A.Ω × F.S × Zq G × (G × F.Z → K) × K) × (G → K))) : Prop :=
  pkeBad F D g qh qd A q.1 q.2.1

theorem pkeOut_swap [Nonempty K] (g : G) (qh qd : ℕ) (A : OAdv F.P (PQ F D) (PR G D) Bool)
    (b : Bool) :
    prob (fun w => pkeOut F D g qh qd A b w = true) =
      prob (fun w : A.Ω × F.S × Zq G × (G × F.Z → K) × K =>
        pkeOut F D g qh qd A b (dropK F K A.Ω (swapEquiv g F K A.Ω w)).1 = true) := by
  have h1 := prob_fst (T := K)
    (fun w : A.Ω × F.S × Zq G × (G × F.Z → K) => pkeOut F D g qh qd A b w = true)
  have h2 := prob_equiv (dropK F K A.Ω)
    (fun p : (A.Ω × F.S × Zq G × (G × F.Z → K)) × K => pkeOut F D g qh qd A b p.1 = true)
  have h3 := prob_equiv (swapEquiv g F K A.Ω)
    (fun w : A.Ω × F.S × Zq G × (G × F.Z → K) × K =>
      pkeOut F D g qh qd A b (dropK F K A.Ω w).1 = true)
  exact (h1.symm.trans h2.symm).trans h3.symm

theorem pke_until_bad (g : G) (qh qd : ℕ) (A : OAdv F.P (PQ F D) (PR G D) Bool) (b : Bool)
    (w : A.Ω × F.S × Zq G × (G × F.Z → K) × K) :
    (pkeOut F D g qh qd A b (dropK F K A.Ω (swapEquiv g F K A.Ω w)).1 = true ↔
      (pkeRunI F D g qh qd A b w).1 = true) ∨ pkeBad F D g qh qd A b w := by
  obtain ⟨ω, sk, y, H, k⟩ := w
  by_cases hb : pkeBad F D g qh qd A b (ω, sk, y, H, k)
  · exact Or.inr hb
  · left
    have hn : ((A.comp ω (F.pk sk)).run
        (pkeOI F D H (kfG1 F H k sk (pw g y)) qh qd sk (pw g y) b) ((none, 0, 0), none)).2.2 =
        none := not_not.mp hb
    have e : pkeOut F D g qh qd A b
        (dropK F K A.Ω (swapEquiv g F K A.Ω (ω, sk, y, H, k))).1 =
        (pkeRunI F D g qh qd A b (ω, sk, y, H, k)).1 := by
      show ((A.comp ω (F.pk sk)).run
        (pkeO F D (Function.update H (pw g y, F.sh sk (pw g y)) k) qh qd sk (pw g y) b)
        (none, 0, 0)).1 =
        ((A.comp ω (F.pk sk)).run
          (pkeOI F D H (kfG1 F H k sk (pw g y)) qh qd sk (pw g y) b) ((none, 0, 0), none)).1
      rw [← pkeOI_proj F D _ qh qd sk (pw g y) b _ none 0 0 none, kf_update,
        pkeOI_until_bad F D (kfG1 F H k sk (pw g y)) qh qd sk (pw g y) b H _
          (fun q hq => Function.update_of_ne hq _ _) _ none 0 0 none hn]
    rw [e]

theorem pkeRed_out (qh qd : ℕ) (A : OAdv F.P (PQ F D) (PR G D) Bool) (ω : A.Ω) (b : Bool)
    (h : G × F.Z → K) (h' : G → K) (k : K) (sk : F.S) (pk : F.P) (Y : G) :
    (((pkeRed F D qh qd A).comp (ω, b, h, h', k) (pk, Y)).run (stO F qh sk) 0).1 =
      ((A.comp ω pk).run (pkeOI F D (patchH F h h' sk) (fun Yh => if Yh = Y then k else h' Yh)
        qh qd sk Y b) ((none, 0, 0), none)).2.2.getD F.z0 := by
  show (((OComp.sim (pkeH F D qh qd b h h' k Y) (A.comp ω pk) ((none, 0, 0), none)).bind
    (fun r => .ret (r.2.2.getD F.z0))).run (stO F qh sk) 0).1 = _
  rw [run_bind, sim_pkeH]
  rfl

theorem pke_bad_le [Nonempty K] (g : G) (qh qd : ℕ) (A : OAdv F.P (PQ F D) (PR G D) Bool) :
    prob (pkeBad F D g qh qd A false) + prob (pkeBad F D g qh qd A true) ≤
      2 * advStrong g F qh (pkeRed F D qh qd A) := by
  have hE := prob_equiv (pkeEquiv F K A.Ω) (pkeBadB F D g qh qd A)
  have hb := prob_bool (pkeBadB F D g qh qd A)
  have hf0 : prob (fun w : (A.Ω × F.S × Zq G × (G × F.Z → K) × K) × (G → K) =>
      pkeBadB F D g qh qd A (false, w)) = prob (pkeBad F D g qh qd A false) :=
    prob_fst (pkeBad F D g qh qd A false)
  have hf1 : prob (fun w : (A.Ω × F.S × Zq G × (G × F.Z → K) × K) × (G → K) =>
      pkeBadB F D g qh qd A (true, w)) = prob (pkeBad F D g qh qd A true) :=
    prob_fst (pkeBad F D g qh qd A true)
  have hm : prob (fun p => pkeBadB F D g qh qd A (pkeEquiv F K A.Ω p)) ≤
      advStrong g F qh (pkeRed F D qh qd A) := by
    unfold advStrong
    apply prob_mono
    rintro ⟨⟨ω, b, h, h', k⟩, sk, y⟩ hbad
    have hbad' : ((A.comp ω (F.pk sk)).run
        (pkeOI F D (patchH F h h' sk) (kfG1 F (patchH F h h' sk) k sk (pw g y)) qh qd sk
          (pw g y) b) ((none, 0, 0), none)).2.2 ≠ none := hbad
    rw [kf_patch] at hbad'
    show (((pkeRed F D qh qd A).comp (ω, b, h, h', k) (F.pk sk, pw g y)).run
      (stO F qh sk) 0).1 = F.sh sk (pw g y)
    rw [pkeRed_out]
    rcases (pkeOI_flag F D (patchH F h h' sk) (fun Yh => if Yh = pw g y then k else h' Yh)
      qh qd sk (pw g y) b (A.comp ω (F.pk sk)) none 0 0 none).1 with h1 | h1
    · exact absurd h1 hbad'
    · rw [h1]; rfl
  rw [hE, hb, hf0, hf1] at hm
  linarith

theorem seOut_eq (g : G) (qh qd : ℕ) (A : OAdv F.P (PQ F D) (PR G D) Bool) (b : Bool) :
    prob (fun w => seOut D qd (seRed F D g qh qd A) b w = true) =
      prob (fun w : A.Ω × F.S × Zq G × (G × F.Z → K) × K =>
        (pkeRunI F D g qh qd A b w).1 = true) := by
  have h := prob_equiv (dropK F K A.Ω)
    (fun p : (A.Ω × F.S × Zq G × (G × F.Z → K)) × K =>
      seOut D qd (seRed F D g qh qd A) b p = true)
  refine h.symm.trans (prob_congr ?_)
  rintro ⟨ω, sk, y, H, k⟩
  have e : seOut D qd (seRed F D g qh qd A) b (dropK F K A.Ω (ω, sk, y, H, k)) =
      (pkeRunI F D g qh qd A b (ω, sk, y, H, k)).1 := by
    show (((OComp.sim (seH F D qh qd sk H (pw g y)) (A.comp ω (F.pk sk)) (none, 0, 0)).bind
      (fun r => .ret r.1)).run (seO D qd k b) (none, 0)).1 = _
    rw [run_bind]
    exact sim_seH F D qh qd sk H (pw g y) k b (A.comp ω (F.pk sk)) none 0 0 0 none le_rfl
  rw [e]

theorem pke_generic (g : G) (qh qd : ℕ) (A : OAdv F.P (PQ F D) (PR G D) Bool) :
    advPKE F D g qh qd A ≤
      2 * advStrong g F qh (pkeRed F D qh qd A) + advSE D qd (seRed F D g qh qd A) := by
  rcases isEmpty_or_nonempty K with hK | hK
  · have : Nonempty F.Z := ⟨F.z0⟩
    have h0 : advPKE F D g qh qd A = 0 := by
      unfold advPKE
      rw [prob_empty, prob_empty, sub_zero, abs_zero]
    have h1 : 0 ≤ advStrong g F qh (pkeRed F D qh qd A) := prob_nonneg _
    have h2 : 0 ≤ advSE D qd (seRed F D g qh qd A) := abs_nonneg _
    linarith
  have h0 : |prob (fun w => pkeOut F D g qh qd A false w = true) -
      prob (fun w : A.Ω × F.S × Zq G × (G × F.Z → K) × K =>
        (pkeRunI F D g qh qd A false w).1 = true)| ≤ prob (pkeBad F D g qh qd A false) := by
    rw [pkeOut_swap]
    exact prob_abs_sub_le (pke_until_bad F D g qh qd A false)
  have h1 : |prob (fun w => pkeOut F D g qh qd A true w = true) -
      prob (fun w : A.Ω × F.S × Zq G × (G × F.Z → K) × K =>
        (pkeRunI F D g qh qd A true w).1 = true)| ≤ prob (pkeBad F D g qh qd A true) := by
    rw [pkeOut_swap]
    exact prob_abs_sub_le (pke_until_bad F D g qh qd A true)
  have hD := pke_bad_le F D g qh qd A
  unfold advPKE advSE
  rw [seOut_eq F D g qh qd A false, seOut_eq F D g qh qd A true]
  have a0 := abs_le.mp h0
  have a1 := abs_le.mp h1
  have a2 := le_abs_self (prob (fun w : A.Ω × F.S × Zq G × (G × F.Z → K) × K =>
        (pkeRunI F D g qh qd A false w).1 = true) -
      prob (fun w : A.Ω × F.S × Zq G × (G × F.Z → K) × K =>
        (pkeRunI F D g qh qd A true w).1 = true))
  have a3 := neg_abs_le (prob (fun w : A.Ω × F.S × Zq G × (G × F.Z → K) × K =>
        (pkeRunI F D g qh qd A false w).1 = true) -
      prob (fun w : A.Ω × F.S × Zq G × (G × F.Z → K) × K =>
        (pkeRunI F D g qh qd A true w).1 = true))
  rw [abs_le]
  constructor <;> linarith

end PKE

end CityTwinDH.PSol

-- ===== Final =====
namespace CityTwinDH.PSol

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

theorem twin_pke_cca (g : G) (hp : (Fintype.card G).Prime) {K : Type} [Fintype K]
    (D : SE K) (qh qd : ℕ) (A : OAdv (twinFam g).P (PQ (twinFam g) D) (PR G D) Bool) :
    advPKE (twinFam g) D g qh qd A ≤
      2 * advCDH g (twinRed g qh (pkeRed (twinFam g) D qh qd A)) +
        2 * (qh : ℝ) / (Fintype.card G : ℝ) +
        advSE D qd (seRed (twinFam g) D g qh qd A) := by
  have h1 := pke_generic (twinFam g) D g qh qd A
  have h2 := twin_dh g hp qh (pkeRed (twinFam g) D qh qd A)
  rw [mul_div_assoc]
  linarith

end CityTwinDH.PSol

open CityTwinDH in
theorem solution {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] (g : G) (hp : (Fintype.card G).Prime) {K : Type} [Fintype K]
    (D : SE K) (qh qd : ℕ) (A : OAdv (twinFam g).P (PQ (twinFam g) D) (PR G D) Bool) :
    advPKE (twinFam g) D g qh qd A ≤
      2 * advCDH g (twinRed g qh (pkeRed (twinFam g) D qh qd A)) +
        2 * (qh : ℝ) / (Fintype.card G : ℝ) +
        advSE D qd (seRed (twinFam g) D g qh qd A) :=
  CityTwinDH.PSol.twin_pke_cca g hp D qh qd A
