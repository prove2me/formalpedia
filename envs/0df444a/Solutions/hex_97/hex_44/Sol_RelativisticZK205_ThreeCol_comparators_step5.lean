-- Prove2me | solution 1 for RelativisticZK205.ThreeCol.comparators_step5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:55.813551+00:00
-- url     : https://prove2.me/submissions/a3dde302-4fb8-4e18-ba01-2d291e5c6650

import Mathlib
import Definitions.hex_a2.hex_b6.Def_RelativisticZK205_ThreeCol_Simulator

namespace RelativisticZK205.ThreeCol

namespace Wiring
variable {F : BoxFamily}

@[simp] theorem exec_done {X Y A B : Type} (outA : A → X) (outB : B → Y) (a : A) (b : B) :
    (done (F := F) outA outB).exec a b = PMF.pure (outA a, outB b) := by rw [exec]

@[simp] theorem exec_call {X Y A B A' B' : Type} (k : F.K) (inA : A → F.InA k) (inB : B → F.InB k)
    (updA : A → F.OutA k → A') (updB : B → F.OutB k → B') (next : Wiring F X Y A' B') (a : A) (b : B) :
    (call k inA inB updA updB next).exec a b =
      (F.box k (inA a) (inB b)).bind fun o => next.exec (updA a o.1) (updB b o.2) := by rw [exec]

theorem exec_pre {X Y A B A₀ B₀ : Type} (f : A₀ → A) (g : B₀ → B) (w : Wiring F X Y A B)
    (a : A₀) (b : B₀) : (w.pre f g).exec a b = w.exec (f a) (g b) := by
  cases w <;> simp only [pre, exec_done, exec_call] <;> rfl

theorem exec_comp {A B A' B' X Y : Type} (w₁ : Wiring F A' B' A B) (w₂ : Wiring F X Y A' B')
    (a : A) (b : B) : (w₁.comp w₂).exec a b = (w₁.exec a b).bind fun p => w₂.exec p.1 p.2 := by
  induction w₁ generalizing X Y with
  | done outA outB => simp [comp, exec_pre]
  | call k inA inB updA updB next ih =>
    simp only [comp, exec_call, PMF.bind_bind]
    congr 1; funext o; exact ih _ _ _
end Wiring

/-- uniform characterization -/
theorem pmf_eq_uniformOfFinset {α : Type} [Fintype α] (p : PMF α) (S : Finset α)
    (hS : S.Nonempty) (h0 : ∀ x ∉ S, p x = 0) (hc : ∀ x ∈ S, ∀ y ∈ S, p x = p y) :
    p = PMF.uniformOfFinset S hS := by
  have hx₀ : hS.choose ∈ S := hS.choose_spec
  set x₀ := hS.choose
  have hsum : ∑ x, p x = 1 := by
    have := p.tsum_coe
    rwa [tsum_fintype] at this
  have hsum2 : ∑ x, p x = S.card * p x₀ := by
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => h0 x hx)]
    rw [Finset.sum_congr rfl (fun x hx => hc x hx x₀ hx₀)]
    simp
  have hp : p x₀ = (S.card : ENNReal)⁻¹ := by
    rw [hsum2] at hsum
    exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hsum)
  ext x
  rw [PMF.uniformOfFinset_apply]
  by_cases hx : x ∈ S
  · rw [if_pos hx, hc x hx x₀ hx₀, hp]
  · rw [if_neg hx, h0 x hx]

theorem map_apply_injective {α β : Type} (p : PMF α) (f : α → β) (hf : Function.Injective f)
    (a : α) : (p.map f) (f a) = p a := by
  rw [PMF.map_apply]
  rw [tsum_eq_single a]
  · simp
  · intro b hb; simp [Ne.symm (hf.ne hb)]

theorem uniform_map_equiv {α : Type} [Fintype α] [Nonempty α] (e : α ≃ α) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype α := by
  ext x
  rw [show x = e (e.symm x) by simp, map_apply_injective _ _ e.injective]
  simp
theorem prBox_support {a b : Bool} {o : Bool × Bool} (h : o ∈ (prBox a b).support) :
    xor o.1 o.2 = (a && b) := by
  simpa [prBox, PMF.mem_support_uniformOfFinset_iff, prSolutions] using h

@[simp] theorem simFamily_box_pr : simFamily.box SimBox.pr = prBox := rfl
@[simp] theorem simFamily_box_colzk : simFamily.box SimBox.colzk = threeColZK := rfl

theorem exec_call_pr {X Y A B A' B' : Type} (inA : A → Bool) (inB : B → Bool)
    (updA : A → Bool → A') (updB : B → Bool → B') (next : Wiring simFamily X Y A' B') (a : A) (b : B) :
    (Wiring.call (F := simFamily) SimBox.pr inA inB updA updB next).exec a b =
      (prBox (inA a) (inB b)).bind fun o : Bool × Bool => next.exec (updA a o.1) (updB b o.2) :=
  Wiring.exec_call (F := simFamily) SimBox.pr inA inB updA updB next a b

theorem exec_call_colzk {X Y A B A' B' : Type} (inA : A → ColzkIn) (inB : B → ColzkIn)
    (updA : A → ColzkOut → A') (updB : B → ColzkOut → B') (next : Wiring simFamily X Y A' B')
    (a : A) (b : B) :
    (Wiring.call (F := simFamily) SimBox.colzk inA inB updA updB next).exec a b =
      (threeColZK (inA a) (inB b)).bind fun o : ColzkOut × ColzkOut =>
        next.exec (updA a o.1) (updB b o.2) :=
  Wiring.exec_call (F := simFamily) SimBox.colzk inA inB updA updB next a b

theorem cmpStep_exec {C D : Type} (actA : C → Bool) (actB : D → Bool) (k : ℕ) (c : C) (i : ℕ)
    (x : Bool) (d : D) (i' : ℕ) (x' : Bool) :
    (cmpStep actA actB k).exec (c, i, x) (d, i', x') =
      (prBox (if actA c then x else false) (if actB d then bit i' k else false)).bind fun o =>
        (prBox (if actA c then !bit i k else false) (if actB d then x' else false)).bind fun o2 =>
          PMF.pure ((c, i, xor (xor (x && !bit i k) o.1) o2.1),
            (d, i', xor (xor (x' && bit i' k) o.2) o2.2)) := by
  unfold cmpStep
  erw [Wiring.exec_call]
  congr 1; funext o
  erw [Wiring.exec_call]
  congr 1; funext o2
  erw [Wiring.exec_done]
  rfl

theorem cmpStep_support {C D : Type} (actA : C → Bool) (actB : D → Bool) (k : ℕ)
    (c : C) (i : ℕ) (x : Bool) (d : D) (i' : ℕ) (x' : Bool) :
    ∀ p ∈ ((cmpStep actA actB k).exec (c, i, x) (d, i', x')).support,
      p.1.1 = c ∧ p.1.2.1 = i ∧ p.2.1 = d ∧ p.2.2.1 = i' ∧
      (actA c = true → actB d = true →
        xor p.1.2.2 p.2.2.2 = (xor x x' && xor (!bit i k) (bit i' k))) := by
  intro p hp
  simp only [cmpStep_exec, PMF.mem_support_bind_iff,
    PMF.support_pure, Set.mem_singleton_iff] at hp
  obtain ⟨o, ho, o2, ho2, rfl⟩ := hp
  have h1 := prBox_support ho
  have h2 := prBox_support ho2
  refine ⟨rfl, rfl, rfl, rfl, fun ha hb => ?_⟩
  simp only [ha, hb, if_true] at h1 h2 ⊢
  revert h1 h2
  cases o.1 <;> cases o.2 <;> cases o2.1 <;> cases o2.2 <;> cases x <;> cases x' <;>
    cases bit i k <;> cases bit i' k <;> decide

theorem cmpSteps_support {C D : Type} (actA : C → Bool) (actB : D → Bool) (ks : List ℕ)
    (c : C) (i : ℕ) (d : D) (i' : ℕ) : ∀ (x x' : Bool),
    ∀ p ∈ ((cmpSteps actA actB ks).exec (c, i, x) (d, i', x')).support,
      p.1.1 = c ∧ p.1.2.1 = i ∧ p.2.1 = d ∧ p.2.2.1 = i' ∧
      (actA c = true → actB d = true →
        xor p.1.2.2 p.2.2.2 = (xor x x' && ks.all fun k => xor (!bit i k) (bit i' k))) := by
  induction ks with
  | nil =>
    intro x x' p hp
    simp only [cmpSteps, Wiring.exec_done, Wiring.exec_call, PMF.support_pure, Set.mem_singleton_iff] at hp
    subst hp; simp
  | cons k ks ih =>
    intro x x' p hp
    simp only [cmpSteps, Wiring.exec_comp, PMF.mem_support_bind_iff] at hp
    obtain ⟨q, hq, hp⟩ := hp
    obtain ⟨hq1, hq2, hq3, hq4, hq5⟩ := cmpStep_support actA actB k c i x d i' x' q hq
    obtain ⟨q1, ⟨q12, q13⟩⟩ := q.1
    have hq' : q = ((c, i, q.1.2.2), (d, i', q.2.2.2)) := by
      ext <;> simp [hq1, hq2, hq3, hq4]
    rw [hq'] at hp
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih _ _ p hp
    refine ⟨h1, h2, h3, h4, fun ha hb => ?_⟩
    rw [h5 ha hb, hq5 ha hb, List.all_cons, Bool.and_assoc]

theorem comparatorW_support {C D : Type} (actA : C → Bool) (actB : D → Bool) (h : ℕ)
    (c : C) (i : ℕ) (d : D) (i' : ℕ) :
    ∀ p ∈ ((comparatorW actA actB h).exec (c, i) (d, i')).support,
      p.1.1 = c ∧ p.2.1 = d ∧
      (1 ≤ h → actA c = true → actB d = true →
        xor p.1.2 p.2.2 = (List.range h).all fun k => xor (!bit i k) (bit i' k)) := by
  intro p hp
  simp only [comparatorW, Wiring.exec_pre, Wiring.exec_comp, Wiring.exec_done, Wiring.exec_call,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨h1, -, h3, -, h5⟩ := cmpSteps_support actA actB _ c i d i' _ _ q hq
  refine ⟨h1, h3, fun hh ha hb => ?_⟩
  rw [h5 ha hb]
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  rw [List.range_eq_range', List.range'_succ, List.all_cons]
  simp

theorem comparator_invariant' (k : ℕ) (hk : 1 ≤ k) (i i' : ℕ) :
    ∀ p ∈ (comparator k i i').support,
      xor p.1 p.2 = (List.range k).all fun m => xor (!bit i m) (bit i' m) := by
  intro p hp
  simp only [comparator, PMF.support_map, Set.mem_image] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact (comparatorW_support _ _ k () i () i' q hq).2.2 hk rfl rfl

theorem all_bits_eq (h a b : ℕ) (ha : a < 2 ^ h) (hb : b < 2 ^ h) :
    ((List.range h).all fun k => xor (!bit a k) (bit b k)) = decide (a = b) := by
  have key : ∀ x y : Bool, xor (!x) y = decide (x = y) := by decide
  simp only [key]
  rw [Bool.eq_iff_iff, List.all_eq_true]
  simp only [List.mem_range, decide_eq_true_eq]
  constructor
  · intro H
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < h
    · exact H k hk
    · push Not at hk
      have h2 : 2 ^ h ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]
  · rintro rfl k _; rfl

theorem fin_lt_two_pow_clog {n : ℕ} (a : Fin n) : (a : ℕ) < 2 ^ Nat.clog 2 n :=
  lt_of_lt_of_le a.isLt (Nat.le_pow_clog (by norm_num) n)

theorem one_le_clog_of_valid {n : ℕ} (G : SimpleGraph (Fin n)) (q : Query n) (hq : IsValid G q) :
    1 ≤ Nat.clog 2 n := by
  have h1 : (q.1 : ℕ) < q.2.1 := hq.1
  have h2 : (q.2.1 : ℕ) < n := q.2.1.isLt
  exact Nat.succ_le_of_lt (Nat.clog_pos (by norm_num) (by omega))

section
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem cmpUV_support (u v : Bool) (s t : SimState n) :
    ∀ p ∈ ((cmpUV G u v).exec s t).support, ∃ b b' : Bool,
      p = ((s.1, setZ s.2 u v b), (t.1, setZ t.2 u v b')) ∧
      (IsValid G s.1 → IsValid G t.1 → xor b b' = decide (labelOf u s.1 = labelOf v t.1)) := by
  intro p hp
  simp only [cmpUV, Wiring.exec_pre, Wiring.exec_comp, Wiring.exec_done,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨h1, h2, h3⟩ := comparatorW_support _ _ _ s _ t _ q hq
  refine ⟨q.1.2, q.2.2, by rw [h1, h2], fun hs ht => ?_⟩
  rw [h3 (one_le_clog_of_valid G _ hs) (by simpa using hs) (by simpa using ht)]
  rw [all_bits_eq _ _ _ (fin_lt_two_pow_clog _) (fin_lt_two_pow_clog _)]
  simp [Fin.val_inj]

theorem preprocess_support (q₁ q₂ : Query n) :
    ∀ p ∈ (preprocess G q₁ q₂).support, p.1.1 = q₁ ∧ p.2.1 = q₂ ∧
      (IsValid G q₁ → IsValid G q₂ → ∀ u v,
        xor (p.1.2 u v) (p.2.2 u v) = decide (labelOf u q₁ = labelOf v q₂)) := by
  intro p hp
  simp only [preprocess, preprocessW, Wiring.exec_pre, Wiring.exec_comp, Wiring.exec_done,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hp
  obtain ⟨p1, hp1, p2, hp2, p3, hp3, p4, hp4, rfl⟩ := hp
  obtain ⟨b1, b1', rfl, hb1⟩ := cmpUV_support G _ _ _ _ p1 hp1
  obtain ⟨b2, b2', rfl, hb2⟩ := cmpUV_support G _ _ _ _ p2 hp2
  obtain ⟨b3, b3', rfl, hb3⟩ := cmpUV_support G _ _ _ _ p3 hp3
  obtain ⟨b4, b4', rfl, hb4⟩ := cmpUV_support G _ _ _ _ p4 hp4
  refine ⟨rfl, rfl, fun h1 h2 u v => ?_⟩
  cases u <;> cases v <;> simp [setZ, hb1 h1 h2, hb2 h1 h2, hb3 h1 h2, hb4 h1 h2]

end

end RelativisticZK205.ThreeCol


namespace RelativisticZK205.ThreeCol

theorem xor_eq_decide_ne (a b : Bool) : xor a b = decide (a ≠ b) := by
  cases a <;> cases b <;> decide

/-- The match pattern of two queries. -/
def matchPat {n : ℕ} (q₁ q₂ : Query n) : Bool → Bool → Bool :=
  fun u v => decide (labelOf u q₁ = labelOf v q₂)

theorem validPattern_matchPat {n : ℕ} (q₁ q₂ : Query n) (h₁ : q₁.1 ≠ q₁.2.1)
    (h₂ : q₂.1 ≠ q₂.2.1) : ValidPattern (matchPat q₁ q₂) := by
  obtain ⟨i, j, r⟩ := q₁
  obtain ⟨i', j', r'⟩ := q₂
  simp only at h₁ h₂
  intro u v
  cases u <;> cases v <;> simp only [matchPat, labelOf] <;> simp <;> grind

theorem IsValid.ne {n : ℕ} {G : SimpleGraph (Fin n)} {q : Query n} (h : IsValid G q) :
    q.1 ≠ q.2.1 := ne_of_lt h.1

end RelativisticZK205.ThreeCol


open RelativisticZK205.ThreeCol in
theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i j i' j' : Fin n) (r r' : Bool) (h₁ : IsValid G (i, j, r)) (h₂ : IsValid G (i', j', r')) :
    ∀ p ∈ (preprocess G (i, j, r) (i', j', r')).support,
      (p.1.2 false true ≠ p.2.2 false true ↔ i = j') ∧
      (p.1.2 true false ≠ p.2.2 true false ↔ j = i') ∧
      (p.1.2 true true ≠ p.2.2 true true ↔ j = j') := by
  intro p hp
  have H := (preprocess_support G _ _ p hp).2.2 h₁ h₂
  have a := H false true
  have b := H true false
  have c := H true true
  rw [xor_eq_decide_ne, Bool.eq_iff_iff] at a b c
  refine ⟨?_, ?_, ?_⟩
  · simpa [labelOf] using a
  · simpa [labelOf] using b
  · simpa [labelOf] using c
