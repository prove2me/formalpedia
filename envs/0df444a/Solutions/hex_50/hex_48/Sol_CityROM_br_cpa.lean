-- Prove2me | solution 1 for CityROM.br_cpa
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:19:30.529352+00:00
-- url     : https://prove2.me/submissions/65694a5f-6812-4659-87c7-ea9d4de8b8bc

import Mathlib
import Definitions.hex_e7.hex_c7.Def_CityROM

namespace CityROM

open Classical

/-- Real indicator. -/
noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0

lemma ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
lemma ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num
lemma ind_of {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]
lemma ind_of_not {p : Prop} (h : ¬ p) : ind p = 0 := by simp [ind, h]
lemma ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  unfold ind; split_ifs <;> simp_all
lemma ind_or_le (p q : Prop) : ind (p ∨ q) ≤ ind p + ind q := by
  unfold ind; split_ifs <;> simp_all
lemma ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  unfold ind; split_ifs <;> simp_all
lemma ind_sub_le (p q : Prop) : ind p - ind q ≤ ind (p ∧ ¬ q) := by
  unfold ind; split_ifs <;> simp_all
lemma ind_eq_ite (p : Prop) [Decidable p] : ind p = if p then (1:ℝ) else 0 := by
  by_cases h : p <;> simp [ind, h]
lemma ind_congr {p q : Prop} (h : p ↔ q) : ind p = ind q := by rw [propext h]

lemma prob_eq_sum {Ω : Type*} [Fintype Ω] (E : Ω → Prop) :
    prob E = (∑ ω, ind (E ω)) / Fintype.card Ω := by
  unfold prob ind
  congr 1
  rw [Finset.sum_boole]

lemma prob_congr {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ ω, E ω ↔ F ω) :
    prob E = prob F := by
  have : E = F := funext fun ω => propext (h ω)
  rw [this]

lemma prob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  rw [prob_eq_sum]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => ind_nonneg _) (Nat.cast_nonneg _)

lemma prob_le_one {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : prob E ≤ 1 := by
  rw [prob_eq_sum]
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    calc (∑ ω, ind (E ω)) ≤ ∑ _ω : Ω, (1 : ℝ) := Finset.sum_le_sum fun _ _ => ind_le_one _
      _ = Fintype.card Ω := by simp

lemma prob_mono {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    prob E ≤ prob F := by
  rw [prob_eq_sum, prob_eq_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => ind_mono (h ω))
    (Nat.cast_nonneg _)

lemma prob_or_le {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) :
    prob (fun ω => E ω ∨ F ω) ≤ prob E + prob F := by
  rw [prob_eq_sum, prob_eq_sum, prob_eq_sum, ← add_div, ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => ind_or_le _ _)
    (Nat.cast_nonneg _)

lemma prob_sub_le {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) :
    prob E - prob F ≤ prob (fun ω => E ω ∧ ¬ F ω) := by
  rw [prob_eq_sum, prob_eq_sum, prob_eq_sum, ← sub_div, ← Finset.sum_sub_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => ind_sub_le _ _)
    (Nat.cast_nonneg _)

lemma prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (F : Ω' → Prop) :
    prob (fun ω => F (e ω)) = prob F := by
  rw [prob_eq_sum, prob_eq_sum, Fintype.card_congr e]
  congr 1
  exact Equiv.sum_comp e (fun ω' => ind (F ω'))

lemma prob_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (p : Prop) :
    prob (fun _ : Ω => p) = ind p := by
  rw [prob_eq_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- Probability over a product as the average of the fibre probabilities. -/
lemma prob_prod {α β : Type*} [Fintype α] [Fintype β] (E : α × β → Prop) :
    prob E = (∑ a, prob (fun b => E (a, b))) / Fintype.card α := by
  simp only [prob_eq_sum, Fintype.card_prod, Nat.cast_mul]
  rw [Fintype.sum_prod_type, ← Finset.sum_div, div_div, mul_comm]

/-- Average of values bounded by `c` is bounded by `c`. -/
lemma avg_le {α : Type*} [Fintype α] (f : α → ℝ) (c : ℝ) (hc : 0 ≤ c) (h : ∀ a, f a ≤ c) :
    (∑ a, f a) / Fintype.card α ≤ c := by
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | h0
  · simp [h0, hc]
  · rw [div_le_iff₀ (by exact_mod_cast h0)]
    calc (∑ a, f a) ≤ ∑ _a : α, c := Finset.sum_le_sum fun a _ => h a
      _ = c * Fintype.card α := by simp [mul_comm]

lemma prob_prod_le {α β : Type*} [Fintype α] [Fintype β] (E : α × β → Prop) (c : ℝ)
    (hc : 0 ≤ c) (h : ∀ a, prob (fun b => E (a, b)) ≤ c) : prob E ≤ c := by
  rw [prob_prod]; exact avg_le _ c hc h

/-- Splitting a uniform function at one coordinate. -/
lemma sum_split {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R] (i : I)
    (g : (I → R) → ℝ) (hg : ∀ f w, g (Function.update f i w) = g f) (v : R) :
    ∑ f : I → R, ind (f i = v) * g f = (∑ f : I → R, g f) / Fintype.card R := by
  have key : ∀ v', ∑ f : I → R, ind (f i = v') * g f = ∑ f : I → R, ind (f i = v) * g f := by
    intro v'
    let φ : (I → R) ≃ (I → R) :=
      { toFun := fun f => Function.update f i (Equiv.swap v v' (f i))
        invFun := fun f => Function.update f i (Equiv.swap v v' (f i))
        left_inv := fun f => by simp
        right_inv := fun f => by simp }
    rw [← Equiv.sum_comp φ]
    apply Finset.sum_congr rfl
    intro f _
    simp only [φ, Equiv.coe_fn_mk, Function.update_self, hg]
    congr 1
    apply ind_congr
    constructor
    · intro h
      have := congrArg (Equiv.swap v v') h
      simpa using this
    · intro h; rw [h]; simp
  have hsum : ∑ f : I → R, g f = ∑ v' : R, ∑ f : I → R, ind (f i = v') * g f := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    rw [← Finset.sum_mul]
    have : ∑ v' : R, ind (f i = v') = 1 := by
      unfold ind
      rw [Finset.sum_ite_eq]; simp
    rw [this, one_mul]
  rw [hsum]
  simp only [key, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card R : ℝ) ≠ 0 := by
    haveI : Nonempty R := ⟨v⟩
    exact_mod_cast (Fintype.card_ne_zero (α := R))
  field_simp

lemma prob_split {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R] (i : I)
    (G : (I → R) → R → Prop) (hG : ∀ f w v, G (Function.update f i w) v ↔ G f v) :
    prob (fun f => G f (f i)) = (∑ v, prob (fun f => G f v)) / Fintype.card R := by
  simp only [prob_eq_sum]
  have h1 : ∀ f : I → R, ind (G f (f i)) = ∑ v : R, ind (f i = v) * ind (G f v) := by
    intro f
    rw [Finset.sum_eq_single (f i)]
    · simp [ind_of]
    · intro b _ hb; rw [ind_of_not (Ne.symm hb), zero_mul]
    · simp
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [fun v => sum_split i (fun f => ind (G f v)) (fun f w => ind_congr (hG f w v)) v]
  rw [Finset.sum_div, Finset.sum_div]
  apply Finset.sum_congr rfl; intro v _
  ring

lemma sum_ind_le_card {R : Type} [Fintype R] [DecidableEq R] (P : R → Prop) (s : Finset R)
    (h : ∀ v, P v → v ∈ s) : (∑ v : R, ind (P v)) ≤ s.card := by
  calc (∑ v : R, ind (P v)) ≤ ∑ v : R, ind (v ∈ s) :=
        Finset.sum_le_sum fun v _ => ind_mono (h v)
    _ = s.card := by
        simp only [ind_eq_ite]; simp

end CityROM

namespace CityROM

open Classical

set_option linter.unusedSectionVars false

namespace OComp

variable {Q R α : Type}

/-- Queries made by `c` against the function `H`. -/
def trace (H : Q → R) : OComp Q R α → List Q
  | .ret _ => []
  | .query x k => x :: trace H (k (H x))

lemma trace_length (H : Q → R) (c : OComp Q R α) :
    ∀ n, c.Bounded n → (c.trace H).length ≤ n := by
  induction c with
  | ret a => intros; simp [trace]
  | query x k ih =>
    intro n hb
    simp only [Bounded, NumQ, if_true] at hb
    have := ih (H x) (n - 1) (hb.2 (H x))
    simp only [trace, List.length_cons]; omega

lemma eval_eq_of_trace (H1 H2 : Q → R) (c : OComp Q R α)
    (h : ∀ x ∈ c.trace H2, H1 x = H2 x) : c.eval H1 = c.eval H2 := by
  induction c with
  | ret a => rfl
  | query x k ih =>
    simp only [trace, List.mem_cons] at h
    simp only [eval]
    rw [h x (Or.inl rfl)]
    exact ih _ (fun y hy => h y (Or.inr hy))

/-- Run hits a bad (state, query) pair. -/
def hitsBad {S : Type} (O : S → Q → R × S) (bad : S → Q → Prop) : OComp Q R α → S → Prop
  | .ret _, _ => False
  | .query x k, s => bad s x ∨ hitsBad O bad (k (O s x).1) (O s x).2

lemma run_until_bad {S1 S2 : Type} (O1 : S1 → Q → R × S1) (O2 : S2 → Q → R × S2)
    (Rel : S1 → S2 → Prop) (bad : S2 → Q → Prop)
    (h : ∀ s1 s2 x, Rel s1 s2 → ¬ bad s2 x →
      (O1 s1 x).1 = (O2 s2 x).1 ∧ Rel (O1 s1 x).2 (O2 s2 x).2)
    (c : OComp Q R α) : ∀ s1 s2, Rel s1 s2 → ¬ hitsBad O2 bad c s2 →
      (run O1 c s1).1 = (run O2 c s2).1 ∧ Rel (run O1 c s1).2 (run O2 c s2).2 := by
  induction c with
  | ret a => intro s1 s2 hr _; exact ⟨rfl, hr⟩
  | query x k ih =>
    intro s1 s2 hr hb
    simp only [hitsBad, not_or] at hb
    obtain ⟨he, hr'⟩ := h s1 s2 x hr hb.1
    simp only [run]
    rw [he]
    exact ih _ _ _ hr' hb.2

lemma hitsBad_mono {S : Type} (O : S → Q → R × S) (b1 b2 : S → Q → Prop)
    (h : ∀ s x, b1 s x → b2 s x) (c : OComp Q R α) :
    ∀ s, hitsBad O b1 c s → hitsBad O b2 c s := by
  induction c with
  | ret a => intro s h; exact h
  | query x k ih =>
    intro s hb
    simp only [hitsBad] at hb ⊢
    rcases hb with hb | hb
    · exact Or.inl (h s x hb)
    · exact Or.inr (ih _ _ hb)

lemma hitsBad_or {S : Type} (O : S → Q → R × S) (b1 b2 : S → Q → Prop) (c : OComp Q R α) :
    ∀ s, hitsBad O (fun s x => b1 s x ∨ b2 s x) c s → hitsBad O b1 c s ∨ hitsBad O b2 c s := by
  induction c with
  | ret a => intro s h; exact absurd h id
  | query x k ih =>
    intro s hb
    simp only [hitsBad] at hb ⊢
    rcases hb with (hb | hb) | hb
    · exact Or.inl (Or.inl hb)
    · exact Or.inr (Or.inl hb)
    · rcases ih _ _ hb with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)

end OComp

lemma prob_abs_sub_le {Ω : Type*} [Fintype Ω] (E1 E2 B : Ω → Prop)
    (h : ∀ w, (E1 w ↔ E2 w) ∨ B w) : |prob E1 - prob E2| ≤ prob B := by
  rw [abs_le]
  constructor
  · have := prob_sub_le E2 E1
    have h2 : prob (fun w => E2 w ∧ ¬ E1 w) ≤ prob B := by
      apply prob_mono
      intro w hw
      rcases h w with h' | h'
      · exact absurd (h'.mpr hw.1) hw.2
      · exact h'
    linarith
  · have := prob_sub_le E1 E2
    have h2 : prob (fun w => E1 w ∧ ¬ E2 w) ≤ prob B := by
      apply prob_mono
      intro w hw
      rcases h w with h' | h'
      · exact absurd (h'.mp hw.1) hw.2
      · exact h'
    linarith

lemma abs_sub_le_two {a b c e1 e2 : ℝ} (h1 : |a - c| ≤ e1) (h2 : |b - c| ≤ e2) :
    |a - b| ≤ e1 + e2 := by
  calc |a - b| = |(a - c) - (b - c)| := by ring_nf
    _ ≤ |a - c| + |b - c| := abs_sub _ _
    _ ≤ e1 + e2 := add_le_add h1 h2

end CityROM

namespace CityROM

open Classical

set_option linter.unusedSectionVars false

lemma prob_prod_abs_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (E1 : α × β → Prop) (E2 B : α × γ → Prop)
    (h : ∀ a, |prob (fun b => E1 (a, b)) - prob (fun c => E2 (a, c))| ≤ prob (fun c => B (a, c))) :
    |prob E1 - prob E2| ≤ prob B := by
  rw [prob_prod E1, prob_prod E2, prob_prod B, ← sub_div, ← Finset.sum_sub_distrib, abs_div,
    Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => h a)

lemma prob_prod_congr {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (E1 : α × β → Prop) (E2 : α × γ → Prop)
    (h : ∀ a, prob (fun b => E1 (a, b)) = prob (fun c => E2 (a, c))) : prob E1 = prob E2 := by
  rw [prob_prod E1, prob_prod E2]; simp only [h]

/-- Reprogramming a uniform function at one point. -/
lemma prob_reprog {X M : Type} [Fintype X] [DecidableEq X] [Fintype M] (r : X)
    (F : (X → M) → M → Prop) :
    prob (fun G : X → M => F G (G r)) =
      prob (fun p : M × (X → M) => F (Function.update p.2 r p.1) p.1) := by
  have h1 := prob_split (I := X) (R := M) r (fun G v => F (Function.update G r v) v)
    (fun G w v => by simp)
  simp only [Function.update_eq_self] at h1
  rw [h1, prob_prod]

/-- Translation invariance of a uniform group element. -/
lemma prob_add_right {M : Type} [AddCommGroup M] [Fintype M] (m : M) (F : M → Prop) :
    prob (fun v : M => F (v + m)) = prob F :=
  prob_equiv (Equiv.addRight m) F

end CityROM

namespace CityROM

open Classical

set_option linter.unusedSectionVars false

section CPA

variable {X M : Type} [Fintype X] [DecidableEq X] [AddCommGroup M] [Fintype M] [DecidableEq M]

def cpaReal (G : X → M) (y : X) (v : M) (b : Bool) : Bool → CQ X M → CA X M × Bool
  | false, .chal m₀ m₁ => (.ct (some (y, v + if b then m₁ else m₀)), true)
  | true, .chal _ _ => (.ct none, true)
  | s, .g x => (.gv (G x), s)

lemma cpaO_eq (P : TDP X) (k : P.K) (G : X → M) (r : X) (b : Bool) :
    cpaO P k G r b = cpaReal G (P.f k r) (G r) b := by
  funext s q; cases s <;> cases q <;> rfl

def cpaMid (G : X → M) (y : X) (v : M) (b : Bool) :
    Bool × List X → CQ X M → CA X M × (Bool × List X)
  | (false, L), .chal m₀ m₁ => (.ct (some (y, v + if b then m₁ else m₀)), (true, L))
  | (true, L), .chal _ _ => (.ct none, (true, L))
  | (s, L), .g x => (.gv (G x), (s, L ++ [x]))

lemma real_mid (G : X → M) (y r : X) (v : M) (b : Bool) (c : OComp (CQ X M) (CA X M) Bool)
    (s : Bool × List X) (h : ¬ OComp.hitsBad (cpaMid G y v b) (fun _ q => q = .g r) c s) :
    (c.run (cpaReal (Function.update G r v) y v b) s.1).1 = (c.run (cpaMid G y v b) s).1 := by
  refine (OComp.run_until_bad _ _ (fun s1 s2 => s1 = s2.1) _ ?_ c s.1 s rfl h).1
  rintro s1 ⟨s, L⟩ x hs hx
  simp only at hs
  subst hs
  cases x with
  | chal m₀ m₁ => cases s1 <;> exact ⟨rfl, rfl⟩
  | g z =>
    have : z ≠ r := fun e => hx (by rw [e])
    simp [cpaReal, cpaMid, Function.update_of_ne this]

lemma mid_log (G : X → M) (y : X) (v : M) (b : Bool) (c : OComp (CQ X M) (CA X M) Bool) :
    ∀ s, (∀ z ∈ s.2, z ∈ (c.run (cpaMid G y v b) s).2.2) ∧
      (∀ r, OComp.hitsBad (cpaMid G y v b) (fun _ q => q = .g r) c s →
        r ∈ (c.run (cpaMid G y v b) s).2.2) := by
  induction c with
  | ret a => intro s; exact ⟨fun z hz => hz, fun r h => absurd h id⟩
  | query x k ih =>
    rintro ⟨s, L⟩
    obtain ⟨ih1, ih2⟩ := ih ((cpaMid G y v b (s, L) x).1) (cpaMid G y v b (s, L) x).2
    have hL : ∀ z ∈ L, z ∈ (cpaMid G y v b (s, L) x).2.2 := by
      intro z hz; cases s <;> cases x <;> simp [cpaMid, hz]
    refine ⟨fun z hz => ih1 z (hL z hz), ?_⟩
    intro r hr
    simp only [OComp.hitsBad] at hr
    rcases hr with hr | hr
    · subst hr
      apply ih1
      cases s <;> simp [cpaMid]
    · exact ih2 r hr

lemma mid_post (G : X → M) (y : X) (b : Bool) (c : OComp (CQ X M) (CA X M) Bool) :
    ∀ L v c'', c.run (cpaMid G y v b) (true, L) = c.run (cpaSimO G y c'') (true, L) := by
  induction c with
  | ret a => intros; rfl
  | query x k ih =>
    intro L v c''
    cases x with
    | chal m₀ m₁ => simp only [OComp.run, cpaMid, cpaSimO]; exact ih _ L v c''
    | g z => simp only [OComp.run, cpaMid, cpaSimO]; exact ih _ _ v c''

lemma mid_sim (G : X → M) (y : X) (b : Bool) (E : Bool × (Bool × List X) → Prop)
    (c : OComp (CQ X M) (CA X M) Bool) :
    ∀ L, prob (fun v : M => E (c.run (cpaMid G y v b) (false, L))) =
      prob (fun v : M => E (c.run (cpaSimO G y v) (false, L))) := by
  induction c with
  | ret a => intro L; rfl
  | query x k ih =>
    intro L
    cases x with
    | chal m₀ m₁ =>
      simp only [OComp.run, cpaMid, cpaSimO]
      simp only [mid_post G y b _ L _ (0 : M)]
      have := prob_add_right (if b then m₁ else m₀)
        (fun v => E ((k (.ct (some (y, v)))).run (cpaSimO G y 0) (true, L)))
      rw [this]
      congr 1; funext v
      rw [← mid_post G y b _ L v v, mid_post G y b _ L v 0]
    | g z =>
      simp only [OComp.run, cpaMid, cpaSimO]
      exact ih _ _

/-- Inner hop for fixed adversary coins, key coins and encryption coins. -/
lemma cpa_inner (P : TDP X) (k : P.K) (r : X) (b : Bool) (c : OComp (CQ X M) (CA X M) Bool) :
    |prob (fun G : X → M => (c.run (cpaO P k G r b) false).1 = true) -
      prob (fun p : M × (X → M) => (c.run (cpaSimO p.2 (P.f k r) p.1) (false, [])).1 = true)| ≤
    prob (fun p : M × (X → M) => r ∈ (c.run (cpaSimO p.2 (P.f k r) p.1) (false, [])).2.2) := by
  set y := P.f k r
  simp only [cpaO_eq]
  rw [prob_reprog r (fun G v => (c.run (cpaReal G y v b) false).1 = true)]
  have hmid : ∀ E : Bool × (Bool × List X) → Prop,
      prob (fun p : M × (X → M) => E (c.run (cpaMid p.2 y p.1 b) (false, []))) =
      prob (fun p : M × (X → M) => E (c.run (cpaSimO p.2 y p.1) (false, []))) := by
    intro E
    rw [← prob_equiv (Equiv.prodComm (X → M) M), ← prob_equiv (Equiv.prodComm (X → M) M)
      (fun p : M × (X → M) => E (c.run (cpaSimO p.2 y p.1) (false, [])))]
    apply prob_prod_congr
    intro G
    exact mid_sim G y b E c []
  have h1 := hmid (fun o => o.1 = true)
  have h2 := hmid (fun o => r ∈ o.2.2)
  rw [← h1, ← h2]
  refine le_trans (prob_abs_sub_le _ _
    (fun p : M × (X → M) => OComp.hitsBad (cpaMid p.2 y p.1 b) (fun _ q => q = .g r) c (false, []))
    ?_) ?_
  · intro p
    by_cases hb : OComp.hitsBad (cpaMid p.2 y p.1 b) (fun _ q => q = .g r) c (false, [])
    · exact Or.inr hb
    · left
      have := real_mid p.2 y r p.1 b c (false, []) hb
      simp only at this
      rw [this]
  · exact prob_mono fun p hp => (mid_log p.2 y p.1 b c (false, [])).2 r hp

theorem br_cpa_proof (P : TDP X) (A : OAdv P.K (CQ X M) (CA X M) Bool) :
    advCPA P A ≤ 2 * advOW P (cpaRed P A) := by
  let SIM : A.Ω × P.G × X × (M × (X → M)) → Prop := fun w =>
    ((A.comp w.1 (P.key w.2.1)).run (cpaSimO w.2.2.2.2 (P.f (P.key w.2.1) w.2.2.1) w.2.2.2.1)
      (false, [])).1 = true
  let BAD : A.Ω × P.G × X × (M × (X → M)) → Prop := fun w =>
    w.2.2.1 ∈ ((A.comp w.1 (P.key w.2.1)).run
      (cpaSimO w.2.2.2.2 (P.f (P.key w.2.1) w.2.2.1) w.2.2.2.1) (false, [])).2.2
  have hb : ∀ b, |prob (fun w => cpaOut P A b w = true) - prob SIM| ≤ prob BAD := by
    intro b
    apply prob_prod_abs_le; intro ω
    apply prob_prod_abs_le; intro g
    apply prob_prod_abs_le; intro r
    exact cpa_inner P (P.key g) r b (A.comp ω (P.key g))
  have hbad : prob BAD ≤ advOW P (cpaRed P A) := by
    unfold advOW
    let e : (A.Ω × (X → M) × M) × P.G × X ≃ A.Ω × P.G × X × (M × (X → M)) :=
      { toFun := fun u => (u.1.1, u.2.1, u.2.2, (u.1.2.2, u.1.2.1))
        invFun := fun w => ((w.1, w.2.2.2.2, w.2.2.2.1), w.2.1, w.2.2.1)
        left_inv := fun u => rfl
        right_inv := fun w => rfl }
    rw [← prob_equiv e]
    apply prob_mono
    rintro ⟨⟨ω, G, c⟩, g, x⟩ hx
    simp only [BAD, e, Equiv.coe_fn_mk] at hx
    simp only [cpaRed]
    set L := ((A.comp ω (P.key g)).run (cpaSimO G (P.f (P.key g) x) c) (false, [])).2.2
    cases hf : L.find? (fun r => decide (P.f (P.key g) r = P.f (P.key g) x)) with
    | none =>
      rw [List.find?_eq_none] at hf
      exact absurd (by simp) (hf x hx)
    | some r' =>
      have := List.find?_some hf
      simpa using this
  unfold advCPA
  have := abs_sub_le_two (hb false) (hb true)
  linarith

end CPA

end CityROM

open CityROM in
theorem solution {X M : Type} [Fintype X] [DecidableEq X] [AddCommGroup M] [Fintype M]
    [DecidableEq M] (P : TDP X) (A : OAdv P.K (CQ X M) (CA X M) Bool) :
    advCPA P A ≤ 2 * advOW P (cpaRed P A) :=
  br_cpa_proof P A
