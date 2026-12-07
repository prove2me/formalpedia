-- Prove2me | solution 1 for RobustBoolPCSP.proposition_4_21
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T14:00:17.88322+00:00
-- url     : https://prove2.me/submissions/a8d1d270-a7ce-4b35-a164-1bdd4a3feaee

import Mathlib
import Definitions.hex_e2.hex_dd.Def_RobustBoolPCSP_ModeProperty
import Definitions.hex_a2.hex_48.Def_SymBoolPCSP_CFixing_Basic

set_option autoImplicit false

namespace RobustBoolPCSP

open SymBoolPCSP.CFixing

/-- Majority of an odd number of bits equals `β` iff `β` is the strict majority value. -/
theorem rbp_maj_iff {L : ℕ} (hL : Odd L) (col : Fin L → Bool) (β : Bool) :
    Maj L col = β ↔
      (Finset.univ.filter (fun l => col l = !β)).card <
        (Finset.univ.filter (fun l => col l = β)).card := by
  have htot : (Finset.univ.filter (fun l => col l = true)).card +
      (Finset.univ.filter (fun l => col l = false)).card = L := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun l : Fin L => col l = true)
    simpa using this
  have hhw : hw col = (Finset.univ.filter (fun l => col l = true)).card := rfl
  obtain ⟨m, rfl⟩ := hL
  cases β with
  | true =>
    simp only [Maj, decide_eq_true_eq, Bool.not_true, hhw]
    omega
  | false =>
    simp only [Maj, decide_eq_false_iff_not, not_lt, Bool.not_false, hhw]
    omega

/-- Counting rows through a weight vector. -/
theorem rbp_count {L : ℕ} {T : Type} [Fintype T] [DecidableEq T] (M : Fin L → T)
    (S : Finset T) :
    ∑ x ∈ S, (∑ l, if M l = x then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun l => M l ∈ S)).card : ℝ) := by
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq]
  rw [Finset.sum_boole]

end RobustBoolPCSP

open SymBoolPCSP.CFixing RobustBoolPCSP in
theorem solution {r : ℕ} (P Q : Set (Fin r → Bool)) :
    ModeProperty P {x | (id : Bool → Bool) ∘ x ∈ Q} ↔ ∀ L : ℕ, Odd L → PolOf P Q (Maj L) := by
  classical
  constructor
  · -- mode property ⇒ every odd majority is a polymorphism
    intro hmode L hL M hM
    by_contra hb
    apply hmode
    have hLpos : (0 : ℝ) < L := by exact_mod_cast hL.pos
    refine ⟨fun x => (∑ l, if M l = x then (1 : ℝ) else 0) / L,
      fun c => Maj L (fun l => M l c), ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      exact div_nonneg (Finset.sum_nonneg fun l _ => by split_ifs <;> norm_num) hLpos.le
    · intro x hx
      by_contra hxP
      apply hx
      rw [div_eq_zero_iff]; left
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [if_neg]
      rintro rfl; exact hxP (hM l)
    · rw [← Finset.sum_div, rbp_count M Finset.univ]
      simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
      exact div_self hLpos.ne'
    · simpa using hb
    · intro i a ha
      simp only [← Finset.sum_div]
      rw [div_lt_div_iff_of_pos_right hLpos, rbp_count, rbp_count]
      have hmaj := (rbp_maj_iff hL (fun l => M l i) (Maj L (fun l => M l i))).1 rfl
      have ha' : a = !Maj L (fun l => M l i) := by
        cases a <;> cases h : Maj L (fun l => M l i) <;> simp_all
      have e1 : (Finset.univ.filter (fun l => M l ∈ Finset.univ.filter
          (fun x : Fin r → Bool => x i = a))) =
          Finset.univ.filter (fun l => M l i = !Maj L (fun l => M l i)) := by
        ext l; simp [ha']
      have e2 : (Finset.univ.filter (fun l => M l ∈ Finset.univ.filter
          (fun x : Fin r → Bool => x i = Maj L (fun l => M l i)))) =
          Finset.univ.filter (fun l => M l i = Maj L (fun l => M l i)) := by
        ext l; simp
      rw [e1, e2]
      exact_mod_cast hmaj
  · -- every odd majority is a polymorphism ⇒ mode property
    rintro hpol ⟨wt, b, h0, hsupp, h1, hb, hstrict⟩
    set K : ℕ := Fintype.card (Fin r → Bool) with hK
    -- the gaps
    let g : Fin r → ℝ := fun i =>
      (∑ x ∈ Finset.univ.filter (fun x : Fin r → Bool => x i = b i), wt x) -
        ∑ x ∈ Finset.univ.filter (fun x : Fin r → Bool => x i = !b i), wt x
    have hg : ∀ i, 0 < g i := fun i => sub_pos.2 (hstrict i (!b i) (by cases b i <;> simp))
    have hn : ∀ i, ∃ n : ℕ, 2 * (K : ℝ) * K < n * g i := fun i => by
      obtain ⟨n, hn⟩ := exists_nat_gt (2 * (K : ℝ) * K / g i)
      exact ⟨n, by rwa [div_lt_iff₀ (hg i)] at hn⟩
    choose n hn using hn
    set L : ℕ := 2 * (∑ i, n i) + 1 with hLdef
    have hLodd : Odd L := ⟨∑ i, n i, rfl⟩
    have hLi : ∀ i, 2 * (K : ℝ) * K < L * g i := by
      intro i
      refine lt_of_lt_of_le (hn i) (mul_le_mul_of_nonneg_right ?_ (hg i).le)
      have : n i ≤ L := by
        have := Finset.single_le_sum (fun j _ => Nat.zero_le (n j)) (Finset.mem_univ i)
        omega
      exact_mod_cast this
    -- a point of positive weight
    obtain ⟨x0, hx0⟩ : ∃ x0, wt x0 ≠ 0 := by
      by_contra hall
      push Not at hall
      simp [hall] at h1
    -- rounded counts
    let fl : (Fin r → Bool) → ℕ := fun x => ⌊(L : ℝ) * wt x⌋₊
    let rest : ℕ := ∑ x ∈ Finset.univ.erase x0, fl x
    have hrest : (rest : ℝ) ≤ L * (1 - wt x0) := by
      have hsum : ∑ x ∈ Finset.univ.erase x0, wt x = 1 - wt x0 := by
        rw [← h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ x0)]; ring
      push_cast [rest]
      rw [← hsum, Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => Nat.floor_le (mul_nonneg (by positivity) (h0 x))
    have hrestL : rest ≤ L := by
      have : (rest : ℝ) ≤ L := hrest.trans (by
        have := h0 x0
        nlinarith [show (0 : ℝ) ≤ L by positivity])
      exact_mod_cast this
    let k : (Fin r → Bool) → ℕ := fun x => if x = x0 then L - rest else fl x
    have hk_sum : ∑ x, k x = L := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x0)]
      simp only [k, if_pos rfl]
      have : ∑ x ∈ Finset.univ.erase x0, (if x = x0 then L - rest else fl x) = rest :=
        Finset.sum_congr rfl fun x hx => if_neg (Finset.ne_of_mem_erase hx)
      rw [this]; omega
    -- errors
    have herr : ∀ x, |(k x : ℝ) - L * wt x| ≤ K := by
      intro x
      by_cases hx : x = x0
      · subst hx
        simp only [k, if_pos rfl]
        rw [Nat.cast_sub hrestL]
        have hlow : (rest : ℝ) ≥ ∑ y ∈ Finset.univ.erase x, ((L : ℝ) * wt y - 1) := by
          push_cast [rest]
          exact Finset.sum_le_sum fun y _ =>
            le_of_lt (by have := Nat.lt_floor_add_one ((L : ℝ) * wt y); linarith)
        have hsum : ∑ y ∈ Finset.univ.erase x, wt y = 1 - wt x := by
          rw [← h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]; ring
        have hcard : ((Finset.univ.erase x).card : ℝ) ≤ K := by
          exact_mod_cast (Finset.card_erase_le).trans (le_of_eq Finset.card_univ)
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum] at hlow
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hlow
        rw [abs_le]
        constructor <;> nlinarith
      · simp only [k, if_neg hx, fl]
        have h1' := Nat.floor_le (mul_nonneg (show (0 : ℝ) ≤ L by positivity) (h0 x))
        have h2' := Nat.lt_floor_add_one ((L : ℝ) * wt x)
        have hK1 : (1 : ℝ) ≤ K := by
          have : 0 < K := Fintype.card_pos
          exact_mod_cast this
        rw [abs_le]; constructor <;> linarith
    have hS : ∀ S : Finset (Fin r → Bool),
        |(∑ x ∈ S, (k x : ℝ)) - L * ∑ x ∈ S, wt x| ≤ K * K := by
      intro S
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun x _ => herr x).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      gcongr
      exact_mod_cast (Finset.card_le_univ S)
    -- the matrix rows
    have hcardσ : Fintype.card (Σ x : Fin r → Bool, Fin (k x)) = L := by
      simp [Fintype.card_sigma, hk_sum]
    let e : Fin L ≃ Σ x : Fin r → Bool, Fin (k x) := (Fintype.equivFinOfCardEq hcardσ).symm
    let M : Fin L → Fin r → Bool := fun l => (e l).1
    have hcount : ∀ p : (Fin r → Bool) → Prop,
        ((Finset.univ.filter (fun l => p (M l))).card : ℝ) =
          ∑ x ∈ Finset.univ.filter p, (k x : ℝ) := by
      intro p
      rw [← Finset.sum_boole, ← Equiv.sum_comp e.symm, Fintype.sum_sigma]
      simp only [M, Equiv.apply_symm_apply, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> simp
    have hrows : ∀ l, M l ∈ P := by
      intro l
      have hk : 0 < k (M l) := lt_of_le_of_lt (Nat.zero_le _) (e l).2.2
      by_cases hx : M l = x0
      · rw [hx]; exact hsupp x0 hx0
      · apply hsupp
        intro hw0
        simp only [k, if_neg hx, fl, hw0, mul_zero, Nat.floor_zero] at hk
        exact lt_irrefl 0 hk
    have hcol : (fun c => Maj L (fun l => M l c)) = b := by
      funext i
      rw [rbp_maj_iff hLodd]
      have c1 := hcount (fun x => x i = b i)
      have c2 := hcount (fun x => x i = !b i)
      beta_reduce at c1 c2
      have s1 := hS (Finset.univ.filter (fun x : Fin r → Bool => x i = b i))
      have s2 := hS (Finset.univ.filter (fun x : Fin r → Bool => x i = !b i))
      have hgi := hLi i
      have : ((Finset.univ.filter (fun l => M l i = !b i)).card : ℝ) <
          (Finset.univ.filter (fun l => M l i = b i)).card := by
        have d1 : ((Finset.univ.filter (fun l => M l i = b i)).card : ℝ) =
            ∑ x ∈ Finset.univ.filter (fun x : Fin r → Bool => x i = b i), (k x : ℝ) := by
          convert c1
        have d2 : ((Finset.univ.filter (fun l => M l i = !b i)).card : ℝ) =
            ∑ x ∈ Finset.univ.filter (fun x : Fin r → Bool => x i = !b i), (k x : ℝ) := by
          convert c2
        rw [d1, d2]
        simp only [g] at hgi
        rw [abs_le] at s1 s2
        nlinarith [s1.1, s1.2, s2.1, s2.2]
      exact_mod_cast this
    have hQ := hpol L hLodd M hrows
    rw [hcol] at hQ
    exact hb (by simpa using hQ)

#print axioms solution
