-- Prove2me | solution 1 for ITPIRPreproc.MatchVec.Supplement.lemma_7_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:03:25.813373+00:00
-- url     : https://prove2.me/submissions/fe0324de-3294-4cff-93eb-1da5f16dd6e5

import Mathlib
import Definitions.hex_30.hex_e1.Def_ITPIRPreproc_MatchVec_Supplement_Majority


section

namespace ITPIRPreproc.MatchVec.Supplement.Rademacher
open Real Finset
noncomputable section

variable {A : Type} [Fintype A]
/-- The sum of the two exponential weights on each sign-flip orbit is constant. -/
theorem single_moment (f : A → ℝ) (sgn : ∀ a,f a=1 ∨ f a= -1)
    (e : A ≃ A) (flip : ∀ a,f (e a)= -f a) (q : ℝ) :
    ∑ a,exp (q*f a) = (Fintype.card A : ℝ)*cosh q := by
  have perm := e.sum_comp (fun a => exp (q*f a))
  have eq (a : A) : exp (q*f a) + exp (q*f (e a))=2*cosh q := by
    rw [flip,cosh_eq]; rcases sgn a with h|h <;> rw [h] <;> simp <;> ring
  have total := congrArg (fun g : A → ℝ => ∑ a,g a) (funext eq)
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at total
  change (∑ a,exp (q*f (e a)))=∑ a,exp (q*f a) at perm
  linarith

theorem sum_moment (f : A → ℝ) (sgn : ∀ a,f a=1 ∨ f a= -1)
    (e : A ≃ A) (flip : ∀ a,f (e a)= -f a) (q : ℝ) (d : ℕ) :
    ∑ w : Fin d → A, exp (q*∑ j,f (w j)) ≤
      (Fintype.card (Fin d → A) : ℝ)*exp ((d:ℝ)*(q^2/2)) := by
  simp_rw [Finset.mul_sum,Real.exp_sum]
  rw [← Fintype.prod_sum (fun (_ : Fin d) (a : A) => exp (q*f a))]
  simp only [single_moment f sgn e flip,prod_const,card_univ,Fintype.card_fin,
    Fintype.card_fun,Nat.cast_pow,mul_pow,Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.cosh_pos q).le (Real.cosh_le_exp_half_sq q) d)
    (by positivity)

/-- Two-sided Chernoff bound for a product of finite uniform spaces
admitting a measure-preserving sign flip on each coordinate. -/
theorem tail_count (f : A → ℝ) (sgn : ∀ a,f a=1 ∨ f a= -1)
    (e : A ≃ A) (flip : ∀ a,f (e a)= -f a) (q : ℝ) (hq : 0≤q) (d : ℕ) :
    ((univ.filter fun w : Fin d → A => q*d < |∑ j,f (w j)|).card : ℝ) ≤
      (Fintype.card (Fin d → A) : ℝ)*(2*exp (-(q^2*d/2))) := by
  classical
  let S (w : Fin d → A) := ∑ j,f (w j)
  let cutoff := q*(q*d)
  have point (w : Fin d → A) : (if q*d < |S w| then (1:ℝ) else 0) ≤
      (exp (q*S w)+exp ((-q)*S w))*exp (-cutoff) := by
    split_ifs with h
    · rw [lt_abs] at h
      have one {z : ℝ} (hz : cutoff≤z) : 1 ≤ exp z*exp (-cutoff) := by
        rw [← Real.exp_add,Real.one_le_exp_iff]; linarith
      rcases h with h|h
      · have := one (mul_le_mul_of_nonneg_left h.le hq)
        rw [add_mul]; linarith [mul_nonneg (exp_pos ((-q)*S w)).le (exp_pos (-cutoff)).le]
      · have h' : q*d ≤ -S w := by linarith
        have eq : q*(-S w)=(-q)*S w := by ring
        have := one ((mul_le_mul_of_nonneg_left h' hq).trans_eq eq)
        rw [add_mul]; linarith [mul_nonneg (exp_pos (q*S w)).le (exp_pos (-cutoff)).le]
    · positivity
  have bound := Finset.sum_le_sum (s:=univ) (fun w _ => point w)
  have plus := sum_moment f sgn e flip q d
  have minus := sum_moment f sgn e flip (-q) d
  simp only [neg_sq] at minus
  change (∑ w,exp (q*S w)) ≤ _ at plus
  change (∑ w,exp ((-q)*S w)) ≤ _ at minus
  rw [← Finset.sum_mul,Finset.sum_add_distrib] at bound
  calc
    _ = ∑ w, if q*d < |S w| then (1:ℝ) else 0 := by simp [S,Finset.sum_boole]
    _ ≤ _ := bound
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add plus minus) (exp_pos _).le
    _ = _ := by
      rw [← two_mul,mul_assoc,mul_assoc,← Real.exp_add]
      rw [show (d:ℝ)*(q^2/2)+ -cutoff= -(q^2*d/2) by unfold cutoff; ring]
      ring

end
end ITPIRPreproc.MatchVec.Supplement.Rademacher

end

section

namespace ITPIRPreproc.MatchVec.Supplement.RowPair
open Matrix
noncomputable section

abbrev Block (h : ℕ) := (Fin h → ZMod 2) × ZMod 2

private def phase (x : ZMod 2) : ℤ := if x=0 then 1 else -1

def sign {h : ℕ} (a b : Fin (2^h)) (z : Block h) : ℝ :=
  ((phase (colVec a ⬝ᵥ z.1 + z.2) * phase (colVec b ⬝ᵥ z.1 + z.2) : ℤ) : ℝ)

theorem sign_unit {h : ℕ} (a b : Fin (2^h)) (z : Block h) : sign a b z=1 ∨ sign a b z= -1 := by
  unfold sign phase; split_ifs <;> norm_num

theorem inner_product {h H : ℕ} (a b : Fin (2^h)) (σ : Seed h H) :
    ((ip (rowVec σ a) (rowVec σ b) : ℤ) : ℝ) = ∑ j,sign a b (σ j) := by
  unfold ip
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold rowVec sign phase; split_ifs <;> norm_num

private theorem distinct_digit {h : ℕ} {a b : Fin (2^h)} (hne : a≠b) :
    ∃ j : Fin h,colVec a j ≠ colVec b j := by
  by_contra! same
  apply hne; apply Fin.ext; apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<h
  · have := same ⟨i,hi⟩
    dsimp [colVec] at this
    cases ha : a.val.testBit i <;> cases hb : b.val.testBit i <;> simp_all
  · have power : 2^h ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (a.isLt.trans_le power),Nat.testBit_lt_two_pow (b.isLt.trans_le power)]

private theorem flip_phase :
    ∀ x y da db : ZMod 2, da≠db → phase (x+da)*phase (y+db) = -(phase x*phase y) := by decide

/-- For any distinct pair of rows, translating the seed on a single
distinguishing binary digit reverses the product sign. -/
theorem involution {h : ℕ} (a b : Fin (2^h)) (hne : a≠b) :
    ∃ e : Block h ≃ Block h,∀ z,sign a b (e z) = -sign a b z := by
  obtain ⟨j,hj⟩ := distinct_digit hne
  let e : Block h ≃ Block h := Equiv.addRight (Pi.single j 1,0)
  refine ⟨e,?_⟩
  rintro ⟨g,t⟩
  change ((phase (colVec a ⬝ᵥ (g+Pi.single j 1)+(t+0)) *
    phase (colVec b ⬝ᵥ (g+Pi.single j 1)+(t+0)) : ℤ) : ℝ) = _
  simp only [add_zero,dotProduct_add,dotProduct_single_one]
  rw [add_right_comm _ (colVec a j) t,add_right_comm _ (colVec b j) t,flip_phase _ _ _ _ hj]
  simp [sign]

end
end ITPIRPreproc.MatchVec.Supplement.RowPair

end

section

namespace ITPIRPreproc.MatchVec.Supplement
open Real Finset
noncomputable section

/-- Union over distinct rows only. No independence between different pairs is needed. -/
theorem bad_seed_count (h H : ℕ) :
    ((univ.filter fun σ : Seed h H => ¬ IsGood σ).card : ℝ) ≤
      (Fintype.card (Seed h H) : ℝ) *
        (2*((2:ℝ)^h)^2*exp (-(mu H^2*(dim H:ℝ)/2))) := by
  classical
  let Row := Fin (2^h)
  let count := (Fintype.card (Seed h H) : ℝ)
  let cutoff := mu H*(dim H:ℝ)
  let rate := 2*exp (-(mu H^2*(dim H:ℝ)/2))
  let B (p : Row × Row) : Finset (Seed h H) := univ.filter fun σ =>
    p.1≠p.2 ∧ cutoff < |((ip (rowVec σ p.1) (rowVec σ p.2) : ℤ) : ℝ)|
  have small (p : Row × Row) : ((B p).card : ℝ) ≤ count*rate := by
    by_cases eq : p.1=p.2
    · simp [B,eq]; dsimp [count,rate]; positivity
    · obtain ⟨e,ef⟩ := RowPair.involution p.1 p.2 eq
      have tail := Rademacher.tail_count (RowPair.sign p.1 p.2) (RowPair.sign_unit p.1 p.2) e ef
        (mu H) (by unfold mu; positivity) (dim H)
      simpa only [B,eq,ne_eq,not_false_eq_true,true_and,RowPair.inner_product,cutoff,count,rate] using tail
  have cover : (univ.filter fun σ : Seed h H => ¬IsGood σ) ⊆ univ.biUnion B := by
    intro σ hσ
    have hbad := (mem_filter.mp hσ).2
    unfold IsGood at hbad
    push_neg at hbad
    obtain ⟨a,b,ne,far⟩ := hbad
    exact mem_biUnion.mpr ⟨(a,b),mem_univ _,mem_filter.mpr ⟨mem_univ _,ne,far⟩⟩
  have size := (card_le_card cover).trans card_biUnion_le
  calc
    _ ≤ ∑ p : Row × Row, ((B p).card : ℝ) := by exact_mod_cast size
    _ ≤ ∑ _ : Row × Row,count*rate := sum_le_sum fun p _ => small p
    _ = _ := by simp [Row,count,rate,Fintype.card_prod]; ring

theorem seed_exponent (h H : ℕ) (hH : h+64≤H) :
    2*((2:ℝ)^h)^2*exp (-(mu H^2*(dim H:ℝ)/2)) ≤ 2*exp (2*h*log 2-(H:ℝ)^2) := by
  have pos : 0<(H:ℝ) := by exact_mod_cast (show 0<H by omega)
  have hb : (H:ℝ)^2 ≤ mu H^2*(dim H:ℝ)/2 := by
    unfold mu dim; push_cast
    field_simp; nlinarith
  have two : (2:ℝ)^h=exp ((h:ℝ)*log 2) := by rw [exp_nat_mul,exp_log (by norm_num : 0<(2:ℝ))]
  rw [two, sq,← Real.exp_add,mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

theorem lemma_7_3 (h H : ℕ) (hh : 3 ≤ h) (hH : h + 64 ≤ H) :
    ((Finset.univ.filter fun σ : Seed h H => ¬ IsGood σ).card : ℝ) /
          (Fintype.card (Seed h H) : ℝ) ≤
        2 * ((2 : ℝ) ^ h) ^ 2 * Real.exp (-(mu H ^ 2 * (dim H : ℝ) / 2)) ∧
      2 * ((2 : ℝ) ^ h) ^ 2 * Real.exp (-(mu H ^ 2 * (dim H : ℝ) / 2)) ≤
        2 * Real.exp (2 * h * Real.log 2 - (H : ℝ) ^ 2) := by
  refine ⟨(div_le_iff₀ (by positivity)).mpr ?_,seed_exponent h H hH⟩
  simpa only [mul_comm (Fintype.card (Seed h H) : ℝ)] using bad_seed_count h H

end
end ITPIRPreproc.MatchVec.Supplement

end

open ITPIRPreproc.MatchVec ITPIRPreproc.MatchVec.Supplement

theorem solution (h H : ℕ) (hh : 3 ≤ h) (hH : h + 64 ≤ H) :
    ((Finset.univ.filter fun σ : Seed h H => ¬ IsGood σ).card : ℝ) /
          (Fintype.card (Seed h H) : ℝ) ≤
        2 * ((2 : ℝ) ^ h) ^ 2 * Real.exp (-(mu H ^ 2 * (dim H : ℝ) / 2)) ∧
      2 * ((2 : ℝ) ^ h) ^ 2 * Real.exp (-(mu H ^ 2 * (dim H : ℝ) / 2)) ≤
        2 * Real.exp (2 * h * Real.log 2 - (H : ℝ) ^ 2) :=
  lemma_7_3 h H hh hH

#print axioms solution
