-- Prove2me | solution 1 for NoisyOWMPC.lemma_5_9
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:05:07.058897+00:00
-- url     : https://prove2.me/submissions/1b7e2171-1d1e-4a7c-8267-21ede535dac5

import Mathlib
import Definitions.hex_9f.hex_7e.Def_NoisyOWMPC_accessTest
import Definitions.hex_58.hex_da.Def_NoisyOWMPC_concreteHalves
import Definitions.hex_d6.hex_83.Def_NoisyOWMPC_IsA8Family
import Definitions.hex_2c.hex_3e.Def_NoisyOWMPC_DMC

namespace NoisyOWMPC.Concentration
open Classical Real
noncomputable section

variable {A : Type} [Fintype A] {t : ℕ}
variable (W Z : Fin t → A → ℝ) (hw : ∀ s a, 0 ≤ W s a)
  (norm : ∀ s, ∑ a, W s a = 1)
  (center : ∀ s, ∑ a, W s a * Z s a = 0) (bound : ∀ s a, |Z s a| ≤ 1)
include hw norm center bound

theorem expMoment (q : ℝ) (hq : |q| ≤ 1) :
    ∑ w : Fin t → A, (∏ s, W s (w s)) * exp (q * ∑ s, Z s (w s)) ≤ exp (t * q^2) := by
  have single (s) : ∑ a, W s a * exp (q * Z s a) ≤ exp (q^2) := by
    calc
      _ ≤ ∑ a, W s a * (1 + q * Z s a + q^2) := by
        apply Finset.sum_le_sum; intro a _
        apply mul_le_mul_of_nonneg_left _ (hw s a)
        have hb := bound s a
        have hm : |q * Z s a| ≤ |q| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hb
        have ht := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hm.trans hq))).2
        have hs := sq_le_sq.mpr hm
        linarith
      _ = 1 + q^2 := by
        simp_rw [mul_add, mul_one, show ∀ a, W s a * (q * Z s a) = q * (W s a * Z s a) by intro; ring]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, norm, center]; ring
      _ ≤ _ := by linarith [Real.add_one_le_exp (q^2)]
  simp_rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun s a => W s a * exp (q * Z s a))]
  calc
    _ ≤ ∏ _ : Fin t, exp (q^2) := Finset.prod_le_prod
      (fun s _ => Finset.sum_nonneg fun a _ => mul_nonneg (hw s a) (exp_pos _).le)
      (fun s _ => single s)
    _ = _ := by simp [Real.exp_nat_mul]

theorem absTail (q d : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1) :
    (∑ w : Fin t → A, (∏ s, W s (w s)) *
      (if d ≤ |∑ s, Z s (w s)| then 1 else 0)) ≤ 2 * exp (t*q^2-q*d) := by
  let S := fun w : Fin t → A => ∑ s, Z s (w s)
  let P := fun w : Fin t → A => ∏ s, W s (w s)
  have mom (v : ℝ) (hv : |v| ≤ 1) :
      (∑ w, P w * exp (v*S w)) ≤ exp (t*v^2) := expMoment W Z hw norm center bound v hv
  have H (w) : (if d ≤ |S w| then (1:ℝ) else 0) ≤
      (exp (q*S w) + exp ((-q)*S w)) * exp (-(q*d)) := by
    split_ifs with h
    · rw [le_abs] at h
      rcases h with h | h
      · have hh := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hq)
        have he := mul_le_mul_of_nonneg_right hh (exp_pos (-(q*d))).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at he
        nlinarith [mul_nonneg (exp_pos ((-q)*S w)).le (exp_pos (-(q*d))).le]
      · have hh : q*d ≤ (-q)*S w := by nlinarith [mul_nonneg hq (show 0 ≤ -S w-d by linarith)]
        have he := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hh) (exp_pos (-(q*d))).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at he
        nlinarith [mul_nonneg (exp_pos (q*S w)).le (exp_pos (-(q*d))).le]
    · positivity
  calc
    _ ≤ ∑ w, P w * ((exp (q*S w) + exp ((-q)*S w)) * exp (-(q*d))) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (H w) (Finset.prod_nonneg fun s _ => hw s _)
    _ = ((∑ w, P w * exp (q*S w)) + ∑ w, P w * exp ((-q)*S w)) * exp (-(q*d)) := by
      simp only [← mul_assoc, mul_add, Finset.sum_mul, Finset.sum_add_distrib, add_mul]
    _ ≤ (exp (t*q^2) + exp (t*q^2)) * exp (-(q*d)) := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      exact add_le_add (mom q (by rwa [abs_of_nonneg hq])) (by simpa using mom (-q) (by simpa [abs_of_nonneg hq]))
    _ = _ := by rw [Real.exp_sub, Real.exp_neg]; ring
end
end NoisyOWMPC.Concentration

namespace NoisyOWMPC.AccessGap
open Classical Real
noncomputable section
variable {A : Type} [Fintype A] {n m : ℕ}
variable (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a=1) (row : Fin n → Fin m)

def excess (w : Fin n → A) (j : Fin m) (a : A) : ℝ :=
  ∑ s, if row s=j then (if w s=a then 1 else 0) - p a else 0

include hp hs
/-- Total absolute deviations of all row type tables. The sign-union cost
is exponential in the number of rows, and the tail exponent scales with
the number of individual samples. -/
theorem histogram_tail (η q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    (∑ w : Fin n → A, (∏ s, p (w s)) *
      (if η*n ≤ ∑ j, ∑ a, |excess p row w j a| then 1 else 0)) ≤
      (2:ℝ)^(m*Fintype.card A) * (2*exp (n*q^2-q*(η*n/2))) := by
  let Sign := Fin m → A → Bool
  let f := fun (u : Sign) j a => if u j a then (1:ℝ) else -1
  let μ := fun (u : Sign) j => ∑ a, p a*f u j a
  let Z := fun (u : Sign) (s : Fin n) a => (f u (row s) a-μ u (row s))/2
  have fb (u j a) : |f u j a| ≤ 1 := by unfold f; split <;> norm_num
  have mb (u j) : |μ u j| ≤ 1 := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    rw [← hs]; apply Finset.sum_le_sum; intro a _
    rw [abs_mul,abs_of_nonneg (hp a)]; exact mul_le_of_le_one_right (hp a) (fb ..)
  have cent (u s) : ∑ a, p a * Z u s a = 0 := by
    dsimp only [Z]; simp_rw [← mul_div_assoc,mul_sub,← Finset.sum_div,Finset.sum_sub_distrib,
      ← Finset.sum_mul,hs,one_mul]; simp [μ]
  have bounded (u s a) : |Z u s a| ≤ 1 := by
    dsimp only [Z]; rw [abs_div]; norm_num; rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    linarith [abs_sub (f u (row s) a) (μ u (row s)), fb u (row s) a, mb u (row s)]
  have transform (u : Sign) (w : Fin n → A) :
      ∑ j, ∑ a, f u j a*excess p row w j a = 2*∑ s, Z u s (w s) := by
    unfold excess; simp_rw [Finset.mul_sum]
    calc
      _ = ∑ s, ∑ j, ∑ a, f u j a *
          (if row s=j then (if w s=a then 1 else 0) - p a else 0) := by
        conv_rhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl; intro s _
        rw [Finset.sum_eq_single (row s)]
        · simp [mul_sub,sub_mul,mul_ite,ite_mul,Finset.sum_sub_distrib,Z,μ,mul_comm] <;> ring
        · intro j _ h; simp [Ne.symm h]
        · simp
  let I := fun (w : Fin n → A) (u : Sign) => if η*n/2 ≤ |∑ s, Z u s (w s)| then (1:ℝ) else 0
  have cover (w : Fin n → A) : (if η*n ≤ ∑ j, ∑ a, |excess p row w j a| then (1:ℝ) else 0) ≤ ∑ u, I w u := by
    have nn (u) : 0 ≤ I w u := by unfold I; split <;> norm_num
    split_ifs with h
    · let u : Sign := fun j a => decide (0 ≤ excess p row w j a)
      have eq (j a) : f u j a * excess p row w j a = |excess p row w j a| := by
        by_cases he : 0 ≤ excess p row w j a <;> simp [f,u,he,abs_of_nonneg,abs_of_neg,lt_of_not_ge]
      have ht := transform u w; simp only [eq] at ht
      have hit : I w u=1 := if_pos (by linarith [le_abs_self (∑ s, Z u s (w s))])
      rw [← hit]; exact Finset.single_le_sum (fun v _ => nn v) (Finset.mem_univ _)
    · exact Finset.sum_nonneg fun v _ => nn v
  calc
    _ ≤ ∑ w, ∑ u, (∏ s, p (w s))*I w u := by
      apply Finset.sum_le_sum; intro w _; rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (cover w) (Finset.prod_nonneg fun s _ => hp _)
    _ = ∑ u, ∑ w, (∏ s, p (w s))*I w u := Finset.sum_comm
    _ ≤ ∑ _ : Sign, 2*exp (n*q^2-q*(η*n/2)) := by
      exact Finset.sum_le_sum fun u _ => Concentration.absTail (fun _ => p) (Z u) (fun _ => hp)
        (fun _ => hs) (cent u) (bounded u) q _ hq hq'
    _ = _ := by simp [Sign,← pow_mul,Nat.mul_comm]
end
end NoisyOWMPC.AccessGap

namespace NoisyOWMPC.AccessGap
open Classical
noncomputable section
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i, Fintype (Y i)]

/-- Events depending only on the reconstructed table of candidate rows can
be bounded directly under the original access sampler coins. -/
theorem seed_event (C : ∀ j, DMC X (Y j)) (apx : ℕ → ∀ i, X → Y i → ℚ)
    (M : ℕ → ℕ) (i : Fin k) (Gr : (M ℓ G : ℕ) → LayeredGraph M)
    (τ : ℚ) (e0 : Y i → ℚ) (lam : ℕ)
    (E : AccSt X Y i (M lam) (gAcc Gr M lam).h → Prop) :
    wprob ((accessTest C apx M i Gr τ e0).seedW lam) (fun z => E z.1) =
      wprob (accBaseW C i (M lam) (gAcc Gr M lam).h) (fun b => E (accStOf b)) := by
  let G := gAcc Gr M lam
  let W := accBaseW C i (M lam) G.h
  let sample := fun st => wprob W (fun b => accStOf b = st)
  unfold wprob
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ st, if E st then sample st else 0 := by
      apply Finset.sum_congr rfl; intro st _
      change (∑ _ : Fin G.κ → Bool, if E st then sample st*(1/2:ℝ)^G.κ else 0) = _
      by_cases h : E st
      · simp [h,nsmul_eq_mul,one_div,← mul_assoc,mul_comm,mul_left_comm]
      · simp [h]
    _ = ∑ st, ∑ b, if accStOf b = st ∧ E st then W b else 0 := by
      apply Finset.sum_congr rfl; intro st _
      by_cases h : E st <;> simp [sample,wprob,h] <;> congr 1 <;> ext <;> simp
    _ = _ := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _
      rw [Finset.sum_eq_single (accStOf b)]
      · simp [W,G]
      · intro st _ h; simp [Ne.symm h]
      · simp
end
end NoisyOWMPC.AccessGap

namespace NoisyOWMPC.AccessGap
open Classical Real Filter
noncomputable section

def rowIndex (m : ℕ) : (Fin m × Fin (m^2)) ≃ Fin (m^3) :=
  finProdFinEquiv.trans (finCongr (by ring))

theorem excess_count {A : Type} [Fintype A] (m : ℕ) (p : A → ℝ)
    (w : Fin (m^3) → A) (j : Fin m) (a : A) :
    excess p (fun s => ((rowIndex m).symm s).1) w j a =
    ((Finset.univ.filter fun s => rowOf (asRows w) j s=a).card:ℝ) - (m:ℝ)^2*p a := by
  unfold excess; rw [← Equiv.sum_comp (rowIndex m),Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]; rw [Finset.sum_eq_single j]
  · simp only [if_true,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
    congr 1; rw [Finset.card_filter]; push_cast; rfl
  · intro b _ h; simp [h]
  · simp

variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i, Fintype (Y i)] {i : Fin k}

def jointLaw (C : ∀ j, DMC X (Y j)) (i : Fin k) (a : X × ZOut Y i) : ℝ :=
  (Fintype.card X:ℝ)⁻¹ * otherP C i a.1 a.2

def tableError (C : ∀ j, DMC X (Y j)) (i : Fin k) {m h : ℕ} (st : AccSt X Y i m h) : ℝ :=
  ∑ j, ∑ a : X × ZOut Y i, |((st.2.1 j a.1 a.2).val:ℝ)-(m:ℝ)^2*jointLaw C i a|

theorem sampler_histogram [Nonempty X] (C : ∀ j, DMC X (Y j)) (m h : ℕ) (η q : ℝ)
    (hq : 0 ≤ q) (hq' : q ≤ 1) :
    wprob (accBaseW C i m h) (fun b => η*(m:ℝ)^3 ≤ tableError C i (accStOf b)) ≤
      (2:ℝ)^(m*Fintype.card (X × ZOut Y i)) *
        (2*exp ((m:ℝ)^3*q^2-q*(η*(m:ℝ)^3/2))) := by
  let p := jointLaw C i
  have hp (a) : 0 ≤ p a := mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => (C j).nonneg _ _)
  have zn (a : X) : ∑ z, otherP C i a z=1 := by
    unfold otherP; rw [← Fintype.prod_sum]; simp [DMC.sum_one]
  have norm : ∑ a, p a=1 := by
    rw [Fintype.sum_prod_type]; dsimp only [p,jointLaw]
    simp only [← Finset.mul_sum,zn,mul_one]
    simp [nsmul_eq_mul,Fintype.card_ne_zero]
  let row := fun s => ((rowIndex m).symm s).1
  let F := fun (w : Fin (m^3) → X × ZOut Y i) =>
    if η*(m:ℝ)^3 ≤ ∑ j, ∑ a, |excess p row w j a| then (1:ℝ) else 0
  have hist := histogram_tail p hp norm row η q hq hq'
  push_cast at hist
  apply le_trans _ hist
  let V := Fin m → Fin h → Equiv.Perm (Fin (m^2))
  let P := fun (x : Fin (m^3) → X) (z : Fin (m^3) → ZOut Y i) =>
    ∏ s, p (x s,z s)
  let W := fun (z : Fin (m^3) → ZOut Y i) (v : V) =>
    ∏ j, ∏ l, presW (rowOf (asRows z) j) (v j l)
  have mass (z) : ∑ v, W z v=1 := by
    have one (j : Fin m) : ∑ e : Equiv.Perm (Fin (m^2)), presW (rowOf (asRows z) j) e = 1 := by
      have non : (Finset.univ.filter (PresSets (rowOf (asRows z) j))).Nonempty :=
        ⟨Equiv.refl _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ => rfl⟩⟩
      simp [presW,← Finset.sum_filter,(Finset.card_pos.mpr non).ne']
    dsimp [W,V]; rw [← Fintype.prod_sum (fun j (v : Fin h → Equiv.Perm (Fin (m^2))) => ∏ l, presW (rowOf (asRows z) j) (v l))]
    have inner (j : Fin m) : (∑ v : Fin h → Equiv.Perm (Fin (m^2)), ∏ l, presW (rowOf (asRows z) j) (v l)) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin h) e => presW (rowOf (asRows z) j) e)]
      simp [one]
    simp [inner]
  have weight (x z v) : accBaseW C i m h (x,z,v) = P x z * W z v := by
    dsimp [accBaseW,P,W,p,jointLaw,unifW]
    simp [Finset.prod_mul_distrib,one_div]
  have stat (x z v) : tableError C i (accStOf (x,z,v) : AccSt X Y i m h) =
      ∑ j, ∑ a, |excess p row (fun s => (x s,z s)) j a| := by
    unfold tableError; apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; rintro ⟨a,c⟩ _
    rw [show excess p row _ j (a,c) = _ from excess_count m p (fun s => (x s,z s)) j (a,c)]
    simp [accStOf,accWeight,rowOf,asRows,Prod.mk.injEq,p] <;> (congr 3; apply congrArg Finset.card; apply Finset.filter_congr_decidable)
  let e : ((Fin (m^3) → X) × (Fin (m^3) → ZOut Y i)) ≃ (Fin (m^3) → X × ZOut Y i) :=
    Equiv.arrowProdEquivProdArrow _ _ _ |>.symm
  change wprob _ _ ≤ ∑ w, (∏ s, p (w s))*F w
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  unfold wprob; rw [Fintype.sum_prod_type]; apply Finset.sum_le_sum; intro x _
  rw [Fintype.sum_prod_type]; apply Finset.sum_le_sum; intro z _
  change (∑ v : V, if η*(m:ℝ)^3 ≤ tableError C i (accStOf (x,z,v)) then accBaseW C i m h (x,z,v) else 0) ≤
    P x z * F (fun s => (x s,z s))
  simp_rw [stat,weight]
  dsimp [F]
  split_ifs
  · rw [← Finset.mul_sum,mass]
  · simp
end
end NoisyOWMPC.AccessGap

namespace NoisyOWMPC.AccessGap
open Classical
noncomputable section

variable {k m : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i,Fintype (Y i)] {i : Fin k}

/-- Reconstruction selects one permutation of each input row. The symbol
counts of the concatenation therefore agree with the marginal of the stored
tables for every seed, even on base coins of zero weight. -/
theorem recons_count (G : LayeredGraph m) (b : AccBase X Y i m G.h)
    (σ : Fin G.κ → Bool) (a : X) :
    (Finset.univ.filter fun s => accRecons G (accStOf b) σ s = a).card =
    ∑ j, ∑ c, ((accStOf b).2.1 j a c).val := by
  rcases b with ⟨x,z,v⟩
  have marginal (j : Fin m) :
      (∑ c, (accWeight (rowOf (asRows x) j) (rowOf (asRows z) j) a c).val) =
        (Finset.univ.filter fun s => rowOf (asRows x) j s = a).card := by
    simp only [accWeight,Finset.card_filter]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro s _
    by_cases hx : rowOf (asRows x) j s=a <;> simp [hx]
  change _ = ∑ j, ∑ c, (accWeight (rowOf (asRows x) j) (rowOf (asRows z) j) a c).val
  simp_rw [marginal]
  simp only [Finset.card_filter]
  rw [← Equiv.sum_comp (rowIndex m),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro j _
  simp only [accRecons,rowIndex,Equiv.trans_apply,finCongr_apply,Fin.cast_cast,Fin.cast_eq_self,Equiv.symm_apply_apply,accStOf]
  change (∑ s, if permRow (v j (G.γ j σ)) (rowOf (asRows x) j) s = a then 1 else 0) = _
  exact (v j (G.γ j σ)).symm.sum_comp (fun s => if rowOf (asRows x) j s=a then (1:ℕ) else 0)

/-- The total table error controls every reconstructed input marginal
simultaneously, without any union bound over graph seeds. -/
theorem recons_marginal (C : ∀ j, DMC X (Y j)) (G : LayeredGraph m)
    (b : AccBase X Y i m G.h) (σ : Fin G.κ → Bool) (a : X) :
    |((Finset.univ.filter fun s => accRecons G (accStOf b) σ s = a).card : ℝ) -
      (m:ℝ)^3*(Fintype.card X:ℝ)⁻¹| ≤ tableError C i (accStOf b) := by
  let err := fun (j : Fin m) (v : X × ZOut Y i) =>
    (((accStOf b).2.1 j v.1 v.2).val:ℝ) - (m:ℝ)^2 * jointLaw C i v
  have zn : ∑ z, otherP C i a z=1 := by unfold otherP; rw [← Fintype.prod_sum]; simp [DMC.sum_one]
  have center : (∑ c : ZOut Y i, (m:ℝ)^2*jointLaw C i (a,c)) =
      (m:ℝ)^2*(Fintype.card X:ℝ)⁻¹ := by
    simp only [jointLaw,← mul_assoc,← Finset.mul_sum,zn,mul_one]
  rw [recons_count]; push_cast
  change _ ≤ ∑ j, ∑ v, |err j v|
  calc
    _ = |∑ j, ∑ c, err j (a,c)| := by
      dsimp only [err]; simp_rw [Finset.sum_sub_distrib,center]
      simp [nsmul_eq_mul]; ring_nf
    _ ≤ ∑ j, |∑ c, err j (a,c)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum; intro j _
      rw [Fintype.sum_prod_type]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.single_le_sum
        (fun u _ => Finset.sum_nonneg fun c _ => abs_nonneg (err j (u,c))) (Finset.mem_univ a))
end
end NoisyOWMPC.AccessGap

namespace NoisyOWMPC.AccessGap
open Classical
noncomputable section
variable {k m : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i,Fintype (Y i)] {i : Fin k}

private theorem ratio_count {A B : Type} {n : ℕ} (x : Fin n → A) (y : Fin n → B) (a : A) (b : B) :
    ((Finset.univ.filter fun s => x s=a ∧ y s=b).card:ℝ) =
      (ratio x y a b:ℝ) * ((Finset.univ.filter fun s => x s=a).card:ℝ) := by
  classical
  unfold ratio
  split_ifs with h
  · push_cast
    exact (div_mul_cancel₀ _ (by exact_mod_cast h.ne')).symm
  · have hc := Finset.card_le_card (show (Finset.univ.filter fun s => x s=a ∧ y s=b) ⊆
        (Finset.univ.filter fun s => x s=a) from
          fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ s,(Finset.mem_filter.mp hs).2.1⟩)
    have zero : (Finset.univ.filter fun s => x s=a ∧ y s=b).card=0 := by omega
    simp [zero]

/-- Unnormalized form of the aggregate acceptance premise of row_discrepancy.
Every accepted query satisfies it on a typical base table, simultaneously
over the seed and query. -/
theorem accepted_count_bound (C : ∀ j, DMC X (Y j)) (apx : ℕ → ∀ j, X → Y j → ℚ)
    (ha : IsApx C apx) (G : LayeredGraph m) (coins : AccBase X Y i m G.h)
    (σ : Fin G.κ → Bool) (y : Fin (m^3) → Y i) (lam : ℕ) (η : ℝ)
    (slack : (2:ℝ)^(-(lam:ℤ)) + 1/(m:ℝ) ≤ η)
    (typ : tableError C i (accStOf coins) ≤ η*(m:ℝ)^3)
    (accepted : accPred apx i m lam (accRecons G (accStOf coins) σ) y = true)
    (a : X) (b : Y i) :
    ((Finset.univ.filter fun s => accRecons G (accStOf coins) σ s = a ∧ y s=b).card:ℝ) ≤
      (m:ℝ)^3*((Fintype.card X:ℝ)⁻¹*(C i).P a b+2*η) := by
  let x := accRecons G (accStOf coins) σ
  let f : ℝ := (Finset.univ.filter fun s => x s=a).card
  let n := (m:ℝ)^3
  let ρ := (Fintype.card X:ℝ)⁻¹
  let B := (C i).P a b
  have fpos : 0 ≤ f := by dsimp [f]; positivity
  have fn : f ≤ n := by
    have h := Finset.card_filter_le (Finset.univ : Finset (Fin (m^3))) (fun s => x s=a)
    simpa [f,n] using (Nat.cast_le (α := ℝ)).mpr h
  have marg : f ≤ n*ρ+η*n := by
    have h := (le_abs_self _).trans ((recons_marginal C G coins σ a).trans typ)
    change f-n*ρ ≤ η*n at h; linarith
  have hB : 0 ≤ B := (C i).nonneg _ _
  have hB' : B ≤ 1 := by
    rw [← (C i).sum_one a]; exact Finset.single_le_sum (fun u _ => (C i).nonneg a u) (Finset.mem_univ b)
  have ηpos : 0 ≤ η := le_trans (by positivity) slack
  have rr := (of_decide_eq_true accepted) a b
  have rr' : (ratio x y a b:ℝ) ≤ (apx lam i a b:ℝ) + 1/(m:ℝ) := by
    have H := Rat.cast_le (K := ℝ) |>.mpr rr
    push_cast at H
    exact H
  have hit : (ratio x y a b:ℝ) ≤ B+η := by linarith [(ha.1 lam i a b).2]
  rw [ratio_count]
  change (ratio x y a b:ℝ)*f ≤ n*(ρ*B+2*η)
  calc
    _ ≤ (B+η)*f := mul_le_mul_of_nonneg_right hit fpos
    _ ≤ B*(n*ρ+η*n)+η*n := by
      linarith [mul_le_mul_of_nonneg_left marg hB,mul_le_mul_of_nonneg_left fn ηpos]
    _ ≤ _ := by
      nlinarith [mul_le_mul_of_nonneg_right hB' (show 0 ≤ η*n by dsimp [n]; positivity)]
end
end NoisyOWMPC.AccessGap

namespace NoisyOWMPC.AccessGap
open Classical
noncomputable section
variable {k m : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i,Fintype (Y i)] {i : Fin k}

/-- Empirical law of a pair of rows in real arithmetic. -/
def rowPair {A B : Type} {t : ℕ} (x : Fin t → A) (y : Fin t → B) (a : A) (b : B) : ℝ :=
  ((Finset.univ.filter fun s => x s=a ∧ y s=b).card:ℝ)/t

/-- The exact acceptance premise of the row discrepancy lemma, with row
frequencies normalized by m². -/
theorem accepted_row_bound (C : ∀ j, DMC X (Y j)) (apx : ℕ → ∀ j, X → Y j → ℚ)
    (ha : IsApx C apx) (G : LayeredGraph m) (coins : AccBase X Y i m G.h)
    (σ : Fin G.κ → Bool) (y : Fin (m^3) → Y i) (lam : ℕ) (η : ℝ) (hm : 0 < m)
    (slack : (2:ℝ)^(-(lam:ℤ)) + 1/(m:ℝ) ≤ η)
    (typ : tableError C i (accStOf coins) ≤ η*(m:ℝ)^3)
    (accepted : accPred apx i m lam (accRecons G (accStOf coins) σ) y = true)
    (a : X) (b : Y i) :
    (∑ j, rowPair ((accStOf coins).2.2 j (G.γ j σ)) (rowOf (asRows y) j) a b) ≤
      (m:ℝ)*((Fintype.card X:ℝ)⁻¹*(C i).P a b+2*η) := by
  have H := accepted_count_bound C apx ha G coins σ y lam η slack typ accepted a b
  have counts : (Finset.univ.filter fun s => accRecons G (accStOf coins) σ s=a ∧ y s=b).card =
      ∑ j, (Finset.univ.filter fun s => (accStOf coins).2.2 j (G.γ j σ) s=a ∧ rowOf (asRows y) j s=b).card := by
    simp only [Finset.card_filter]
    rw [← Equiv.sum_comp (rowIndex m),Fintype.sum_prod_type]
    simp only [accRecons,rowIndex,Equiv.trans_apply,finCongr_apply,Fin.cast_cast,Fin.cast_eq_self,Equiv.symm_apply_apply,rowOf,asRows]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro s _
    congr 1 <;> apply Subsingleton.elim
  rw [counts] at H
  push_cast at H
  unfold rowPair; rw [← Finset.sum_div]
  apply (div_le_iff₀ (by positivity)).mpr
  push_cast
  exact H.trans_eq (by ring)
end
end NoisyOWMPC.AccessGap

namespace NoisyOWMPC.AccessGap
open Classical
noncomputable section
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

def simulate (E : X → Z → ℝ) (K : Z → Y → ℝ) (x : X) (y : Y) : ℝ :=
  ∑ z, E x z * K z y

private theorem row_sum (E : X → Z → ℝ) (hE : ∀ x, ∑ z, E x z = 1)
    {K : Z → Y → ℝ} (hK : IsStoch K) (x : X) : ∑ y, simulate E K x y = 1 := by
  unfold simulate; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,hK.2,mul_one]; exact hE x

/-- A fixed positive one-sided coordinate gap works simultaneously for every
stochastic postprocessing. Its sign matches the upper access threshold. -/
theorem positive_gap (B : DMC X Y) (E : X → Z → ℝ) (hE : ∀ x, ∑ z, E x z = 1)
    (hnd : ¬ Degraded B.P E) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ K : Z → Y → ℝ, IsStoch K →
      ∃ x y, B.P x y + δ ≤ simulate E K x y := by
  let S := Z → stdSimplex ℝ Y
  let val := fun (s : S) (z : Z) => (s z).1
  have st (s : S) : IsStoch (val s) := ⟨fun z => (s z).2.1, fun z => (s z).2.2⟩
  let loss := fun s : S => ∑ x, ∑ y, max (simulate E (val s) x y - B.P x y) 0
  have cont : Continuous loss := by
    have ev (z : Z) (y : Y) : Continuous (fun s : S => val s z y) :=
      (continuous_apply y).comp (continuous_subtype_val.comp (continuous_apply z))
    unfold loss simulate
    exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
      ((continuous_finsetSum _ fun z _ => continuous_const.mul (ev z y)).sub continuous_const).max continuous_const
  have witness (s : S) : ∃ x y, B.P x y < simulate E (val s) x y := by
    by_contra! h
    apply hnd
    refine ⟨val s,st s,fun x y => ?_⟩
    have eqs : (∑ b, simulate E (val s) x b) = ∑ b, B.P x b := by rw [row_sum E hE (st s), B.sum_one]
    have hh := (Finset.sum_eq_sum_iff_of_le (fun b (_ : b ∈ Finset.univ) => h x b)).mp eqs
    exact (hh y (Finset.mem_univ y)).symm
  by_cases hs : Nonempty S
  · obtain ⟨s,_,hmin⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := S)) cont.continuousOn
    obtain ⟨x,y,h⟩ := witness s
    have pos : 0 < loss s := by
      have h1 := Finset.single_le_sum (s := Finset.univ) (f := fun b => max (simulate E (val s) x b - B.P x b) 0)
        (fun b _ => le_max_right _ _) (Finset.mem_univ y)
      have h2 := Finset.single_le_sum (s := Finset.univ) (f := fun a => ∑ b, max (simulate E (val s) a b - B.P a b) 0)
        (fun a _ => Finset.sum_nonneg fun b _ => le_max_right _ _) (Finset.mem_univ x)
      exact ((sub_pos.mpr h).trans_le (le_max_left _ _)).trans_le (h1.trans h2)
    let N : ℝ := (Fintype.card X : ℝ)*Fintype.card Y
    have hN : 0 ≤ N := by unfold N; positivity
    let δ := loss s / (N+1)
    have hd : 0 < δ := div_pos pos (by linarith)
    refine ⟨δ,hd,fun K hK => ?_⟩
    let k : S := fun z => ⟨K z,hK.1 z,hK.2 z⟩
    by_contra! hbad
    have up : loss k ≤ N*δ := by
      calc
        _ ≤ ∑ _ : X, ∑ _ : Y, δ := by
          apply Finset.sum_le_sum; intro a _
          apply Finset.sum_le_sum; intro b _
          exact max_le (by change simulate E K a b - B.P a b ≤ δ; linarith [hbad a b]) hd.le
        _ = _ := by simp [N,mul_assoc]
    have lo : loss s ≤ loss k := hmin (Set.mem_univ k)
    have eq : δ*(N+1) = loss s := div_mul_cancel₀ _ (by linarith)
    linarith
  · refine ⟨1,zero_lt_one,fun K hK => False.elim (hs ⟨fun z => ⟨K z,hK.1 z,hK.2 z⟩⟩)⟩

theorem receiver_gap {k : ℕ} {A : Fin k → Type} [∀ i, Fintype (A i)] (C : ∀ i, DMC X (A i))
    (i : Fin k) (hnd : ¬ Degraded (C i).P (minusP C i)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ K : (∀ j : {j : Fin k // j ≠ i}, A j) → A i → ℝ,
      IsStoch K → ∃ x y, (C i).P x y + δ ≤ simulate (minusP C i) K x y := by
  apply positive_gap (C i) _ _ hnd
  intro x; unfold minusP; rw [← Fintype.prod_sum]; simp [DMC.sum_one]
end
end NoisyOWMPC.AccessGap

namespace NoisyOWMPC.AccessGap
open Classical
noncomputable section
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

/-- For any query, an upper bound on its aggregate pair counts forces a
large sum of row discrepancies, up to the error of the row type tables. -/
theorem row_discrepancy (B : DMC X Y) (E : X → Z → ℝ) (δ : ℝ)
    (gap : ∀ K : Z → Y → ℝ, IsStoch K → ∃ x y, B.P x y + δ ≤ simulate E K x y)
    {M : ℕ} (hm : 0 < M) (ρ ε : ℝ) (hρ : 0 ≤ ρ)
    (K : Fin M → Z → Y → ℝ) (hk : ∀ j, IsStoch (K j))
    (J : Fin M → X → Z → ℝ) (P : Fin M → X → Y → ℝ)
    (accepted : ∀ x y, ∑ j, P j x y ≤ (M:ℝ)*(ρ*B.P x y+ε)) :
    (M:ℝ)*(ρ*δ-ε) ≤
      ∑ j, ((∑ x, ∑ y, |P j x y - simulate (J j) (K j) x y|) +
        ∑ x, ∑ z, |J j x z - ρ*E x z|) := by
  let A := fun z y => (∑ j, K j z y)/(M:ℝ)
  have hM : 0 < (M:ℝ) := by exact_mod_cast hm
  have st : IsStoch A := by
    constructor
    · intro z y; exact div_nonneg (Finset.sum_nonneg fun j _ => (hk j).1 z y) hM.le
    · intro z; unfold A; rw [← Finset.sum_div,Finset.sum_comm]
      simp [(fun j => (hk j).2 z),ne_of_gt hM]
  obtain ⟨x,y,h⟩ := gap A st
  have scaled : (M:ℝ)*ρ*simulate E A x y = ∑ j, ρ * simulate E (K j) x y := by
    unfold simulate A
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro z _
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    field_simp
  have subrow (j : Fin M) :
      ρ * simulate E (K j) x y - P j x y ≤
      (∑ a, ∑ b, |P j a b - simulate (J j) (K j) a b|) +
      ∑ a, ∑ z, |J j a z - ρ*E a z| := by
    have norm (z) : K j z y ≤ 1 := by
      rw [← (hk j).2 z]; exact Finset.single_le_sum (fun b _ => (hk j).1 z b) (Finset.mem_univ y)
    have err : ρ*simulate E (K j) x y - simulate (J j) (K j) x y ≤ ∑ z, |J j x z-ρ*E x z| := by
      unfold simulate; rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum; intro z _
      calc
        _ = (ρ*E x z-J j x z)*K j z y := by ring
        _ ≤ |ρ*E x z-J j x z| * K j z y := mul_le_mul_of_nonneg_right (le_abs_self _) ((hk j).1 _ _)
        _ ≤ _ := by rw [abs_sub_comm]; exact mul_le_of_le_one_right (abs_nonneg _) (norm z)
    have pair := Finset.single_le_sum (f := fun b => |P j x b-simulate (J j) (K j) x b|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y)
    have S := Finset.single_le_sum (f := fun a => ∑ b, |P j a b-simulate (J j) (K j) a b|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ x)
    have U := Finset.single_le_sum (f := fun a => ∑ z, |J j a z-ρ*E a z|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ x)
    linarith [neg_le_abs (P j x y-simulate (J j) (K j) x y)]
  have agg := Finset.sum_le_sum (s := Finset.univ) (fun j _ => subrow j)
  rw [Finset.sum_sub_distrib, ← scaled] at agg
  nlinarith [accepted x y,mul_le_mul_of_nonneg_left h (mul_nonneg hM.le hρ)]
end
end NoisyOWMPC.AccessGap

namespace NoisyOWMPC.AccessGap
open Classical
noncomputable section
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i, Fintype (Y i)]

/-- The channel used by the access sampler has the same gap as the public
nondegradation hypothesis, including the change of output index type. -/
theorem access_gap (C : ∀ j, DMC X (Y j)) (i : Fin k) (hnd : ¬Degraded (C i).P (minusP C i)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ K : ZOut Y i → Y i → ℝ, IsStoch K →
      ∃ x y, (C i).P x y + δ ≤ simulate (otherP C i) K x y := by
  let e : {j : Fin k // j ≠ i} ≃ {j : Fin k // j ∈ Finset.univ.erase i} :=
    Equiv.subtypeEquivRight (fun j => by simp)
  let f : (∀ j : {j : Fin k // j ≠ i}, Y j) ≃ ZOut Y i :=
    Equiv.piCongr e (fun _ => Equiv.refl _)
  obtain ⟨δ,hd,H⟩ := receiver_gap C i hnd
  refine ⟨δ,hd,fun K hK => ?_⟩
  obtain ⟨x,y,h⟩ := H (fun z => K (f z)) ⟨fun z => hK.1 _,fun z => hK.2 _⟩
  refine ⟨x,y,h.trans_eq ?_⟩
  unfold simulate; rw [← Equiv.sum_comp f]
  apply Finset.sum_congr rfl; intro z _
  unfold minusP otherP
  rw [← Equiv.prod_comp e]
  congr 1

theorem empirical_stoch {i : Fin k} {Z : Type} (e0 : Y i → ℚ) (hn : ∀ b, 0 ≤ e0 b)
    (hs : ∑ b, e0 b=1) {t : ℕ} (z : Fin t → Z) (y : Fin t → Y i) :
    IsStoch (fun c b => (kzy e0 z y b c : ℝ)) := by
  constructor
  · intro c b; apply Rat.cast_nonneg.mpr; unfold kzy; split <;> first | positivity | apply hn
  · intro c; change (∑ b, (kzy e0 z y b c : ℝ)) = 1
    rw [← Rat.cast_sum]; norm_cast
    unfold kzy
    split_ifs with h
    · rw [← Finset.sum_div,div_eq_one_iff_eq (by exact_mod_cast h.ne')]
      exact_mod_cast (show (∑ b, (Finset.univ.filter fun s => z s=c ∧ y s=b).card) =
        (Finset.univ.filter fun s => z s=c).card by
          simp only [Finset.card_filter]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl
          intro s _; by_cases he : z s=c <;> simp [he])
    · exact hs
end
end NoisyOWMPC.AccessGap

namespace NoisyOWMPC.AccessGap
open Classical
noncomputable section

variable {k M : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i, Fintype (Y i)]
variable {i : Fin k} (G : LayeredGraph M) (τ : ℚ) (e0 : Y i → ℚ)
    (st : AccSt X Y i M G.h) (y : Fin (M^3) → Y i)

def candidates (j : Fin M) : Finset (Fin G.h) := Finset.univ.filter fun ζ =>
  accHit τ e0 (rowOf (asRows st.1) j) (st.2.1 j) (st.2.2 j ζ) (rowOf (asRows y) j)

/-- Exactly the layers where the true label passes the empirical hit test and
the decoder keeps the list count towards reconstruction. -/
theorem recover_iff {T L : ℕ} (hG : G.IsListRec (M * M^2) T L) (σ : Fin G.κ → Bool) :
    σ ∈ accRec G τ e0 st y ↔ T ≤ (Finset.univ.filter fun j =>
      (candidates G τ e0 st y j).card ≤ M^2 ∧ G.γ j σ ∈ candidates G τ e0 st y j).card := by
  let raw := candidates G τ e0 st y
  let keep := fun j => if (raw j).card ≤ M^2 then raw j else ∅
  let Λ := Finset.univ.filter fun p : Fin M × Fin G.h => p.2 ∈ keep p.1
  have size (j) : (keep j).card ≤ M^2 := by dsimp [keep]; split <;> simp_all
  have count : Λ.card ≤ M * M^2 := by
    calc
      _ = ∑ p : Fin M × Fin G.h, if p.2 ∈ keep p.1 then 1 else 0 := by unfold Λ; rw [Finset.card_filter]
      _ = ∑ j, (keep j).card := by
        rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro j _
        rw [← Finset.card_filter]; simp
      _ ≤ ∑ _ : Fin M, M^2 := Finset.sum_le_sum fun j _ => size j
      _ = _ := by simp
  change σ ∈ G.recov Λ ↔ _
  rw [← List.mem_toFinset, hG.2.2.2 Λ count, Finset.mem_filter]
  simp only [Finset.mem_univ,true_and]
  have eq (j) : (j,G.γ j σ) ∈ Λ ↔ (raw j).card ≤ M^2 ∧ G.γ j σ ∈ raw j := by
    by_cases h : (raw j).card ≤ M^2 <;> simp [Λ,keep,h]
  simp only [LayeredGraph.hits,eq,raw]

end
end NoisyOWMPC.AccessGap

namespace NoisyOWMPC.AccessGap
open Classical
noncomputable section

/-- A discrepancy budget that tolerates discarded layers. A missed seed
costs at most T surviving hits, plus every row whose raw list overflows. -/
theorem failure_budget {k M : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i, Fintype (Y i)]
    {i : Fin k} (G : LayeredGraph M) (τ : ℚ) (e0 : Y i → ℚ) (st : AccSt X Y i M G.h)
    (y : Fin (M^3) → Y i) (σ : Fin G.κ → Bool) {T L : ℕ} (hG : G.IsListRec (M*M^2) T L)
    (miss : σ ∉ accRec G τ e0 st y) (d : Fin M → ℝ) (hτ : 0 ≤ τ)
    (cap : ∀ j, d j ≤ 2)
    (hit : ∀ j, 4*(τ:ℝ) ≤ d j → G.γ j σ ∈ candidates G τ e0 st y j) :
    ∑ j, d j ≤ M*(4*(τ:ℝ)) + 2*((T:ℝ) +
      ((Finset.univ.filter fun j => M^2 < (candidates G τ e0 st y j).card).card:ℝ)) := by
  let raw := candidates G τ e0 st y
  let good := fun j => (raw j).card ≤ M^2 ∧ G.γ j σ ∈ raw j
  let overflow := fun j => M^2 < (raw j).card
  have small : (Finset.univ.filter good).card < T :=
    lt_of_not_ge (fun h => miss ((recover_iff G τ e0 st y hG σ).2 h))
  have hs : ((Finset.univ.filter good).card:ℝ) ≤ T := by exact_mod_cast small.le
  have pos : (0:ℝ) ≤ 4*τ := by exact_mod_cast (show (0:ℚ) ≤ 4*τ by positivity)
  have each (j) : d j ≤ 4*(τ:ℝ) + 2*((if good j then 1 else 0) + (if overflow j then 1 else 0)) := by
    by_cases g : good j <;> by_cases o : overflow j <;> simp [g,o]
    all_goals first | linarith [cap j] | exact le_of_not_ge (fun h => g ⟨Nat.le_of_not_gt o,hit j h⟩)
  have S := Finset.sum_le_sum (s := Finset.univ) (fun j _ => each j)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum _ _ (2:ℝ), Finset.sum_add_distrib] at S
  have ind (p : Fin M → Prop) [DecidablePred p] :
      (∑ j, if p j then (1:ℝ) else 0) = (Finset.univ.filter p).card := by
    rw [Finset.card_filter]; push_cast; rfl
  rw [ind good, ind overflow] at S
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at S
  change _ ≤ _ + 2*((T:ℝ) + ((Finset.univ.filter overflow).card:ℝ))
  linarith
end
end NoisyOWMPC.AccessGap

namespace NoisyOWMPC.AccessGap
open Classical Real
noncomputable section

/-- For independent labels, union over both the row query and the subsets
of labels that could witness overflow. -/
theorem independent_overflow {Q L A : Type} [Fintype Q] [Fintype L] [Fintype A]
    (W : L → A → ℝ) (hw : ∀ j a, 0 ≤ W j a) (norm : ∀ j, ∑ a, W j a=1)
    (hit : Q → L → A → Prop) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ y j, ∑ a, W j a * (if hit y j a then 1 else 0) ≤ b) (k : ℕ) :
    (∑ w : L → A, (∏ j, W j (w j)) *
      (if ∃ y, k ≤ (Finset.univ.filter fun j => hit y j (w j)).card then 1 else 0)) ≤
        Fintype.card Q * ((Fintype.card L).choose k : ℝ) * b^k := by
  let S := Finset.univ.powersetCard k (α := L)
  let I := fun (y : Q) (s : Finset L) (w : L → A) =>
    if ∀ j ∈ s, hit y j (w j) then (1:ℝ) else 0
  have non (y s w) : 0 ≤ I y s w := by unfold I; split <;> norm_num
  have cover (w : L → A) :
      (if ∃ y, k ≤ (Finset.univ.filter fun j => hit y j (w j)).card then (1:ℝ) else 0) ≤
      ∑ y, ∑ s ∈ S, I y s w := by
    split_ifs with yes
    · obtain ⟨y,hy⟩ := yes
      obtain ⟨s,hs,he⟩ := Finset.exists_subset_card_eq hy
      have mem : s ∈ S := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,he⟩
      have full : I y s w=1 := if_pos fun j hj => (Finset.mem_filter.mp (hs hj)).2
      rw [← full]
      exact (Finset.single_le_sum (fun u _ => non y u w) mem).trans
        (Finset.single_le_sum (fun v _ => Finset.sum_nonneg fun u _ => non v u w) (Finset.mem_univ y))
    · exact Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun s _ => non y s w
  let P := fun w : L → A => ∏ j, W j (w j)
  have atom (y : Q) (s : Finset L) (hs : s ∈ S) : ∑ w, P w*I y s w ≤ b^k := by
    let g := fun j a => if j∈s → hit y j a then (1:ℝ) else 0
    have ident (w) : ∏ j, g j (w j) = I y s w := by simp [g,I,Fintype.prod_ite_zero]
    simp_rw [← ident]; dsimp only [P]; simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun j a => W j a*g j a)]
    calc
      _ ≤ ∏ j, if j∈s then b else 1 := by
        apply Finset.prod_le_prod
        · intro j _; apply Finset.sum_nonneg; intro a _; apply mul_nonneg (hw j a)
          unfold g; split <;> norm_num
        · intro j _; by_cases hj : j∈s
          · simpa [g,hj] using h y j
          · simp [g,hj,norm]
      _ = _ := by simp [(Finset.mem_powersetCard.mp hs).2]
  calc
    _ ≤ ∑ w, ∑ y, ∑ s ∈ S, P w*I y s w := by
      apply Finset.sum_le_sum; intro w _
      simp_rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (cover w) (Finset.prod_nonneg fun j _ => hw j _)
    _ = ∑ y, ∑ s ∈ S, ∑ w, P w*I y s w := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro y _; rw [Finset.sum_comm]
    _ ≤ ∑ _ : Q, ∑ _ ∈ S, b^k := Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun s hs => atom y s hs
    _ = _ := by simp [S,mul_assoc]
end
end NoisyOWMPC.AccessGap

namespace NoisyOWMPC.TypeSize
open Classical
noncomputable section
variable {I A : Type} [Fintype I] [Fintype A]

def count (x : I → A) (a : A) := Fintype.card {s // x s=a}

def Same (x : I → A) := {w : I → A // count w = count x}

private def restrictPerm {x w : I → A} (e : Equiv.Perm I) (he : ∀ s, w (e s)=x s) (a : A) :
    {s // x s=a} ≃ {s // w s=a} where
  toFun s := ⟨e s,(he s).trans s.2⟩
  invFun s := ⟨e.symm s,by simpa using (he (e.symm s)).symm.trans (by simpa using s.2)⟩
  left_inv s := Subtype.ext (e.symm_apply_apply _)
  right_inv s := Subtype.ext (e.apply_symm_apply _)

private theorem fiber_heq {x w v : I → A}
    (f : ∀ a, {s // x s=a} ≃ {s // w s=a}) (g : ∀ a, {s // x s=a} ≃ {s // v s=a})
    (h : w=v) (H : ∀ a s, (f a s : I) = (g a s : I)) : HEq f g := by
  subst v; apply heq_of_eq; funext a; ext s; exact H a s

private def decompose (x : I → A) : Equiv.Perm I ≃
    (Σ w : Same x, ∀ a, {s // x s=a} ≃ {s // w.1 s=a}) where
  toFun e :=
    let w := x ∘ e.symm
    let h : ∀ s, w (e s)=x s := by intro s; simp [w]
    ⟨⟨w,funext fun a => (Fintype.card_congr (restrictPerm e h a)).symm⟩,restrictPerm e h⟩
  invFun v := Equiv.ofFiberEquiv v.2
  left_inv e := by ext s; rfl
  right_inv := by
    rintro ⟨⟨w,hw⟩,f⟩
    let e := Equiv.ofFiberEquiv f
    have he : x ∘ e.symm = w := by
      funext s; have hh : w (e (e.symm s)) = x (e.symm s) := Equiv.ofFiberEquiv_map f _
      simpa using hh.symm
    apply Sigma.ext
    · exact Subtype.ext he
    · apply fiber_heq _ f he
      intro a s
      rcases s with ⟨s,hs⟩
      subst a
      rfl

instance (x : I → A) : Fintype (Same x) := inferInstanceAs (Fintype {w : I → A // count w = count x})

theorem type_card (x : I → A) :
    Fintype.card (Same x) * (∏ a, (count x a).factorial) = (Fintype.card I).factorial := by
  rw [← Fintype.card_perm, Fintype.card_congr (decompose x), Fintype.card_sigma]
  have h (w : Same x) : Fintype.card (∀ a, {s // x s=a} ≃ {s // w.1 s=a}) =
      ∏ a, (count x a).factorial := by
    rw [Fintype.card_pi]; apply Finset.prod_congr rfl; intro a _
    exact Fintype.card_equiv (Fintype.equivOfCardEq (congrFun w.2 a).symm)
  simp [h]
end
end NoisyOWMPC.TypeSize

namespace NoisyOWMPC.TypeSize
open Classical
noncomputable section

private theorem factorial_upper (n b : ℕ) (h : b ≤ n) :
    n.factorial ≤ b.factorial*n^(n-b) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [Nat.add_sub_cancel_left]
  clear h
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ,Nat.factorial_succ,pow_succ]
    calc
      _ ≤ (b+d+1)*(b.factorial*(b+d)^d) := Nat.mul_le_mul_left _ ih
      _ = b.factorial * ((b+d)^d * (b+d+1)) := by ring
      _ ≤ _ := by gcongr <;> omega

private theorem poisson_mode (n b : ℕ) : n^b*n.factorial ≤ n^n*b.factorial := by
  rcases le_total n b with h|h
  · have H := Nat.mul_le_mul_left (n^n) (Nat.factorial_mul_pow_sub_le_factorial h)
    convert H using 1
    conv_lhs => rw [← Nat.add_sub_of_le h]
    rw [Nat.pow_add]; ring
  · have H := Nat.mul_le_mul_left (n^b) (factorial_upper n b h)
    apply H.trans
    rw [← Nat.mul_assoc, Nat.mul_right_comm, ← Nat.pow_add, Nat.add_sub_of_le h]

variable {I A : Type} [Fintype I] [Fintype A]
def multiplicity (x w : I → A) : ℕ := Fintype.card (Same w) * ∏ a, (count x a)^(count w a)

theorem empirical_mode (x w : I → A) : multiplicity x w ≤ multiplicity x x := by
  let D := fun u : I → A => ∏ a, (count u a).factorial
  let V := fun u : I → A => ∏ a, (count x a)^(count u a)
  have pos (u) : 0 < D u := Finset.prod_pos fun a _ => Nat.factorial_pos _
  have H : V w * D x ≤ V x * D w := by
    dsimp only [V,D]; simp only [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod' fun a _ => poisson_mode _ _
  have hh := Nat.mul_le_mul_left (Fintype.card (Same x)*Fintype.card (Same w)) H
  change Fintype.card (Same w)*V w ≤ Fintype.card (Same x)*V x
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos (Fintype.card I))
  calc
    _ = (Fintype.card (Same x)*Fintype.card (Same w))*(V w*D x) := by rw [← type_card x]; dsimp [D]; ring
    _ ≤ _ := hh
    _ = _ := by rw [← type_card w]; dsimp [D]; ring

def empirical (x : I → A) (a : A) : ℝ := (count x a:ℝ)/Fintype.card I

theorem empirical_type_mass (x : I → A) :
    1 ≤ ((Fintype.card I+1 : ℝ)^Fintype.card A) *
      ∑ w : I → A, if count w = count x then ∏ i, empirical x (w i) else 0 := by
  let N := Fintype.card I
  let code := fun (w : I → A) (a : A) => (⟨count w a, Nat.lt_succ_of_le (Fintype.card_subtype_le _)⟩ : Fin (N+1))
  have eq (u v : I → A) : code u = code v ↔ count u = count v := by
    constructor
    · intro h; funext a; exact congrArg Fin.val (congrFun h a)
    · intro h; funext a; exact Fin.ext (congrFun h a)
  let P := fun w : I → A => ∏ i, empirical x (w i)
  have mass (v : I → A) : (∑ w : I → A, if count w=count v then P w else 0) =
      (multiplicity x v:ℝ)/(N:ℝ)^N := by
    have same (w : I → A) (h : count w=count v) : P w = (∏ a, ((count x a:ℝ)^(count v a)))/(N:ℝ)^N := by
      dsimp [P,empirical,N]; rw [Finset.prod_div_distrib,← Fintype.prod_fiberwise' w (fun a => (count x a:ℝ))]
      simp only [Finset.prod_const,Finset.card_univ]; change (∏ a, (count x a:ℝ)^count w a)/_ = _
      rw [h]
    rw [← Finset.sum_filter]; calc
      _ = ∑ _w ∈ Finset.univ.filter (fun w : I → A => count w=count v),
          (∏ a, ((count x a:ℝ)^(count v a)))/(N:ℝ)^N :=
        Finset.sum_congr rfl fun w hw => same w (Finset.mem_filter.mp hw).2
      _ = _ := by
        have hc : Fintype.card (Same v) = (Finset.univ.filter fun w : I → A => count w=count v).card := Fintype.card_subtype _
        simp [multiplicity,hc,nsmul_eq_mul,mul_div_assoc]
  have total : ∑ w, P w = 1 := by
    dsimp [P]; rw [← Fintype.prod_sum (fun (_ : I) a => empirical x a)]
    by_cases hN : N=0
    · simp [N] at hN; letI := Fintype.card_eq_zero_iff.mp hN; simp
    · have counts : ∑ a, count x a = N := by
        simpa [count,N] using Fintype.sum_fiberwise' x (fun _ => (1:ℕ))
      have ps : ∑ a, empirical x a=1 := by
        dsimp [empirical]; rw [← Finset.sum_div,← Nat.cast_sum,counts]; exact div_self (by exact_mod_cast hN)
      simp [ps]
  conv_lhs => rw [← total, ← Finset.sum_fiberwise Finset.univ code (fun w => P w)]
  calc
    _ ≤ ∑ _ : A → Fin (N+1), ∑ w, if count w=count x then P w else 0 := by
      apply Finset.sum_le_sum; intro u _
      by_cases h : ∃ v, code v=u
      · obtain ⟨v,rfl⟩ := h
        rw [Finset.sum_filter]; simp_rw [eq]; rw [mass,mass]
        gcongr; exact_mod_cast empirical_mode x v
      · have emp : (Finset.univ.filter fun w => code w=u)=∅ := by
          ext w; simp; exact fun he => h ⟨w,he⟩
        rw [emp,Finset.sum_empty,mass]; positivity
    _ = _ := by simp [N,nsmul_eq_mul,P]
end
end NoisyOWMPC.TypeSize

namespace NoisyOWMPC.AccessGap
open Classical
noncomputable section
variable {A Z : Type} [Fintype A] [Fintype Z] {t : ℕ}

private theorem typed_transitive (z : Fin t → Z) (x w : Fin t → A)
    (h : accWeight x z = accWeight w z) :
    ∃ e : Equiv.Perm (Fin t), PresSets z e ∧ permRow e x = w := by
  let f := fun s => (x s,z s)
  let g := fun s => (w s,z s)
  have H (u : A × Z) : Fintype.card {s // f s = u} = Fintype.card {s // g s = u} := by
    rcases u with ⟨a,c⟩
    simpa [Fintype.card_subtype,f,g,Prod.mk.injEq,accWeight] using
      congrArg Fin.val (congrFun (congrFun h a) c)
  let E := fun u => Fintype.equivOfCardEq (H u)
  let e := Equiv.ofFiberEquiv E
  have he (s) : g (e s) = f s := Equiv.ofFiberEquiv_map E s
  refine ⟨e,fun s => congrArg Prod.snd (he s),funext fun s => ?_⟩
  simpa [f,g,permRow] using (congrArg Prod.fst (he (e.symm s))).symm

private theorem weight_perm (z : Fin t → Z) (e : Equiv.Perm (Fin t)) (he : PresSets z e)
    (w : Fin t → A) : accWeight (permRow e w) z = accWeight w z := by
  funext a c; apply Fin.ext
  change (Finset.univ.filter fun s => permRow e w s=a ∧ z s=c).card = (Finset.univ.filter fun s => w s=a ∧ z s=c).card
  simp only [Finset.card_filter]; rw [← Equiv.sum_comp e]; simp [Function.comp_def,permRow,show ∀ s, z (e s) = z s from he]

def permMean (z : Fin t → Z) (x : Fin t → A) (F : (Fin t → A) → ℝ) :=
  ∑ e : Equiv.Perm (Fin t), presW z e * F (permRow e x)

private theorem normalize (z : Fin t → Z) : ∑ e : Equiv.Perm (Fin t), presW z e = 1 := by
  have h : (Finset.univ.filter (PresSets z)).Nonempty :=
    ⟨Equiv.refl _,Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩⟩
  simp [presW,← Finset.sum_filter,Finset.card_pos.mpr h |>.ne']

private theorem mean_perm (z : Fin t → Z) (x : Fin t → A) (F : (Fin t → A) → ℝ)
    (e : Equiv.Perm (Fin t)) (he : PresSets z e) : permMean z (permRow e x) F = permMean z x F := by
  let b : Equiv.Perm (Equiv.Perm (Fin t)) := Equiv.mulRight e
  have pres (p : Equiv.Perm (Fin t)) : PresSets z (p*e) ↔ PresSets z p := by
    constructor
    · intro h s
      simpa [Equiv.Perm.mul_apply] using (h (e.symm s)).trans (he (e.symm s)).symm
    · intro h s; exact (h (e s)).trans (he s)
  unfold permMean
  conv_rhs => rw [← Equiv.sum_comp b]
  apply Finset.sum_congr rfl; intro p _
  change _ = presW z (p*e) * _
  simp only [presW,pres]; rfl

/-- Exact unnormalized conditioning identity. For any product weights depending
only on the stratum and any statistic, conditioning on the observed joint
counts gives the same expectation as the mission's permutation sampler. -/
theorem perm_condition (z : Fin t → Z) (x : Fin t → A) (P : Z → A → ℝ) (F : (Fin t → A) → ℝ) :
    (∑ w : Fin t → A, if accWeight w z = accWeight x z then ∏ s, P (z s) (w s) else 0) *
      permMean z x F =
    ∑ w : Fin t → A, (if accWeight w z = accWeight x z then ∏ s, P (z s) (w s) else 0) * F w := by
  let mass := fun w : Fin t → A => if accWeight w z = accWeight x z then ∏ s, P (z s) (w s) else 0
  have inv (e : Equiv.Perm (Fin t)) (he : PresSets z e) (w) : mass (permRow e w) = mass w := by
    dsimp [mass]; rw [weight_perm z e he]; split_ifs <;> try rfl
    rw [← Equiv.prod_comp e]; simp [Function.comp_def,permRow,show ∀ s, z (e s) = z s from he]
  have H (w) : mass w * permMean z x F = mass w * permMean z w F := by
    by_cases h : accWeight w z = accWeight x z
    · obtain ⟨e,he,hw⟩ := typed_transitive z x w h.symm
      rw [← hw,mean_perm z x F e he]
    · simp [mass,h]
  have J (e : Equiv.Perm (Fin t)) (he : PresSets z e) :
      ∑ w, mass w * F (permRow e w) = ∑ w, mass w * F w := by
    let b : Equiv.Perm (Fin t → A) := e.arrowCongr (Equiv.refl _)
    conv_rhs => rw [← Equiv.sum_comp b]
    exact Finset.sum_congr rfl fun w _ => congrArg (· * F (permRow e w)) (inv e he w).symm
  change (∑ w, mass w)*_ = _
  rw [Finset.sum_mul]; simp_rw [H,permMean,Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ e : Equiv.Perm (Fin t), presW z e * ∑ w, mass w*F w := by
      apply Finset.sum_congr rfl; intro e _
      by_cases h : PresSets z e
      · rw [← J e h,Finset.mul_sum]; apply Finset.sum_congr rfl; intro w _; ring
      · simp [presW,h]
    _ = _ := by rw [← Finset.sum_mul,normalize,one_mul]
end
end NoisyOWMPC.AccessGap

namespace NoisyOWMPC.AccessGap
open Classical TypeSize
noncomputable section
variable {A Z : Type} [Fintype A] [Fintype Z] {t : ℕ}

abbrev Part (z : Fin t → Z) (c : Z) := {s // z s=c}

def localWord (z : Fin t → Z) (x : Fin t → A) (c : Z) (s : Part z c) := x s

def partLaw (z : Fin t → Z) (x : Fin t → A) (c : Z) := empirical (localWord z x c)

theorem local_count (z : Fin t → Z) (x : Fin t → A) (a : A) (c : Z) :
    count (localWord z x c) a = ((accWeight x z a c):ℕ) := by
  unfold count localWord Part
  rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun s => z s=c) (fun s => x s=a))]
  simp only [Fintype.card_subtype,accWeight]; simp [and_comm]

private def splitWord (z : Fin t → Z) : (Fin t → A) ≃ (∀ c, Part z c → A) where
  toFun w := localWord z w
  invFun v := fun s => v (z s) ⟨s,rfl⟩
  left_inv _ := rfl
  right_inv v := by funext c s; rcases s with ⟨s,rfl⟩; rfl

theorem stratified_mass (z : Fin t → Z) (x : Fin t → A) :
    1 ≤ ((t+1:ℝ)^(Fintype.card A*Fintype.card Z)) *
      ∑ w : Fin t → A, if accWeight w z=accWeight x z then ∏ s, partLaw z x (z s) (w s) else 0 := by
  let W := fun c (v : Part z c → A) => if count v = count (localWord z x c)
    then ∏ s, partLaw z x c (v s) else 0
  have ident (w : Fin t → A) : (∏ c, W c (localWord z w c)) =
      if accWeight w z=accWeight x z then ∏ s, partLaw z x (z s) (w s) else 0 := by
    have eq : (∀ c, count (localWord z w c) = count (localWord z x c)) ↔ accWeight w z=accWeight x z := by
      simp only [funext_iff,Fin.ext_iff,local_count]; exact forall_comm
    dsimp only [W]; simp only [Fintype.prod_ite_zero,eq]
    congr 1
    rw [← Fintype.prod_fiberwise z (fun s => partLaw z x (z s) (w s))]
    apply Finset.prod_congr rfl; intro c _
    apply Finset.prod_congr rfl; intro s _
    rw [s.2]; rfl
  have factor : (∑ w : Fin t → A, if accWeight w z=accWeight x z then ∏ s, partLaw z x (z s) (w s) else 0) =
      ∏ c, ∑ v, W c v := by
    simp_rw [← ident]
    rw [Fintype.prod_sum]
    exact Equiv.sum_comp (splitWord z) (fun v => ∏ c, W c (v c))
  have power : (t+1:ℝ)^(Fintype.card A*Fintype.card Z) = ∏ _ : Z, (t+1:ℝ)^Fintype.card A := by simp [pow_mul]
  rw [factor,power]
  rw [← Finset.prod_mul_distrib]
  apply Finset.one_le_prod; intro c _
  have low : 1 ≤ ((Fintype.card (Part z c)+1:ℝ)^Fintype.card A) * ∑ v, W c v := by
    dsimp only [W,partLaw]
    convert! empirical_type_mass (localWord z x c) using 2
    congr 1 <;> ext <;> simp
  apply low.trans
  have h : Fintype.card (Part z c) ≤ t := by simpa using Fintype.card_subtype_le (fun s => z s=c)
  change _ * (∑ v, W c v) ≤ _ * (∑ v, W c v)
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun v _ => by dsimp [W,partLaw,empirical]; split <;> positivity)
  gcongr

theorem perm_event_le (z : Fin t → Z) (x : Fin t → A) (bad : (Fin t → A) → Prop) :
    permMean z x (fun w => if bad w then 1 else 0) ≤
      (t+1:ℝ)^(Fintype.card A*Fintype.card Z) *
        ∑ w : Fin t → A, (∏ s, partLaw z x (z s) (w s))*(if bad w then 1 else 0) := by
  let F := fun w => if bad w then (1:ℝ) else 0
  have hf (w) : 0 ≤ F w := by unfold F; split <;> norm_num
  have nn : 0 ≤ permMean z x F := Finset.sum_nonneg fun e _ =>
    mul_nonneg (by unfold presW; split <;> positivity) (hf _)
  have h := mul_le_mul_of_nonneg_right (stratified_mass z x) nn
  rw [one_mul,mul_assoc,perm_condition] at h
  apply h.trans; apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum; intro w _
  apply mul_le_mul_of_nonneg_right _ (hf w)
  split <;> first | exact le_rfl | apply Finset.prod_nonneg; intro s _; unfold partLaw empirical; positivity
end
end NoisyOWMPC.AccessGap

namespace NoisyOWMPC.AccessGap
open Classical TypeSize Real
noncomputable section
variable {X Z B : Type} [Fintype X] [Fintype Z] [Fintype B] {t : ℕ}

private theorem law_sum (z : Fin t → Z) (x : Fin t → X) (s : Fin t) : ∑ a, partLaw z x (z s) a = 1 := by
  haveI : Nonempty (Part z (z s)) := ⟨⟨s,rfl⟩⟩
  unfold partLaw empirical; rw [← Finset.sum_div,← Nat.cast_sum]
  have H : ∑ a, count (localWord z x (z s)) a = Fintype.card (Part z (z s)) := by
    simpa [count] using Fintype.sum_fiberwise' (localWord z x (z s)) (fun _ => (1:ℕ))
  rw [H,div_self]; positivity

def centeredCell (z : Fin t → Z) (x : Fin t → X) (y : Fin t → B) (a : X) (b : B)
    (s : Fin t) (v : X) : ℝ :=
    (if y s=b ∧ v=a then 1 else 0) - (if y s=b then partLaw z x (z s) a else 0)

theorem single_cell_tail (z : Fin t → Z) (x : Fin t → X) (y : Fin t → B)
    (a : X) (b : B) (q d : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    (∑ w : Fin t → X, (∏ s, partLaw z x (z s) (w s)) *
       (if d ≤ |∑ s, centeredCell z x y a b s (w s)| then 1 else 0)) ≤
      2*exp (t*q^2-q*d) := by
  let W := fun s => partLaw z x (z s)
  have pos (s a) : 0 ≤ W s a := by dsimp [W,partLaw,empirical]; positivity
  have h (s) : W s a ≤ 1 := by rw [← law_sum z x s]; exact Finset.single_le_sum (fun v _ => pos s v) (Finset.mem_univ _)
  apply Concentration.absTail W _ pos (law_sum z x) _ _ q d hq hq'
  · intro s; by_cases hb : y s=b
    · simp [centeredCell,W,hb,mul_sub,mul_ite,Finset.sum_sub_distrib,← Finset.sum_mul,law_sum]
    · simp [centeredCell,hb]
  · intro s v; by_cases hb : y s=b <;> by_cases ha : v=a <;>
      simp [centeredCell,hb,ha] <;> try rw [abs_le] <;> constructor <;> linarith [h s,pos s a]

variable {k : ℕ} {Y : Fin k → Type} [∀ i, Fintype (Y i)] {i : Fin k}
theorem center_eq (z : Fin t → Z) (x : Fin t → X) (y : Fin t → Y i) (e0 : Y i → ℚ)
    (a : X) (b : Y i) :
    (∑ s, if y s=b then partLaw z x (z s) a else 0) =
      ∑ c, ((accWeight x z a c).val:ℝ) * (kzy e0 z y b c : ℝ) := by
  rw [← Finset.sum_fiberwise Finset.univ z (fun s => if y s=b then partLaw z x (z s) a else 0)]
  apply Finset.sum_congr rfl; intro c _
  let N := (Finset.univ.filter fun s => z s=c).card
  let n := (Finset.univ.filter fun s => z s=c ∧ y s=b).card
  have pc : partLaw z x c a = (accWeight x z a c).val / (N:ℝ) := by
    unfold partLaw empirical; rw [local_count]; simp [Part,Fintype.card_subtype,N]
  have left : (∑ s ∈ Finset.univ.filter (fun s => z s=c), if y s=b then partLaw z x (z s) a else 0) =
      (n:ℝ) * partLaw z x c a := by
    calc
      _ = ∑ s ∈ Finset.univ.filter (fun s => z s=c), if y s=b then partLaw z x c a else 0 :=
        Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).2]
      _ = _ := by simp [← Finset.sum_filter,Finset.filter_filter,n,nsmul_eq_mul]
  rw [left,pc]
  by_cases hn : 0 < N
  · have kr : kzy e0 z y b c = (n:ℚ)/(N:ℚ) := if_pos hn
    rw [kr]; push_cast; ring
  · have hn0 : N=0 := by omega
    have H : (accWeight x z a c).val ≤ N := by
      change (Finset.univ.filter fun s => x s=a ∧ z s=c).card ≤ (Finset.univ.filter fun s => z s=c).card
      apply Finset.card_le_card; intro s hs; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hs).2.2⟩
    have hz : (accWeight x z a c).val = 0 := by omega
    simp [hz]

theorem hit_tail {z : Fin t → Z} (x : Fin t → X) (y : Fin t → Y i) (e0 : Y i → ℚ)
    (τ : ℚ) (q d : ℝ) (ht : 0 < t) (hq : 0 ≤ q) (hq' : q ≤ 1) (hd : 0 < d)
    (slack : (Fintype.card X:ℝ)*Fintype.card (Y i)*d < 4*(τ:ℝ)*t) :
    permMean z x (fun w => if accHit τ e0 z (accWeight x z) w y then 1 else 0) ≤
      ((t+1:ℝ)^(Fintype.card X*Fintype.card Z)) *
        ((Fintype.card X:ℝ)*Fintype.card (Y i) * (2*exp (t*q^2-q*d))) := by
  apply (perm_event_le z x _).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let I := fun (w : Fin t → X) (v : X × Y i) =>
    if d ≤ |∑ s, centeredCell z x y v.1 v.2 s (w s)| then (1:ℝ) else 0
  have top (w : Fin t → X) (hit : accHit τ e0 z (accWeight x z) w y) : ∃ v, I w v=1 := by
    by_contra! none
    have h (a b) : |∑ s, centeredCell z x y a b s (w s)| ≤ d := by
      by_contra! hh; exact none (a,b) (if_pos hh.le)
    have hsum : (∑ a, ∑ b, |∑ s, centeredCell z x y a b s (w s)|) ≤
        (Fintype.card X:ℝ)*Fintype.card (Y i)*d := by
      calc
        _ ≤ ∑ _ : X, ∑ _ : Y i, d := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h a b
        _ = _ := by simp [mul_assoc]
    have D (a b) : ∑ s, centeredCell z x y a b s (w s) =
        (((Finset.univ.filter fun s => w s=a ∧ y s=b).card:ℝ)/t -
           ∑ c, ((accWeight x z a c).val:ℝ)/t * (kzy e0 z y b c:ℝ))*t := by
      unfold centeredCell
      rw [Finset.sum_sub_distrib,center_eq z x y e0,sub_mul,div_mul_cancel₀ _ (by exact_mod_cast ht.ne'),Finset.sum_mul]
      congr 1
      · rw [Finset.card_filter]; push_cast; simp only [and_comm]
      · apply Finset.sum_congr rfl; intro c _; field_simp
    unfold accHit at hit
    have hr := (Rat.cast_le (K := ℝ)).mpr hit
    push_cast at hr
    simp only [D, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) t), ← Finset.sum_mul] at hsum
    nlinarith [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) t)]
  calc
    _ ≤ ∑ w, ∑ v, (∏ s, partLaw z x (z s) (w s))*I w v := by
      apply Finset.sum_le_sum; intro w _; rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun s _ => by unfold partLaw empirical; positivity)
      have nn (v) : 0 ≤ I w v := by unfold I; split <;> norm_num
      split_ifs with h
      · obtain ⟨v,hv⟩ := top w h; rw [← hv]; exact Finset.single_le_sum (fun u _ => nn u) (Finset.mem_univ _)
      · exact Finset.sum_nonneg fun v _ => nn v
    _ = ∑ v, ∑ w, (∏ s, partLaw z x (z s) (w s))*I w v := Finset.sum_comm
    _ ≤ ∑ _ : X × Y i, 2*exp (t*q^2-q*d) := Finset.sum_le_sum fun v _ => single_cell_tail z x y v.1 v.2 q d hq hq'
    _ = _ := by simp
end
end NoisyOWMPC.AccessGap

namespace NoisyOWMPC.AccessGap
open Classical Real Filter
open scoped Topology
noncomputable section

variable {X Z : Type} [Fintype X] [Fintype Z] {k : ℕ} {Y : Fin k → Type}
    [∀ i, Fintype (Y i)] {i : Fin k}

/-- The probability that some query's raw label list overflows in one row,
conditional on arbitrary fixed base input and other-output words. -/
def overflowMass {t : ℕ} (h : ℕ) (z : Fin t → Z) (x : Fin t → X) (τ : ℚ) (e0 : Y i → ℚ) : ℝ :=
  ∑ perms : Fin h → Equiv.Perm (Fin t), (∏ j, presW z (perms j)) *
    (if ∃ y : Fin t → Y i, t < (Finset.univ.filter fun j =>
      accHit τ e0 z (accWeight x z) (permRow (perms j) x) y).card then 1 else 0)

theorem overflow_finite {t : ℕ} (ht : 0 < t) (h : ℕ) (z : Fin t → Z) (x : Fin t → X)
    (τ : ℚ) (e0 : Y i → ℚ) (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1)
    (hs : q*((Fintype.card X:ℝ)*Fintype.card (Y i)) < 2*(τ:ℝ)) :
    overflowMass h z x τ e0 ≤ (Fintype.card (Y i):ℝ)^t * (h.choose (t+1):ℝ) *
      (((t+1:ℝ)^(Fintype.card X*Fintype.card Z)) *
        ((Fintype.card X:ℝ)*Fintype.card (Y i) * (2*exp (-(q^2)*t))))^(t+1) := by
  let hit := fun (y : Fin t → Y i) (_ : Fin h) (p : Equiv.Perm (Fin t)) =>
    accHit τ e0 z (accWeight x z) (permRow p x) y
  have H (y : Fin t → Y i) := hit_tail (z:=z) x y e0 τ q (2*q*t) ht hq.le hq' (by positivity)
    (by nlinarith [mul_pos (sub_pos.mpr hs) (show (0:ℝ)<t by exact_mod_cast ht)])
  have E : (t:ℝ)*q^2-q*(2*q*t) = -(q^2)*t := by ring
  simp only [E] at H
  have norm : ∑ p : Equiv.Perm (Fin t), presW z p = 1 := by
    have non : (Finset.univ.filter (PresSets z)).Nonempty :=
      ⟨Equiv.refl _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ => rfl⟩⟩
    simp [presW,← Finset.sum_filter,(Finset.card_pos.mpr non).ne']
  have Hbound := independent_overflow (fun (_ : Fin h) p => presW z p)
      (fun _ p => by unfold presW; split <;> positivity) (fun _ => norm) hit _
      (by positivity) (fun y _ => H y) (t+1)
  simp only [hit,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at Hbound
  apply le_trans _ Hbound
  apply le_of_eq; unfold overflowMass; congr 1 <;> ext <;> simp

private theorem prefactor_eventual (A : ℝ) (a e : ℕ) (b : ℝ) (hb : 0 < b) :
    ∀ᶠ t : ℕ in atTop, A*(t+1:ℝ)^a*(t:ℝ)^e ≤ exp (b*t) := by
  have lim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a+e:ℕ) b hb).comp tendsto_natCast_atTop_atTop
  have scaled := (tendsto_const_nhds (x:=|A| * 2^a)).mul lim
  have H := scaled.eventually_lt_const (show |A| * (2:ℝ)^a*0 < 1 by simp)
  filter_upwards [H,eventually_ge_atTop 1] with t ht ht1
  have hr : (1:ℝ) ≤ t := by exact_mod_cast ht1
  change |A| * 2^a*((t:ℝ)^((a+e:ℕ):ℝ)*exp (-b*t)) < 1 at ht
  rw [Real.rpow_natCast,pow_add,neg_mul,Real.exp_neg] at ht
  have main : |A| * (2*(t:ℝ))^a*(t:ℝ)^e ≤ exp (b*t) := by
    have Ht : |A| * (2*(t:ℝ))^a * (t:ℝ)^e / exp (b*t) < 1 := by
      simpa [mul_pow,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using ht
    simpa using ((div_lt_iff₀ (exp_pos _)).mp Ht).le
  apply le_trans _ main
  gcongr
  · exact le_abs_self _
  · linarith

theorem overflow_exponential (τ : ℚ) (hτ : 0 < τ) (e0 : Y i → ℚ) (e : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ h ≤ t^e,
      ∀ (z : Fin t → Z) (x : Fin t → X), overflowMass h z x τ e0 ≤ exp (-c*(t:ℝ)^2) := by
  let D : ℝ := (Fintype.card X:ℝ)*Fintype.card (Y i)
  let q : ℝ := min 1 ((τ:ℝ)/(D+1))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have htau : (0:ℝ)<τ := by exact_mod_cast hτ
  have hq : 0 < q := lt_min (by norm_num) (div_pos htau (by linarith))
  have q1 : q ≤ 1 := min_le_left .. 
  have slack : q*D < 2*(τ:ℝ) := by
    have H := (le_div_iff₀ (show 0 < D+1 by linarith)).mp (min_le_right 1 ((τ:ℝ)/(D+1)))
    dsimp [q]; nlinarith
  let a := Fintype.card X*Fintype.card Z
  let c := q^2/4
  have hc : 0 < c := by dsimp [c]; positivity
  have Q := prefactor_eventual (Fintype.card (Y i)) 0 0 c hc
  have H := prefactor_eventual (2*D) a e c hc
  obtain ⟨t₀,hn⟩ := eventually_atTop.mp (Q.and H)
  refine ⟨c,hc,t₀+1,fun t ht h hh z x => ?_⟩
  have ht' : 0 < t := by omega
  have Q' := (hn t (by omega)).1
  simp only [pow_zero,mul_one] at Q'
  have H' := (hn t (by omega)).2
  have fin := overflow_finite ht' h z x τ e0 q hq q1 slack
  let B := ((t+1:ℝ)^a)*(D*(2*exp (-(q^2)*t)))
  have nb : 0 ≤ B := by dsimp [B]; positivity
  have hprod : (h:ℝ)*B ≤ exp (-(3*c)*t) := by
    calc
      _ ≤ (2*D*(t+1:ℝ)^a*(t:ℝ)^e)*exp (-(q^2)*t) := by
        have hh' : (h:ℝ) ≤ (t:ℝ)^e := by exact_mod_cast hh
        dsimp [B]; nlinarith [mul_nonneg (sub_nonneg.mpr hh') nb]
      _ ≤ exp (c*t)*exp (-(q^2)*t) := mul_le_mul_of_nonneg_right H' (exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [c]; ring
  apply fin.trans
  change _ * _ * B^(t+1) ≤ _
  have cc : (h.choose (t+1):ℝ) ≤ (h:ℝ)^(t+1) := by exact_mod_cast Nat.choose_le_pow h (t+1)
  calc
    _ ≤ (exp (c*t))^t * ((h:ℝ)*B)^(t+1) := by rw [mul_pow (h:ℝ) B, ← mul_assoc]; gcongr
    _ ≤ (exp (c*t))^t * (exp (-(3*c)*t))^(t+1) := by gcongr
    _ = exp ((t:ℝ)*(c*t) + ((t:ℝ)+1)*(-(3*c)*t)) := by rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]; push_cast; rfl
    _ ≤ _ := by apply Real.exp_le_exp.mpr; nlinarith [mul_nonneg hc.le (sq_nonneg (t:ℝ)), mul_nonneg hc.le (Nat.cast_nonneg (α:=ℝ) t)]
end
end NoisyOWMPC.AccessGap

namespace NoisyOWMPC.AccessGap
open Classical Real
noncomputable section

private theorem product_union {J A : Type} [Fintype J] [Fintype A] (W : J → A → ℝ)
    (hw : ∀ j a, 0 ≤ W j a) (hn : ∀ j, ∑ a, W j a=1)
    (E : J → A → Prop) (b : ℝ) (h : ∀ j, ∑ a, W j a*(if E j a then 1 else 0) ≤ b) :
    (∑ v : J → A, (∏ j, W j (v j))*(if ∃ j, E j (v j) then 1 else 0)) ≤ Fintype.card J*b := by
  let I := fun j a => if E j a then (1:ℝ) else 0
  have pos (j a) : 0 ≤ I j a := by unfold I; split <;> norm_num
  have bound (v : J → A) : (if ∃ j, E j (v j) then (1:ℝ) else 0) ≤ ∑ j, I j (v j) := by
    split_ifs with yes
    · obtain ⟨j,hj⟩ := yes
      have eq : I j (v j)=1 := if_pos hj
      rw [←eq]; exact Finset.single_le_sum (fun u _ => pos u _) (Finset.mem_univ j)
    · exact Finset.sum_nonneg fun j _ => pos j _
  have marg (j : J) : ∑ v : J → A, (∏ u, W u (v u))*I j (v j) = ∑ a, W j a*I j a := by
    let g := fun u a => if u=j then I j a else 1
    have ev (v : J → A) : ∏ u, g u (v u)= I j (v j) := by simp [g]
    have each (u) : ∑ a, W u a*g u a = if u=j then ∑ a, W j a*I j a else 1 := by
      by_cases e : u=j <;> simp [g,e,hn]
    simp_rw [← ev,← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun u a => W u a*g u a)]; simp [each]
  calc
    _ ≤ ∑ v : J → A, ∑ j, (∏ u, W u (v u))*I j (v j) := by
      apply Finset.sum_le_sum; intro v _; rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (bound v) (Finset.prod_nonneg fun j _ => hw j _)
    _ = ∑ j, ∑ a, W j a * I j a := by rw [Finset.sum_comm]; simp_rw [marg]
    _ ≤ ∑ _ : J, b := Finset.sum_le_sum fun j _ => h j
    _ = _ := by simp

variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i, Fintype (Y i)] {i : Fin k}

def overflows {m h : ℕ} (τ : ℚ) (e0 : Y i → ℚ) (st : AccSt X Y i m h) : Prop :=
  ∃ j, ∃ y : Fin (m^2) → Y i, m^2 < (Finset.univ.filter fun l =>
    accHit τ e0 (rowOf (asRows st.1) j) (st.2.1 j) (st.2.2 j l) y).card

set_option maxHeartbeats 1200000 in
theorem sampler_overflow (C : ∀ j, DMC X (Y j)) (τ : ℚ) (hτ : 0 < τ) (e0 : Y i → ℚ)
    (e : ℕ) : ∃ c : ℝ, 0 < c ∧ ∃ n : ℕ, ∀ m ≥ n, ∀ h ≤ m^e,
      wprob (accBaseW C i m h) (fun b => overflows τ e0 (accStOf b)) ≤
        m*exp (-c*(m:ℝ)^4) := by
  obtain ⟨c,hc,n,H⟩ := overflow_exponential (X:=X) (Z:=ZOut Y i) τ hτ e0 e
  refine ⟨c,hc,n,fun m hm h hh => ?_⟩
  let V := Fin h → Equiv.Perm (Fin (m^2))
  let L := (m:ℝ)*exp (-c*(m:ℝ)^4)
  have cond (x : Fin (m^3) → X) (z : Fin (m^3) → ZOut Y i) :
      (∑ v : Fin m → V, (∏ j, ∏ l, presW (rowOf (asRows z) j) (v j l))*
      (if overflows τ e0 (accStOf (x,z,v)) then 1 else 0)) ≤ L := by
    let W := fun (j : Fin m) (v : V) => ∏ l, presW (rowOf (asRows z) j) (v l)
    have norm (j) : ∑ v, W j v=1 := by
      dsimp [W,V]; rw [← Fintype.prod_sum (fun (_ : Fin h) p => presW (rowOf (asRows z) j) p)]
      have non : (Finset.univ.filter (PresSets (rowOf (asRows z) j))).Nonempty :=
        ⟨Equiv.refl _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ => rfl⟩⟩
      simp [presW,← Finset.sum_filter,(Finset.card_pos.mpr non).ne']
    let E := fun j (p : V) => ∃ y : Fin (m^2) → Y i, m^2 < (Finset.univ.filter fun l =>
      accHit τ e0 (rowOf (asRows z) j) (accWeight (rowOf (asRows x) j) (rowOf (asRows z) j))
        (permRow (p l) (rowOf (asRows x) j)) y).card
    have hM : m ≤ m^2 := Nat.le_self_pow (by decide) _
    have row (j : Fin m) : (∑ v : V, W j v*(if E j v then 1 else 0)) ≤ exp (-c*(m:ℝ)^4) := by
      have hj := H _ (hm.trans hM) h (hh.trans (Nat.pow_le_pow_left hM _))
        (rowOf (asRows z) j) (rowOf (asRows x) j)
      simpa only [overflowMass,Nat.cast_pow,←pow_mul] using hj
    have claim := product_union W (fun j v => Finset.prod_nonneg fun l _ => by unfold presW; split <;> positivity)
      norm E (exp (-c*(m:ℝ)^4)) (fun j => by
        apply le_trans _ (row j); apply le_of_eq; apply Finset.sum_congr rfl
        intro v _; by_cases he : E j v <;> simp [he])
    simp only [Fintype.card_fin] at claim
    apply le_trans _ claim
    apply le_of_eq; apply Finset.sum_congr
    · ext; simp
    · intro v _
      have he : overflows τ e0 (accStOf (x,z,v)) ↔ ∃ j, E j (v j) := Iff.rfl
      by_cases yes : ∃ j, E j (v j)
      · rw [if_pos (he.mpr yes),if_pos yes]
      · rw [if_neg (fun hh => yes (he.mp hh)),if_neg yes]
  let U := unifW (Fin (m^3) → X)
  let ZP := fun (x : Fin (m^3) → X) (z : Fin (m^3) → ZOut Y i) => ∏ s, otherP C i (x s) (z s)
  have pos (x z) : 0 ≤ U x * ZP x z := by
    apply mul_nonneg (by dsimp [U,unifW]; positivity)
    exact Finset.prod_nonneg fun s _ => Finset.prod_nonneg fun j _ => (C j).nonneg _ _
  have zn (x) : ∑ z, ZP x z=1 := by
    dsimp [ZP]; rw [← Fintype.prod_sum (fun s a => otherP C i (x s) a)]
    have one (a : X) : ∑ z, otherP C i a z=1 := by unfold otherP; rw [← Fintype.prod_sum]; simp [DMC.sum_one]
    simp [one]
  have un : ∑ x, U x ≤ 1 := by
    dsimp [U,unifW]; simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,one_div]
    exact mul_inv_le_one
  unfold wprob
  rw [Fintype.sum_prod_type]
  apply le_trans _ (show (∑ x, U x)*L ≤ L from by simpa only [one_mul] using mul_le_mul_of_nonneg_right un (show 0 ≤ L by dsimp [L]; positivity))
  rw [Finset.sum_mul]; apply Finset.sum_le_sum; intro x _
  rw [Fintype.sum_prod_type, ← mul_one (U x),← zn x,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum; intro z _
  apply le_trans _ (mul_le_mul_of_nonneg_left (cond x z) (pos x z))
  rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro v _
  split_ifs <;> simp [accBaseW,U,ZP,mul_assoc]
end
end NoisyOWMPC.AccessGap


namespace NoisyOWMPC.AccessGap
open Classical
noncomputable section
private theorem pair_mass {A B : Type} [Fintype A] [Fintype B] {t : ℕ}
    (x : Fin t → A) (y : Fin t → B) (ht : 0 < t) :
    ∑ a, ∑ b, rowPair x y a b = 1 := by
  unfold rowPair
  simp_rw [← Finset.sum_div]
  apply (div_eq_one_iff_eq (by exact_mod_cast ht.ne')).mpr
  norm_cast
  simp only [Finset.card_filter]
  conv_lhs => enter [2,a]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp [ite_and]

private theorem discrepancy_cap {A B Z : Type} [Fintype A] [Fintype B] [Fintype Z]
    (P : A → B → ℝ) (J : A → Z → ℝ) (K : Z → B → ℝ) (hk : IsStoch K)
    (hp : ∀ a b, 0 ≤ P a b) (hj : ∀ a c, 0 ≤ J a c)
    (hP : ∑ a, ∑ b, P a b=1) (hJ : ∑ a, ∑ c, J a c=1) :
    ∑ a, ∑ b, |P a b - simulate J K a b| ≤ 2 := by
  have mass (a) : ∑ b, simulate J K a b = ∑ c, J a c := by
    unfold simulate; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum,hk.2,mul_one]
  calc
    _ ≤ ∑ a, ∑ b, (P a b + simulate J K a b) := by
      apply Finset.sum_le_sum; intro a _
      apply Finset.sum_le_sum; intro b _
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hp _ _),abs_of_nonneg
        (show 0 ≤ simulate J K a b from Finset.sum_nonneg fun c _ => mul_nonneg (hj _ _) (hk.1 _ _))])
    _ = 2 := by simp_rw [Finset.sum_add_distrib,mass,hJ,hP]; norm_num

variable {k m : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i,Fintype (Y i)] {i : Fin k}

set_option maxHeartbeats 1200000 in
theorem typical_recovery (C : ∀ j, DMC X (Y j)) (apx : ℕ → ∀ j, X → Y j → ℚ)
    (ha : IsApx C apx) (G : LayeredGraph m) (coins : AccBase X Y i m G.h)
    (σ : Fin G.κ → Bool) (y : Fin (m^3) → Y i) (lam : ℕ) (η δ : ℝ) (hm : 0 < m)
    (gap : ∀ K : ZOut Y i → Y i → ℝ, IsStoch K →
      ∃ a b, (C i).P a b + δ ≤ simulate (otherP C i) K a b)
    (τ : ℚ) (hτ : 0 ≤ τ) (e0 : Y i → ℚ) (he : ∀ b, 0 ≤ e0 b) (hs : ∑ b, e0 b=1)
    {T L : ℕ} (hG : G.IsListRec (m*m^2) T L)
    (room : (m:ℝ)*(4*(τ:ℝ))+2*T < m*((Fintype.card X:ℝ)⁻¹*δ-3*η))
    (slack : (2:ℝ)^(-(lam:ℤ)) + 1/(m:ℝ) ≤ η)
    (typ : tableError C i (accStOf coins) ≤ η*(m:ℝ)^3)
    (safe : ¬overflows τ e0 (accStOf coins))
    (accepted : accPred apx i m lam (accRecons G (accStOf coins) σ) y = true) :
    σ ∈ accRec G τ e0 (accStOf coins) y := by
  let st := accStOf coins
  let J := fun (j : Fin m) a c => ((st.2.1 j a c).val:ℝ)/(m:ℝ)^2
  let P := fun (j : Fin m) => rowPair (st.2.2 j (G.γ j σ)) (rowOf (asRows y) j)
  let K := fun (j : Fin m) c b => (kzy e0 (rowOf (asRows st.1) j) (rowOf (asRows y) j) b c:ℝ)
  let d := fun j => ∑ a, ∑ b, |P j a b-simulate (J j) (K j) a b|
  have hk (j) : IsStoch (K j) := empirical_stoch e0 he hs _ _
  have big := row_discrepancy (C i) (otherP C i) δ gap hm _ (2*η) (by positivity) K hk J P
    (accepted_row_bound C apx ha G coins σ y lam η hm slack typ accepted)
  rw [Finset.sum_add_distrib] at big
  have cost : (∑ j, ∑ a, ∑ c, |J j a c - (Fintype.card X:ℝ)⁻¹*otherP C i a c|) ≤ η*m := by
    have pos : 0 < (m:ℝ)^2 := by positivity
    apply (mul_le_mul_iff_right₀ pos).mp
    simp_rw [Finset.mul_sum] 
    have scale (v w : ℝ) : (m:ℝ)^2*|v/(m:ℝ)^2-w| = |v-(m:ℝ)^2*w| := by
      have H : (m:ℝ)^2*(v/(m:ℝ)^2-w) = v-(m:ℝ)^2*w := by field_simp <;> ring
      rw [← H,abs_mul,abs_of_pos pos]
    simp only [J,scale]
    have times : (m:ℝ)^2*(η*m) = η*(m:ℝ)^3 := by ring
    rw [times]
    unfold tableError at typ
    simp only [Fintype.sum_prod_type,jointLaw] at typ
    exact typ
  by_contra miss
  have cap (j) : d j ≤ 2 := by
    apply discrepancy_cap _ _ _ (hk j) (fun _ _ => by dsimp [P,rowPair]; positivity)
      (fun _ _ => by dsimp [J]; positivity) (pair_mass _ _ (by positivity))
    simpa [J,st,accStOf,accWeight,rowPair] using
      pair_mass (rowOf (asRows coins.1) j) (rowOf (asRows coins.2.1) j) (by positivity)
  have hit (j) (h : 4*(τ:ℝ) ≤ d j) : G.γ j σ ∈ candidates G τ e0 st y j := by
    apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
    unfold accHit
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    simpa only [d,P,J,K,simulate,rowPair,Nat.cast_pow] using h
  have small := failure_budget G τ e0 st y σ hG miss d hτ cap hit
  have empty : (Finset.univ.filter fun j => m^2 < (candidates G τ e0 st y j).card) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro j _ h; exact safe ⟨j,rowOf (asRows y) j,h⟩
  rw [empty] at small; simp only [Finset.card_empty,Nat.cast_zero,add_zero] at small
  change _ ≤ (∑ j, d j) + _ at big
  linarith
end
end NoisyOWMPC.AccessGap

namespace NoisyOWMPC.AccessGap
open Classical
noncomputable section
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i,Fintype (Y i)]

/-- A cover proved on states produced by actual coins suffices, even when
the state type contains tables that could never have been sampled. -/
theorem seed_cover (C : ∀ j, DMC X (Y j)) (apx : ℕ → ∀ j, X → Y j → ℚ)
    (M : ℕ → ℕ) (i : Fin k) (Gr : (M ℓ G : ℕ) → LayeredGraph M)
    (τ : ℚ) (e0 : Y i → ℚ) (lam : ℕ)
    (F : AccSt X Y i (M lam) (gAcc Gr M lam).h × (Fin (gAcc Gr M lam).κ → Bool) → Prop)
    (A B : AccSt X Y i (M lam) (gAcc Gr M lam).h → Prop)
    (cover : ∀ b σ, F (accStOf b,σ) → A (accStOf b) ∨ B (accStOf b)) :
    let w := (accessTest C apx M i Gr τ e0).seedW lam
    wprob w F ≤ wprob w (fun z => A z.1) + wprob w (fun z => B z.1) := by
  dsimp only
  let G := gAcc Gr M lam
  let W := accBaseW C i (M lam) G.h
  unfold wprob; rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; rintro ⟨st,σ⟩ _
  let p := wprob W (fun b => accStOf b=st) * (1/2:ℝ)^G.κ
  have non (b) : 0 ≤ W b := by
    unfold W accBaseW
    apply mul_nonneg
    · apply mul_nonneg (by unfold unifW; positivity)
      exact Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (C _).nonneg _ _
    · apply Finset.prod_nonneg; intro j _; apply Finset.prod_nonneg; intro l _
      unfold presW; split <;> positivity
  have hp : 0 ≤ p := by
    apply mul_nonneg _ (by positivity); unfold wprob
    apply Finset.sum_nonneg; intro b _; split <;> first | apply non | exact le_rfl
  change (if F (st,σ) then p else 0) ≤ (if A st then p else 0)+(if B st then p else 0)
  by_cases h : ∃ b, accStOf b=st
  · obtain ⟨b,rfl⟩ := h
    specialize cover b σ
    split_ifs <;> grind
  · have zero : p=0 := by simp [p,wprob,show ∀ b, accStOf b ≠ st from not_exists.mp h]
    simp [zero]

theorem empty_seed_event [IsEmpty X] (C : ∀ j, DMC X (Y j)) (apx : ℕ → ∀ j, X → Y j → ℚ)
    (M : ℕ → ℕ) (i : Fin k) (Gr : (M ℓ G : ℕ) → LayeredGraph M)
    (τ : ℚ) (e0 : Y i → ℚ) (lam : ℕ) (hm : 0 < M lam)
    (F : AccSt X Y i (M lam) (gAcc Gr M lam).h × (Fin (gAcc Gr M lam).κ → Bool) → Prop) :
    wprob ((accessTest C apx M i Gr τ e0).seedW lam) F = 0 := by
  haveI : IsEmpty (AccBase X Y i (M lam) (gAcc Gr M lam).h) :=
    ⟨fun b => isEmptyElim (b.1 ⟨0,by positivity⟩)⟩
  unfold wprob; apply Finset.sum_eq_zero; rintro ⟨st,σ⟩ _
  split
  · change wprob _ (fun b => accStOf b=st) * _ = 0
    simp [wprob]
  · rfl
end
end NoisyOWMPC.AccessGap

namespace NoisyOWMPC.AccessGap
open Classical
noncomputable section
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i,Fintype (Y i)]

theorem failure_cover (C : ∀ j, DMC X (Y j)) (apx : ℕ → ∀ j, X → Y j → ℚ)
    (ha : IsApx C apx) (M : ℕ → ℕ) (i : Fin k) (hk : 1 < k)
    (Gr : (M ℓ G : ℕ) → LayeredGraph M) (lam : ℕ) (η δ : ℝ) (hm : 0 < M lam)
    (gap : ∀ K : ZOut Y i → Y i → ℝ, IsStoch K →
      ∃ a b, (C i).P a b + δ ≤ simulate (otherP C i) K a b)
    (τ : ℚ) (hτ : 0 ≤ τ) (e0 : Y i → ℚ) (he : ∀ b, 0 ≤ e0 b) (hs : ∑ b, e0 b=1)
    {T L : ℕ} (hG : (gAcc Gr M lam).IsListRec (M lam*(M lam)^2) T L)
    (room : (M lam:ℝ)*(4*(τ:ℝ))+2*T < (M lam:ℝ)*((Fintype.card X:ℝ)⁻¹*δ-3*η))
    (slack : (2:ℝ)^(-(lam:ℤ)) + 1/(M lam:ℝ) ≤ η) :
    let D := accessTest C apx M i Gr τ e0
    wprob (D.seedW lam) (fun z => ∃ y, D.test lam (D.recons lam z.1 z.2) y = true ∧
      z.2 ∉ D.recov lam z.1 y) ≤
      wprob (D.seedW lam) (fun z => η*(M lam:ℝ)^3 ≤ tableError C i z.1) +
      wprob (D.seedW lam) (fun z => overflows τ e0 z.1) := by
  dsimp only
  refine seed_cover C apx M i Gr τ e0 lam _ (fun st => η*(M lam:ℝ)^3 ≤ tableError C i st) (overflows τ e0) ?_
  intro b σ h
  obtain ⟨y,acc,miss⟩ := h
  by_contra! bad
  apply miss
  apply typical_recovery C apx ha _ b σ y lam η δ hm gap τ hτ e0 he hs hG room slack bad.1.le bad.2
  change (if 1 < k then accPred apx i (M lam) lam (accRecons (gAcc Gr M lam) (accStOf b) σ) y else true) = true at acc
  simpa only [if_pos hk] using acc
end
end NoisyOWMPC.AccessGap

namespace NoisyOWMPC.AccessGap
open Classical Real
noncomputable section

/-- For a fixed alphabet, the sign-counting cost is eventually absorbed by
the cubic sample size. The exponent is uniform over admissible growth laws. -/
theorem histogram_rate (A : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ q c : ℝ, 0 < q ∧ q ≤ 1 ∧ 0 < c ∧ ∃ n : ℕ, ∀ m ≥ n,
    (2:ℝ)^(m*A) * (2*exp ((m:ℝ)^3*q^2-q*(η*(m:ℝ)^3/2))) ≤ exp (-c*(m:ℝ)^3) := by
  let q := min 1 (η/4)
  have hq : 0 < q := lt_min (by norm_num) (by positivity)
  have qle : q ≤ 1 := min_le_left _ _
  have qη : 4*q ≤ η := by linarith [min_le_right (1:ℝ) (η/4)]
  obtain ⟨n,hn⟩ := exists_nat_ge (((A:ℝ)+1)*log 2 / (q^2/2))
  refine ⟨q,q^2/2,hq,qle,by positivity,n+1,fun m hm => ?_⟩
  have hm1 : 1 ≤ m := by omega
  have hr : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have hnm : (n:ℝ) ≤ m := by exact_mod_cast (show n ≤ m by omega)
  have hconst := (div_le_iff₀ (show 0 < q^2/2 by positivity)).mp (hn.trans hnm)
  have hlin := mul_le_mul_of_nonneg_right hconst (show 0 ≤ (m:ℝ) by positivity)
  have hcube : (m:ℝ)^2 ≤ (m:ℝ)^3 := by nlinarith [mul_nonneg (sq_nonneg (m:ℝ)) (sub_nonneg.mpr hr)]
  have hlog : 0 ≤ log 2 := log_nonneg (by norm_num)
  have cost : ((m:ℝ)*A+1)*log 2 ≤ q^2/2*(m:ℝ)^3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) hlog,
      mul_le_mul_of_nonneg_left hcube (show 0 ≤ q^2/2 by positivity)]
  have exponent : (m:ℝ)^3*q^2-q*(η*(m:ℝ)^3/2) ≤ -q^2*(m:ℝ)^3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr qη) (show 0 ≤ q*(m:ℝ)^3 by positivity)]
  have hp : (2:ℝ)^(m*A)=exp (((m*A:ℕ):ℝ)*log 2) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  rw [hp,← mul_assoc,show (2:ℝ)=exp (log 2) from (exp_log (by norm_num)).symm,
    ← exp_add,← exp_add,Real.exp_le_exp]
  simp only [Real.exp_log (by norm_num : (0:ℝ)<2)]
  push_cast
  nlinarith

/-- Exponentially small probability for atypical row joint counts in the
exact seeded access test, summed in ℓ₁ over all rows and symbols. -/
theorem seed_types {k : ℕ} {X : Type} [Fintype X] [Nonempty X]
    {Y : Fin k → Type} [∀ j, Fintype (Y j)] (C : ∀ j, DMC X (Y j))
    (apx : ℕ → ∀ i, X → Y i → ℚ) (i : Fin k)
    (Gr : (M ℓ G : ℕ) → LayeredGraph M) (τ : ℚ) (e0 : Y i → ℚ) (η : ℝ) (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ M, AdmissibleM M → ∃ n : ℕ, ∀ lam ≥ n,
      wprob ((accessTest C apx M i Gr τ e0).seedW lam)
        (fun z => η*(M lam:ℝ)^3 ≤ tableError C i z.1) ≤ exp (-c*(M lam:ℝ)^3) := by
  obtain ⟨q,c,hq,hq',hc,n,H⟩ := histogram_rate (Fintype.card (X × ZOut Y i)) η hη
  refine ⟨c,hc,fun M hm => ⟨n,fun lam hl => ?_⟩⟩
  have grow := (hm.2 lam).2.2
  have hpow : lam ≤ lam^5 := Nat.le_self_pow (by decide) _
  have hn : n ≤ M lam := by omega
  rw [seed_event C apx M i Gr τ e0 lam (fun st => η*(M lam:ℝ)^3 ≤ tableError C i st)]
  exact (sampler_histogram C (M lam) _ η q hq.le hq').trans (H _ hn)
end
end NoisyOWMPC.AccessGap

namespace NoisyOWMPC.AccessGap
open Classical Real
noncomputable section
/-- Probability that any row ever truncates its list, quantified over every
row query, under the exact seeded experiment of Lemma 5.9. -/
theorem seed_overflow {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i, Fintype (Y i)]
    (C : ∀ j, DMC X (Y j)) (apx : ℕ → ∀ i, X → Y i → ℚ) (i : Fin k)
    (Gr : (M ℓ G : ℕ) → LayeredGraph M) (hGr : IsA8Family Gr 2 (2/5))
    (τ : ℚ) (hτ : 0 < τ) (e0 : Y i → ℚ) :
    ∃ c : ℝ, 0 < c ∧ ∀ M, AdmissibleM M → ∃ n : ℕ, ∀ lam ≥ n,
      wprob ((accessTest C apx M i Gr τ e0).seedW lam) (fun z => overflows τ e0 z.1) ≤
        (M lam:ℝ) * exp (-c*(M lam:ℝ)^4) := by
  obtain ⟨_,_,e,m₀,_,_,_,_,H⟩ := hGr
  obtain ⟨c,hc,n,Hc⟩ := sampler_overflow C τ hτ e0 e
  refine ⟨c,hc,fun M hm => ⟨max n m₀ + 1,fun lam hl => ?_⟩⟩
  have grow := (hm.2 lam).2.2
  have hpow : lam ≤ lam^5 := Nat.le_self_pow (by decide) _
  have hn : n ≤ M lam := by omega
  have hb : m₀ ≤ M lam := by omega
  have hm1 : 1 ≤ M lam := by omega
  have hr : (1:ℝ) ≤ M lam := by exact_mod_cast hm1
  have gp : gPar (M lam) ≤ M lam := by
    apply Nat.ceil_le.mpr
    simpa using Real.rpow_le_rpow_of_exponent_le hr (show (2:ℝ)/5 ≤ 1 by norm_num)
  have width := (H _ hb (hm.2 lam).2.1 (M lam ^ 2) (gPar (M lam))
    (one_le_pow₀ hm1) (by push_cast; norm_num) (Nat.le_ceil _) gp).2.2.2
  rw [seed_event C apx M i Gr τ e0 lam (overflows τ e0)]
  exact Hc _ hn _ width
end
end NoisyOWMPC.AccessGap

namespace NoisyOWMPC.AccessGap
open Classical Filter Real Topology
noncomputable section

theorem tail_combine (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ m ≥ N,
      exp (-a*(m:ℝ)^3) + m * exp (-b*(m:ℝ)^4) ≤ exp (-c*(m:ℝ)^3) := by
  let c := min a b / 4
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨n,hn⟩ := exists_nat_ge (1/c)
  refine ⟨c,hc,n+1,fun m hm => ?_⟩
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hnm : (n:ℝ) ≤ m := by exact_mod_cast (show n ≤ m by omega)
  have cm := (div_le_iff₀ hc).mp (hn.trans hnm)
  have cub : (m:ℝ) ≤ (m:ℝ)^3 := le_self_pow₀ hm1 (by decide)
  have four : (m:ℝ)^3 ≤ (m:ℝ)^4 := pow_le_pow_right₀ hm1 (by decide)
  have large : 1 ≤ c*(m:ℝ)^3 := by nlinarith [mul_le_mul_of_nonneg_left cub hc.le]
  have absorb : (m:ℝ) ≤ c*(m:ℝ)^3 := by
    have sqle : (m:ℝ)^2 ≤ (m:ℝ)^3 := pow_le_pow_right₀ hm1 (by decide)
    nlinarith [mul_le_mul_of_nonneg_right cm (show 0 ≤ (m:ℝ) by positivity),mul_le_mul_of_nonneg_left sqle hc.le]
  have ac : 2*c ≤ a := by dsimp [c]; linarith [min_le_left a b]
  have bc : 3*c ≤ b := by dsimp [c]; linarith [min_le_right a b]
  have one : exp (-a*(m:ℝ)^3) ≤ exp (-2*c*(m:ℝ)^3) := by
    apply exp_le_exp.mpr; nlinarith [mul_le_mul_of_nonneg_right ac (show 0 ≤ (m:ℝ)^3 by positivity)]
  have two : (m:ℝ)*exp (-b*(m:ℝ)^4) ≤ exp (-2*c*(m:ℝ)^3) := by
    calc
      _ ≤ exp (c*(m:ℝ)^3)*exp (-b*(m:ℝ)^4) := by
        gcongr; linarith [Real.add_one_le_exp (c*(m:ℝ)^3)]
      _ ≤ _ := by rw [← exp_add]; apply exp_le_exp.mpr
                  nlinarith [mul_le_mul_of_nonneg_left four hb.le,
                    mul_le_mul_of_nonneg_right bc (show 0 ≤ (m:ℝ)^3 by positivity)]
  calc
    _ ≤ 2*exp (-2*c*(m:ℝ)^3) := by linarith
    _ ≤ exp (c*(m:ℝ)^3)*exp (-2*c*(m:ℝ)^3) := by
      gcongr; linarith [Real.add_one_le_exp (c*(m:ℝ)^3)]
    _ = _ := by rw [← exp_add]; congr 1; ring

theorem graph_small (u : ℝ) (hu : 0 < u) : ∃ N : ℕ, ∀ m ≥ N, (gPar m:ℝ) < u*m := by
  have lim := (tendsto_rpow_neg_atTop (show 0 < (3:ℝ)/5 by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n,hn⟩ := eventually_atTop.1 (lim.eventually_lt_const (show 0 < u/2 by positivity))
  obtain ⟨n',hn'⟩ := exists_nat_ge (2/u)
  refine ⟨max n n'+1,fun m hm => ?_⟩
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have bound := hn m (by omega)
  change (m:ℝ)^(-((3:ℝ)/5)) < u/2 at bound
  have shift : (m:ℝ)^((2:ℝ)/5) = (m:ℝ)^(-((3:ℝ)/5)) * m := by
    conv_rhs => rhs; rw [← rpow_one (m:ℝ)]
    rw [← rpow_add hm']; norm_num
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ (m:ℝ)^((2:ℝ)/5) by positivity)
  have aux := (div_le_iff₀ hu).mp (hn'.trans (show (n':ℝ) ≤ m by exact_mod_cast (show n' ≤ m by omega)))
  change (⌈(m:ℝ)^((2:ℝ)/5)⌉₊:ℝ) < _
  rw [shift] at ceil ⊢
  nlinarith [mul_lt_mul_of_pos_right bound hm']
end
end NoisyOWMPC.AccessGap

namespace NoisyOWMPC
open AccessGap Real

/-- **Lemma 5.9 (Recoverability of the access test)** (Ishai, Lu, Zafar, STOC 2027 submission
(manuscript sha256 3a9569fa…), Lemma 5.9, p.25, in the setting of Lemma 5.5, p.24): "Except with
probability `e^{−Ω(M³)}` over `st` and `σ`, every query `y` with `A_{Recons(st,σ)}(y) = 1` satisfies
`σ ∈ Rec(st, y)`."

Setting: `k > 1` receivers, `C_i ⋠ C_{−i}`, Construction 5.6 with the recovery threshold `τ_acc`
"chosen in Section B.1 as a function of `E`" (B.1, p.49: "Choose the rational constant `τ_acc` of
(5.10) with `0 < τ_acc < min{Δ/16, 1/16}`"), any stochastic row `e₀` for the empty sets of (5.10),
the access expander of a family as in Corollary A.8 with `(c, γ) = (2, 2/5)` (p.25), rational
approximations `apx`, and every polynomial `M ≥ λ⁵` with `M + 1` a power of two.

**Formalization Note** `e^{−Ω(M³)}` is `exp(−c M³)` for a constant `c > 0` (depending on the channel,
`τ_acc`, the expander family and `apx`, not on `M`) and all large `λ`. The threshold bound `τ₀` depends
only on the channel. -/
theorem access_recovery_proof {k : ℕ} (hk : 1 < k) {X : Type} [Fintype X] {Y : Fin k → Type}
    [∀ i, Fintype (Y i)] (C : ∀ i, DMC X (Y i)) (i : Fin k)
    (hnd : ¬ Degraded (C i).P (minusP C i)) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℚ, 0 < τ → (τ : ℝ) < τ₀ →
      ∀ e0 : Y i → ℚ, (∀ b, 0 ≤ e0 b) → ∑ b, e0 b = 1 →
      ∀ Gr : (M ℓ G : ℕ) → LayeredGraph M, IsA8Family Gr 2 (2 / 5) →
      ∀ apx : ℕ → ∀ i, X → Y i → ℚ, IsApx C apx →
        ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ → ℕ, AdmissibleM M → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
          wprob ((accessTest C apx M i Gr τ e0).seedW lam) (fun z => ∃ y,
              (accessTest C apx M i Gr τ e0).test lam
                ((accessTest C apx M i Gr τ e0).recons lam z.1 z.2) y = true ∧
              z.2 ∉ (accessTest C apx M i Gr τ e0).recov lam z.1 y) ≤
            Real.exp (-c * (M lam : ℝ) ^ 3) := by
  classical
  cases isEmpty_or_nonempty X with
  | inl empty =>
    letI := empty
    refine ⟨1,by norm_num,fun τ _ _ e0 _ _ Gr _ apx _ => ⟨1,by norm_num,fun M hm => ⟨1,fun lam hl => ?_⟩⟩⟩
    have grow := (hm.2 lam).2.2
    have hpow : lam ≤ lam^5 := Nat.le_self_pow (by decide) _
    exact (empty_seed_event C apx M i Gr τ e0 lam (by omega) _).le.trans (Real.exp_pos _).le
  | inr non =>
    letI := non
    obtain ⟨δ,hd,gap⟩ := access_gap C i hnd
    let D := (Fintype.card X:ℝ)⁻¹*δ
    have hD : 0 < D := by dsimp [D]; positivity
    refine ⟨D/16,by positivity,?_⟩
    intro τ hτ hτ' e0 he hs Gr hGr apx ha
    let η := D/12
    have hη : 0 < η := by dsimp [η]; positivity
    obtain ⟨a,ha',HA⟩ := seed_types C apx i Gr τ e0 η hη
    obtain ⟨b,hb,HB⟩ := seed_overflow C apx i Gr hGr τ hτ e0
    obtain ⟨c,hc,N,H⟩ := tail_combine a b ha' hb
    obtain ⟨nG,Gsmall⟩ := graph_small (D/8) (by positivity)
    obtain ⟨nE,hE⟩ := exists_nat_ge (2/η)
    obtain ⟨_,_,_,nF,_,_,_,_,family⟩ := hGr
    refine ⟨c,hc,fun M hm => ?_⟩
    obtain ⟨nA,hA⟩ := HA M hm
    obtain ⟨nB,hB⟩ := HB M hm
    refine ⟨nA+nB+N+nG+nE+nF+1,fun lam hl => ?_⟩
    have grow := (hm.2 lam).2.2
    have hpow : lam ≤ lam^5 := Nat.le_self_pow (by decide) _
    have hm1 : 1 ≤ M lam := by omega
    have hr : (1:ℝ) ≤ M lam := by exact_mod_cast hm1
    have gp : gPar (M lam) ≤ M lam := by
      apply Nat.ceil_le.mpr
      simpa using Real.rpow_le_rpow_of_exponent_le hr (show (2:ℝ)/5 ≤ 1 by norm_num)
    have graph := (family _ (by omega : nF ≤ M lam) (hm.2 lam).2.1 (M lam ^ 2) (gPar (M lam))
      (one_le_pow₀ hm1) (by push_cast; norm_num) (Nat.le_ceil _) gp).1
    have room := Gsmall (M lam) (by omega)
    have slack : (2:ℝ)^(-(lam:ℤ))+1/(M lam:ℝ) ≤ η := by
      have hx : (nE:ℝ) ≤ M lam := by exact_mod_cast (show nE ≤ M lam by omega)
      have hy : (nE:ℝ) ≤ (2:ℝ)^lam := by
        exact_mod_cast (show nE ≤ 2^lam from le_trans (by omega : nE ≤ lam) (Nat.le_of_lt (lam.lt_two_pow_self)))
      have hmpos : 0 < (M lam:ℝ) := by linarith
      rw [zpow_neg,zpow_natCast,← one_div]
      have p1 := (div_le_iff₀ hη).mp (hE.trans hx)
      have p2 := (div_le_iff₀ hη).mp (hE.trans hy)
      have u : 1/(M lam:ℝ) ≤ η/2 := (div_le_iff₀ hmpos).mpr (by linarith)
      have v : 1/(2:ℝ)^lam ≤ η/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      linarith
    apply (failure_cover C apx ha M i hk Gr lam η δ (by omega) gap τ hτ.le e0 he hs graph ?_ slack).trans
    · exact (add_le_add (hA lam (by omega)) (hB lam (by omega))).trans (H _ (by omega))
    · change _ < (M lam:ℝ)*(D-3*η)
      dsimp only [η]; nlinarith [mul_lt_mul_of_pos_right hτ' (show 0 < (M lam:ℝ) by linarith)]

end NoisyOWMPC

open NoisyOWMPC
theorem solution {k : ℕ} (hk : 1 < k) {X : Type} [Fintype X] {Y : Fin k → Type}
    [∀ i, Fintype (Y i)] (C : ∀ i, DMC X (Y i)) (i : Fin k)
    (hnd : ¬ Degraded (C i).P (minusP C i)) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℚ, 0 < τ → (τ : ℝ) < τ₀ →
      ∀ e0 : Y i → ℚ, (∀ b, 0 ≤ e0 b) → ∑ b, e0 b = 1 →
      ∀ Gr : (M ℓ G : ℕ) → LayeredGraph M, IsA8Family Gr 2 (2 / 5) →
      ∀ apx : ℕ → ∀ i, X → Y i → ℚ, IsApx C apx →
        ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ → ℕ, AdmissibleM M → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
          wprob ((accessTest C apx M i Gr τ e0).seedW lam) (fun z => ∃ y,
              (accessTest C apx M i Gr τ e0).test lam
                ((accessTest C apx M i Gr τ e0).recons lam z.1 z.2) y = true ∧
              z.2 ∉ (accessTest C apx M i Gr τ e0).recov lam z.1 y) ≤
            Real.exp (-c * (M lam : ℝ) ^ 3) := NoisyOWMPC.access_recovery_proof hk C i hnd
#print axioms solution
