-- Prove2me | solution 1 for CEPolytopeHard.claim_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:12:50.145003+00:00
-- url     : https://prove2.me/submissions/d2a07cad-4991-417f-8223-2a524be6a0d7

import Mathlib
import Definitions.hex_23.hex_28.Def_CEPolytopeHard_nnorm
import Definitions.hex_39.hex_db.Def_CEPolytopeHard_IsStochastic
import Definitions.hex_49.hex_d8.Def_CEPolytopeHard_IsApproxCE
import Definitions.hex_f2.hex_f5.Def_CEPolytopeHard_liftedGame
import Definitions.hex_53.hex_50.Def_CEPolytopeHard_geo
import Definitions.hex_ee.hex_61.Def_CEPolytopeHard_IsConvexEFP
import Theorems.hex_85.hex_22.Thm_CEPolytopeHard_Red_geo_basic
import Theorems.hex_dc.hex_f3.Thm_CEPolytopeHard_claim_4_3
import Theorems.hex_ee.hex_e1.Thm_CEPolytopeHard_interpolant_bounds
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Classical
namespace CEFSD
open CEPolytopeHard
section norms
variable {ι : Type} [Fintype ι]
noncomputable def nsq (v : ι → ℝ) : ℝ := (1 / (Fintype.card ι : ℝ)) * ∑ a, v a ^ 2
noncomputable def nip (u v : ι → ℝ) : ℝ := (1 / (Fintype.card ι : ℝ)) * ∑ a, u a * v a
lemma nsq_nonneg (v : ι → ℝ) : 0 ≤ nsq v := by
  unfold nsq
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun a _ => sq_nonneg (v a)))
lemma nnorm_eq (v : ι → ℝ) : nnorm v = Real.sqrt (nsq v) := rfl
lemma nnorm_nonneg' (v : ι → ℝ) : 0 ≤ nnorm v := Real.sqrt_nonneg _
lemma nnorm_sq (v : ι → ℝ) : nnorm v ^ 2 = nsq v := Real.sq_sqrt (nsq_nonneg v)
lemma nip_comm (u v : ι → ℝ) : nip u v = nip v u := by
  unfold nip; congr 1; exact Finset.sum_congr rfl (fun a _ => mul_comm _ _)
lemma nip_le (u v : ι → ℝ) : nip u v ≤ nnorm u * nnorm v := by
  have hD : (0:ℝ) ≤ 1 / (Fintype.card ι : ℝ) := by positivity
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have h2 : |∑ a, u a * v a| ≤ Real.sqrt (∑ a, u a ^ 2) * Real.sqrt (∑ a, v a ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg (fun a _ => sq_nonneg (u a)))]
    exact Real.abs_le_sqrt h1
  rw [nnorm_eq, nnorm_eq, nsq, nsq, Real.sqrt_mul hD, Real.sqrt_mul hD]
  unfold nip
  have : Real.sqrt (1 / ↑(Fintype.card ι)) * Real.sqrt (∑ a, u a ^ 2) *
      (Real.sqrt (1 / ↑(Fintype.card ι)) * Real.sqrt (∑ a, v a ^ 2)) =
      (Real.sqrt (1 / ↑(Fintype.card ι)) * Real.sqrt (1 / ↑(Fintype.card ι))) *
      (Real.sqrt (∑ a, u a ^ 2) * Real.sqrt (∑ a, v a ^ 2)) := by ring
  rw [this, Real.mul_self_sqrt hD]
  exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) h2) hD
lemma nsq_add (u v : ι → ℝ) : nsq (u + v) = nsq u + 2 * nip u v + nsq v := by
  have : ∀ a, (u a + v a) ^ 2 = u a ^ 2 + 2 * (u a * v a) + v a ^ 2 := by intro a; ring
  simp only [nsq, nip, Pi.add_apply, this, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring
lemma nsq_sub (u v : ι → ℝ) : nsq (u - v) = nsq u - 2 * nip u v + nsq v := by
  have : ∀ a, (u a - v a) ^ 2 = u a ^ 2 - 2 * (u a * v a) + v a ^ 2 := by intro a; ring
  simp only [nsq, nip, Pi.sub_apply, this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  ring
lemma nnorm_add_le (u v : ι → ℝ) : nnorm (u + v) ≤ nnorm u + nnorm v := by
  have h : nsq (u + v) ≤ (nnorm u + nnorm v) ^ 2 := by
    rw [nsq_add, add_sq, nnorm_sq, nnorm_sq]
    have := nip_le u v
    linarith
  calc nnorm (u + v) = Real.sqrt (nsq (u + v)) := rfl
    _ ≤ Real.sqrt ((nnorm u + nnorm v) ^ 2) := Real.sqrt_le_sqrt h
    _ = nnorm u + nnorm v := Real.sqrt_sq (add_nonneg (nnorm_nonneg' u) (nnorm_nonneg' v))
lemma nsq_smul (c : ℝ) (v : ι → ℝ) : nsq (c • v) = c ^ 2 * nsq v := by
  simp only [nsq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  ring
lemma nnorm_smul (c : ℝ) (v : ι → ℝ) : nnorm (c • v) = |c| * nnorm v := by
  rw [nnorm_eq, nsq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  rfl
lemma nnorm_zero' : nnorm (0 : ι → ℝ) = 0 := by
  simp [nnorm]
lemma nnorm_sum_le {α : Type} (s : Finset α) (f : α → ι → ℝ) :
    nnorm (∑ j ∈ s, f j) ≤ ∑ j ∈ s, nnorm (f j) := by
  induction s using Finset.induction_on with
  | empty => simp [nnorm_zero']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (nnorm_add_le _ _).trans (by linarith)
lemma nnorm_wsum_le {α : Type} (s : Finset α) (p : α → ℝ) (hp : ∀ j ∈ s, 0 ≤ p j)
    (f : α → ι → ℝ) : nnorm (∑ j ∈ s, p j • f j) ≤ ∑ j ∈ s, p j * nnorm (f j) := by
  refine (nnorm_sum_le s _).trans (le_of_eq (Finset.sum_congr rfl (fun j hj => ?_)))
  rw [nnorm_smul, abs_of_nonneg (hp j hj)]
lemma nnorm_sub_comm (u v : ι → ℝ) : nnorm (u - v) = nnorm (v - u) := by
  unfold nnorm
  congr 2
  exact Finset.sum_congr rfl (fun a _ => by simp only [Pi.sub_apply]; ring)
lemma nsq_le_one (x : ι → ℝ) (hx : x ∈ Set.Icc (0 : ι → ℝ) 1) : nsq x ≤ 1 := by
  unfold nsq
  have h : ∀ a, x a ^ 2 ≤ 1 := by
    intro a
    have h0 : 0 ≤ x a := hx.1 a
    have h1 : x a ≤ 1 := hx.2 a
    nlinarith
  have hs : ∑ a, x a ^ 2 ≤ (Fintype.card ι : ℝ) := by
    calc ∑ a, x a ^ 2 ≤ ∑ _a : ι, (1 : ℝ) := Finset.sum_le_sum (fun a _ => h a)
      _ = (Fintype.card ι : ℝ) := by simp
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h0
  · simp [h0]
  · have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast h0
    rw [div_mul_eq_mul_div, one_mul, div_le_one hc]
    exact hs
lemma nnorm_le_one (x : ι → ℝ) (hx : x ∈ Set.Icc (0 : ι → ℝ) 1) : nnorm x ≤ 1 := by
  rw [nnorm_eq]
  calc Real.sqrt (nsq x) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (nsq_le_one x hx)
    _ = 1 := Real.sqrt_one
lemma nip_smul_right (c : ℝ) (u v : ι → ℝ) : nip u (c • v) = c * nip u v := by
  simp only [nip, Pi.smul_apply, smul_eq_mul]
  have : ∀ a, u a * (c * v a) = c * (u a * v a) := fun a => by ring
  simp_rw [this, ← Finset.mul_sum]
  ring
lemma nip_sub_left (u u' v : ι → ℝ) : nip (u - u') v = nip u v - nip u' v := by
  simp only [nip, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  try ring
lemma nip_sub_right (u v v' : ι → ℝ) : nip u (v - v') = nip u v - nip u v' := by
  simp only [nip, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  try ring
lemma nip_wsum_right {α : Type} [Fintype α] (u : ι → ℝ) (p : α → ℝ) (f : α → ι → ℝ) :
    nip u (∑ j, p j • f j) = ∑ j, p j * nip u (f j) := by
  simp only [nip, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun a _ => by ring))
end norms
section jensen
lemma wsum_le_sqrt {k : ℕ} (w a : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    ∑ i, w i * a i ≤ Real.sqrt (∑ i, w i * a i ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * a i)
  have e1 : ∀ i, Real.sqrt (w i) * (Real.sqrt (w i) * a i) = w i * a i := by
    intro i; rw [← mul_assoc, Real.mul_self_sqrt (hw i)]
  have e2 : ∀ i, Real.sqrt (w i) ^ 2 = w i := fun i => Real.sq_sqrt (hw i)
  have e3 : ∀ i, (Real.sqrt (w i) * a i) ^ 2 = w i * a i ^ 2 := by
    intro i; rw [mul_pow, Real.sq_sqrt (hw i)]
  simp only [e1, e2, e3, hs, one_mul] at h
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt h)
end jensen
section kern
variable {k : ℕ} {T : Type}
noncomputable def mass (κ : Fin k → T) (w : Fin k → ℝ) (i : Fin k) : ℝ :=
  ∑ j, if κ j = κ i then w j else 0
noncomputable def kern (κ : Fin k → T) (w : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j => if κ i = κ j then w j / mass κ w i else 0
variable {κ : Fin k → T} {w : Fin k → ℝ}
lemma mass_pos (hw : ∀ i, 0 < w i) (i : Fin k) : 0 < mass κ w i := by
  unfold mass
  calc (0:ℝ) < w i := hw i
    _ = (if κ i = κ i then w i else 0) := by simp
    _ ≤ ∑ j, if κ j = κ i then w j else 0 :=
      Finset.single_le_sum (f := fun j => if κ j = κ i then w j else 0)
        (fun j _ => by split_ifs; exacts [(hw j).le, le_rfl]) (Finset.mem_univ i)
lemma mass_congr {i i' : Fin k} (h : κ i = κ i') : mass κ w i = mass κ w i' := by
  unfold mass; rw [h]
lemma kern_congr {i i' : Fin k} (h : κ i = κ i') (j : Fin k) :
    kern κ w i j = kern κ w i' j := by
  unfold kern; rw [mass_congr h, h]
lemma kern_nonneg (hw : ∀ i, 0 < w i) (i j : Fin k) : 0 ≤ kern κ w i j := by
  unfold kern
  split_ifs
  · exact div_nonneg (hw j).le (mass_pos hw i).le
  · exact le_rfl
lemma kern_row (hw : ∀ i, 0 < w i) (i : Fin k) : ∑ j, kern κ w i j = 1 := by
  unfold kern
  have : ∀ j, (if κ i = κ j then w j / mass κ w i else 0) =
      (if κ j = κ i then w j else 0) / mass κ w i := by
    intro j
    by_cases h : κ i = κ j
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun e => h e.symm), zero_div]
  rw [Finset.sum_congr rfl (fun j _ => this j), ← Finset.sum_div]
  show mass κ w i / mass κ w i = 1
  exact div_self (mass_pos hw i).ne'
lemma kern_db (i j : Fin k) : w i * kern κ w i j = w j * kern κ w j i := by
  unfold kern
  by_cases h : κ i = κ j
  · rw [if_pos h, if_pos h.symm, mass_congr h]; ring
  · rw [if_neg h, if_neg (fun e => h e.symm)]; ring
lemma kern_eq_zero {i j : Fin k} (h : ¬ κ i = κ j) : kern κ w i j = 0 := by
  unfold kern; rw [if_neg h]
lemma kern_K3 (hw : ∀ i, 0 < w i) (F : Fin k → Fin k → ℝ)
    (hF : ∀ i j, κ i = κ j → F i j = F j j) :
    ∑ i, w i * ∑ j, kern κ w i j * F i j = ∑ j, w j * F j j := by
  have h1 : ∀ i j, w i * (kern κ w i j * F i j) = w j * (kern κ w j i * F j j) := by
    intro i j
    by_cases h : κ i = κ j
    · rw [hF i j h, ← mul_assoc, kern_db, mul_assoc]
    · rw [kern_eq_zero h, kern_eq_zero (fun e => h e.symm)]; ring
  calc ∑ i, w i * ∑ j, kern κ w i j * F i j = ∑ i, ∑ j, w j * (kern κ w j i * F j j) := by
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => h1 i j)
    _ = ∑ j, ∑ i, w j * (kern κ w j i * F j j) := Finset.sum_comm
    _ = ∑ j, w j * F j j := by
        apply Finset.sum_congr rfl; intro j _
        rw [← Finset.mul_sum, ← Finset.sum_mul, kern_row hw, one_mul]
lemma kern_stat (hw : ∀ i, 0 < w i) (j : Fin k) : ∑ i, w i * kern κ w i j = w j := by
  calc ∑ i, w i * kern κ w i j = ∑ i, w j * kern κ w j i :=
        Finset.sum_congr rfl (fun i _ => kern_db i j)
    _ = w j := by rw [← Finset.mul_sum, kern_row hw, mul_one]
lemma kern_stoch (hw : ∀ i, 0 < w i) : IsStochastic (kern κ w) :=
  ⟨kern_nonneg hw, kern_row hw⟩
lemma kern_stationary (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) :
    IsStationary (kern κ w) w :=
  ⟨fun i => (hw i).le, hs, kern_stat hw⟩
lemma kern_mul_row {ι : Type} (K : Matrix (Fin k) (Fin k) ℝ) (V : Matrix (Fin k) ι ℝ)
    (i : Fin k) : (K * V) i = ∑ j, K i j • V j := by
  ext a
  simp [Matrix.mul_apply, Finset.sum_apply]
lemma kern_proj {ι : Type} [Fintype ι] (hw : ∀ i, 0 < w i) (H : Fin k → ι → ℝ)
    (hH : ∀ i j, κ i = κ j → H i = H j) (V : Matrix (Fin k) ι ℝ) :
    ∑ i, w i * nip (H i) ((kern κ w * V) i) = ∑ i, w i * nip (H i) (V i) := by
  have := kern_K3 (κ := κ) hw (fun i j => nip (H i) (V j)) (fun i j h => by simp only [hH i j h])
  rw [← this]
  apply Finset.sum_congr rfl; intro i _
  rw [kern_mul_row]
  exact congrArg _ (nip_wsum_right (H i) (fun j => kern κ w i j) (fun j => V j))
end kern
section markov
variable {k : ℕ}
lemma stoch_mul {A B : Matrix (Fin k) (Fin k) ℝ} (hA : IsStochastic A) (hB : IsStochastic B) :
    IsStochastic (A * B) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · rw [Matrix.mul_apply]; exact Finset.sum_nonneg (fun l _ => mul_nonneg (hA.1 i l) (hB.1 l j))
  · simp_rw [Matrix.mul_apply]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hB.2, mul_one]; exact hA.2 i
lemma stat_mul {A B : Matrix (Fin k) (Fin k) ℝ} {w : Fin k → ℝ} (hA : IsStationary A w)
    (hB : IsStationary B w) : IsStationary (A * B) w := by
  refine ⟨hA.1, hA.2.1, fun j => ?_⟩
  simp_rw [Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, hA.2.2]
  exact hB.2.2 j
lemma stoch_avg {q : ℕ} (hq : 1 ≤ q) (A : Fin q → Matrix (Fin k) (Fin k) ℝ)
    (hA : ∀ j, IsStochastic (A j)) : IsStochastic ((1 / (q : ℝ)) • ∑ j, A j) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  refine ⟨fun i l => ?_, fun i => ?_⟩
  · simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun j _ => (hA j).1 i l))
  · simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [(hA _).2]
    simp; field_simp
lemma stat_avg {q : ℕ} (hq : 1 ≤ q) (A : Fin q → Matrix (Fin k) (Fin k) ℝ) {w : Fin k → ℝ}
    (hA : ∀ j, IsStationary (A j) w) : IsStationary ((1 / (q : ℝ)) • ∑ j, A j) w := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  refine ⟨(hA ⟨0, hq⟩).1, (hA ⟨0, hq⟩).2.1, fun l => ?_⟩
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have : ∀ i, w i * (1 / (q : ℝ) * ∑ j, A j i l) = 1 / (q : ℝ) * ∑ j, w i * A j i l := by
    intro i; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  simp_rw [this]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [(hA _).2.2]
  simp; field_simp
noncomputable def WN {ι : Type} [Fintype ι] (w : Fin k → ℝ) (V : Matrix (Fin k) ι ℝ) : ℝ :=
  ∑ i, w i * nnorm (V i)
variable {ι : Type} [Fintype ι] {w : Fin k → ℝ}
lemma WN_add_le (hw : ∀ i, 0 ≤ w i) (A B : Matrix (Fin k) ι ℝ) :
    WN w (A + B) ≤ WN w A + WN w B := by
  unfold WN
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (nnorm_add_le (A i) (B i)) (hw i))
lemma WN_smul (c : ℝ) (A : Matrix (Fin k) ι ℝ) : WN w (c • A) = |c| * WN w A := by
  unfold WN
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by
    rw [show (c • A) i = c • A i from rfl, nnorm_smul]; ring)
lemma WN_sum_le (hw : ∀ i, 0 ≤ w i) {q : ℕ} (A : Fin q → Matrix (Fin k) ι ℝ) :
    WN w (∑ j, A j) ≤ ∑ j, WN w (A j) := by
  unfold WN
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hw i)
  have e : (∑ j, A j) i = ∑ j, A j i := by ext a; simp [Matrix.sum_apply]
  rw [e]
  exact nnorm_sum_le _ _
lemma WN_mul_le {P : Matrix (Fin k) (Fin k) ℝ} (hP : IsStochastic P) (hS : IsStationary P w)
    (V : Matrix (Fin k) ι ℝ) : WN w (P * V) ≤ WN w V := by
  unfold WN
  calc ∑ i, w i * nnorm ((P * V) i) ≤ ∑ i, w i * ∑ j, P i j * nnorm (V j) := by
        refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (hS.1 i))
        rw [kern_mul_row]
        exact nnorm_wsum_le _ _ (fun j _ => hP.1 i j) _
    _ = ∑ j, (∑ i, w i * P i j) * nnorm (V j) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))
    _ = ∑ j, w j * nnorm (V j) := by simp_rw [hS.2.2]
lemma WN_le_sqrt (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (V : Matrix (Fin k) ι ℝ) :
    WN w V ≤ Real.sqrt (∑ i, w i * nsq (V i)) := by
  unfold WN
  have := wsum_le_sqrt w (fun i => nnorm (V i)) hw hs
  simp only [nnorm_sq] at this
  exact this
end markov
end CEFSD
namespace CEFSD
open CEPolytopeHard
section norms2
variable {ι : Type} [Fintype ι]
lemma nip_self (v : ι → ℝ) : nip v v = nsq v := by
  unfold nip nsq; congr 1; exact Finset.sum_congr rfl (fun a _ => by ring)
lemma nip_add_right (u v v' : ι → ℝ) : nip u (v + v') = nip u v + nip u v' := by
  simp only [nip, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  try ring
lemma nip_sum_right {α : Type} (s : Finset α) (u : ι → ℝ) (f : α → ι → ℝ) :
    nip u (∑ j ∈ s, f j) = ∑ j ∈ s, nip u (f j) := by
  simp only [nip, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm
lemma nsq_sub_id (x v : ι → ℝ) : nsq (x - v) = 2 * nip (v - x) v - nsq v + nsq x := by
  rw [nsq_sub, nip_sub_left, nip_self, nip_comm x v]
  ring
lemma nip_le_one (x y : ι → ℝ) (hx : x ∈ Set.Icc (0 : ι → ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ι → ℝ) 1) : nip x (y - x) ≤ 1 := by
  unfold nip
  have h : ∀ a, x a * (y - x) a ≤ 1 := by
    intro a
    have h0 : 0 ≤ x a := hx.1 a
    have h1 : x a ≤ 1 := hx.2 a
    have h2 : 0 ≤ y a := hy.1 a
    have h3 : y a ≤ 1 := hy.2 a
    simp only [Pi.sub_apply]
    nlinarith
  have hs : ∑ a, x a * (y - x) a ≤ (Fintype.card ι : ℝ) := by
    calc ∑ a, x a * (y - x) a ≤ ∑ _a : ι, (1 : ℝ) := Finset.sum_le_sum (fun a _ => h a)
      _ = (Fintype.card ι : ℝ) := by simp
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h0
  · simp [h0]
  · have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast h0
    rw [div_mul_eq_mul_div, one_mul, div_le_one hc]
    exact hs
end norms2
section game
variable {ι : Type} [Fintype ι] [Nonempty ι] {m q : ℕ}
noncomputable def liftS (m : ℕ) (v : ι → ℝ) : LStrat ι m :=
  fun a => (v a, pm m (v a), fun j => tent^[j.val] (v a))
lemma liftS_mem (v : ι → ℝ) (hv : v ∈ Set.Icc (0 : ι → ℝ) 1) : liftS m v ∈ LStratSet ι m := by
  intro a
  exact (claim_4_3 m (v a) ⟨hv.1 a, hv.2 a⟩).2
lemma card_pos' : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
lemma lcost_liftS (v : ι → ℝ) (hv : v ∈ Set.Icc (0 : ι → ℝ) 1) :
    lcost (liftS m v) ≤ nsq v + (4:ℝ) ^ (-((m:ℤ) + 1)) := by
  have e : lcost (liftS m v) = (1 / (Fintype.card ι : ℝ)) * ∑ a, pm m (v a) := rfl
  rw [e]
  have hD := card_pos' (ι := ι)
  have h : ∀ a, pm m (v a) ≤ v a ^ 2 + (4:ℝ) ^ (-((m:ℤ) + 1)) :=
    fun a => ((interpolant_bounds m).2.2 (v a) ⟨hv.1 a, hv.2 a⟩).2
  calc (1 / (Fintype.card ι : ℝ)) * ∑ a, pm m (v a)
      ≤ (1 / (Fintype.card ι : ℝ)) * ∑ a, (v a ^ 2 + (4:ℝ) ^ (-((m:ℤ) + 1))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a _ => h a)) (by positivity)
    _ = nsq v + (4:ℝ) ^ (-((m:ℤ) + 1)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add]
        unfold nsq
        congr 1
        field_simp
lemma nsq_le_lcost (s : LStrat ι m) (hs : s ∈ LStratSet ι m) : nsq (projX s) ≤ lcost s := by
  unfold nsq lcost projX
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a _ => ?_)) (by positivity)
  have h : InPoly13 m (s a).1 (s a).2.1 (s a).2.2 := hs a
  have hx : (s a).1 ∈ Set.Icc (0:ℝ) 1 := ⟨h.1, h.2.1⟩
  have h1 := ((interpolant_bounds m).2.2 _ hx).1
  have h2 := (claim_4_3 m _ hx).1.2 ⟨(s a).2.2, h⟩
  exact h1.trans h2
lemma projX_mem (s : LStrat ι m) (hs : s ∈ LStratSet ι m) :
    projX s ∈ Set.Icc (0 : ι → ℝ) 1 :=
  ⟨fun a => (hs a).1, fun a => (hs a).2.1⟩
lemma dev (M : ℝ) (gt : (Fin q → ι → ℝ) → ι → ℝ) (ε : ℝ) (μ : (Role q → LStrat ι m) →₀ ℝ)
    (hμ : IsApproxCE (E := fun _ : Role q => LStrat ι m) (fun _ => LStratSet ι m)
      (gameUtility m q M gt) ε μ)
    {k : ℕ} (prof : Fin k → (Role q → LStrat ι m)) (hmem : ∀ i, prof i ∈ μ.support)
    (hsum : ∀ f : (Role q → LStrat ι m) → ℝ, ∑ x ∈ μ.support, f x = ∑ i, f (prof i))
    (hw : ∀ i, 0 < μ (prof i)) (hs1 : ∑ i, μ (prof i) = 1)
    (R : Role q) (V : (Role q → LStrat ι m) → ι → ℝ)
    (hV : ∀ i, V (prof i) ∈ Set.Icc (0 : ι → ℝ) 1)
    (hu : ∀ s σ, gameUtility m q M gt R (Function.update s R σ) =
      2 * nip (projX σ) (V s) - lcost σ) :
    ∑ i, μ (prof i) * nsq (projX (prof i R) -
      (kern (fun i => prof i R) (fun i => μ (prof i)) * Matrix.of (fun i => V (prof i))) i)
      ≤ ε + (4:ℝ) ^ (-((m:ℤ) + 1)) := by
  set w : Fin k → ℝ := fun i => μ (prof i) with hwdef
  set κ : Fin k → LStrat ι m := fun i => prof i R with hκ
  set K := kern κ w with hK
  set Vm : Matrix (Fin k) ι ℝ := Matrix.of (fun i => V (prof i)) with hVm
  set c : ℝ := (4:ℝ) ^ (-((m:ℤ) + 1)) with hc
  have hwpos : ∀ i, 0 < w i := hw
  have hKV : ∀ i, (K * Vm) i = ∑ j, K i j • V (prof j) := by
    intro i; rw [kern_mul_row]; rfl
  have hVh_mem : ∀ i, (K * Vm) i ∈ Set.Icc (0 : ι → ℝ) 1 := by
    intro i
    rw [hKV]
    constructor
    · intro a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact Finset.sum_nonneg (fun j _ => mul_nonneg (kern_nonneg hwpos i j) ((hV j).1 a))
    · intro a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
      calc ∑ j, K i j * V (prof j) a ≤ ∑ j, K i j * 1 :=
            Finset.sum_le_sum (fun j _ =>
              mul_le_mul_of_nonneg_left ((hV j).2 a) (kern_nonneg hwpos i j))
        _ = 1 := by simp only [mul_one]; exact kern_row hwpos i
  have hVh_congr : ∀ i i', κ i = κ i' → (K * Vm) i = (K * Vm) i' := by
    intro i i' h; rw [hKV, hKV]
    exact Finset.sum_congr rfl (fun j _ => by rw [hK, kern_congr h])
  let φ : LStrat ι m → LStrat ι m := fun σ =>
    if h : ∃ i, κ i = σ then liftS m ((K * Vm) (Classical.choose h)) else σ
  have hφ : ∀ i, φ (prof i R) = liftS m ((K * Vm) i) := by
    intro i
    have h : ∃ i', κ i' = prof i R := ⟨i, rfl⟩
    rw [show φ (prof i R) = liftS m ((K * Vm) (Classical.choose h)) from dif_pos h]
    rw [hVh_congr _ i (Classical.choose_spec h)]
  have hmaps : Set.MapsTo φ (LStratSet ι m) (LStratSet ι m) := by
    intro σ hσ
    show (if h : ∃ i, κ i = σ then liftS m ((K * Vm) (Classical.choose h)) else σ) ∈
      LStratSet ι m
    split_ifs with h
    · exact liftS_mem _ (hVh_mem _)
    · exact hσ
  have hce : ∑ i, w i * (gameUtility m q M gt R (Function.update (prof i) R (φ (prof i R))) -
      gameUtility m q M gt R (prof i)) ≤ ε := by
    have := hμ.2.2.2 R φ hmaps
    rw [hsum] at this
    exact this
  have hupd : ∀ i, gameUtility m q M gt R (Function.update (prof i) R (φ (prof i R))) =
      2 * nip ((K * Vm) i) (V (prof i)) - lcost (liftS m ((K * Vm) i)) := by
    intro i; rw [hφ, hu]; rfl
  have horig : ∀ i, gameUtility m q M gt R (prof i) =
      2 * nip (projX (prof i R)) (V (prof i)) - lcost (prof i R) := by
    intro i
    have := hu (prof i) (prof i R)
    rwa [Function.update_eq_self] at this
  have hgain : ∀ i, 2 * nip ((K * Vm) i - projX (prof i R)) (V (prof i)) - nsq ((K * Vm) i) +
      nsq (projX (prof i R)) ≤
      (gameUtility m q M gt R (Function.update (prof i) R (φ (prof i R))) -
        gameUtility m q M gt R (prof i)) + c := by
    intro i
    rw [hupd, horig, nip_sub_left]
    have h1 := lcost_liftS (m := m) _ (hVh_mem i)
    have h2 := nsq_le_lcost _ (hμ.2.2.1 _ (hmem i) R)
    linarith
  have hproj : ∑ i, w i * nip ((K * Vm) i - projX (prof i R)) ((K * Vm) i) =
      ∑ i, w i * nip ((K * Vm) i - projX (prof i R)) (V (prof i)) := by
    have := kern_proj (κ := κ) hwpos (fun i => (K * Vm) i - projX (prof i R))
      (fun i j h => by
        show (K * Vm) i - projX (κ i) = (K * Vm) j - projX (κ j)
        rw [hVh_congr i j h, h]) Vm
    exact this
  calc ∑ i, w i * nsq (projX (prof i R) - (K * Vm) i)
      = ∑ i, w i * (2 * nip ((K * Vm) i - projX (prof i R)) ((K * Vm) i) - nsq ((K * Vm) i) +
          nsq (projX (prof i R))) := by
        exact Finset.sum_congr rfl (fun i _ => by rw [nsq_sub_id])
    _ = 2 * ∑ i, w i * nip ((K * Vm) i - projX (prof i R)) ((K * Vm) i) +
          ∑ i, w i * (nsq (projX (prof i R)) - nsq ((K * Vm) i)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
    _ = 2 * ∑ i, w i * nip ((K * Vm) i - projX (prof i R)) (V (prof i)) +
          ∑ i, w i * (nsq (projX (prof i R)) - nsq ((K * Vm) i)) := by rw [hproj]
    _ = ∑ i, w i * (2 * nip ((K * Vm) i - projX (prof i R)) (V (prof i)) - nsq ((K * Vm) i) +
          nsq (projX (prof i R))) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
    _ ≤ ∑ i, w i * ((gameUtility m q M gt R (Function.update (prof i) R (φ (prof i R))) -
          gameUtility m q M gt R (prof i)) + c) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hgain i) (hwpos i).le)
    _ = ∑ i, w i * (gameUtility m q M gt R (Function.update (prof i) R (φ (prof i R))) -
          gameUtility m q M gt R (prof i)) + c := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hs1, one_mul]
    _ ≤ ε + c := by linarith
end game
end CEFSD
namespace CEFSD
open CEPolytopeHard
lemma msum_row {k q : ℕ} {ι : Type} (A : Fin q → Matrix (Fin k) ι ℝ) (i : Fin k) :
    (∑ j, A j) i = ∑ j, A j i := by
  ext a; simp [Matrix.sum_apply]
lemma icc_coord {ι : Type} {v : ι → ℝ} (h : v ∈ Set.Icc (0 : ι → ℝ) 1) (a : ι) :
    0 ≤ v a ∧ v a ≤ 1 := ⟨h.1 a, h.2 a⟩
lemma cc_point {ι : Type} [Fintype ι] {q : ℕ} (x y : ι → ℝ) (z : Fin q → ι → ℝ) (lam M : ℝ)
    (hl : (1 + q * M) * lam = 1) :
    M * ∑ j, nsq (z j - x) = nip x (y - x) + (1 + q * M) * nip x (x - lam • (y + M • ∑ j, z j)) +
      M * ∑ j, nip (z j) (z j - x) := by
  have h1 : ∀ j, nsq (z j - x) = nsq (z j) - 2 * nip x (z j) + nsq x := fun j => by
    rw [nsq_sub, nip_comm]
  have h2 : ∀ j, nip (z j) (z j - x) = nsq (z j) - nip x (z j) := fun j => by
    rw [nip_sub_right, nip_self, nip_comm]
  simp only [h1, h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nip_sub_right, nip_self,
    nip_smul_right, nip_add_right, nip_sum_right]
  linear_combination (nip x y + M * ∑ j, nip x (z j)) * hl
theorem main_fs {ι : Type} [Fintype ι] [Nonempty ι] (m q : ℕ) (hq : 1 ≤ q) (M : ℝ)
    (hM : 1 ≤ M) (g : (ι → ℝ) → ι → ℝ)
    (hg : ∀ x ∈ Set.Icc (0 : ι → ℝ) 1, g x ∈ Set.Icc (0 : ι → ℝ) 1)
    (gt : (Fin q → ι → ℝ) → ι → ℝ)
    (hgt : ∀ z : Fin q → ι → ℝ, (∀ j, z j ∈ Set.Icc (0 : ι → ℝ) 1) → gt z ∈ Set.Icc (0 : ι → ℝ) 1)
    (h14 : ∀ (z : Fin q → ι → ℝ) (x : ι → ℝ), (∀ j, z j ∈ Set.Icc (0 : ι → ℝ) 1) →
      x ∈ Set.Icc (0 : ι → ℝ) 1 →
        nnorm (gt z - g x) ≤ 3 * q * Real.sqrt (∑ j, nnorm (z j - x) ^ 2))
    (ε : ℝ) (μ : (Role q → LStrat ι m) →₀ ℝ)
    (hμ : IsApproxCE (E := fun _ : Role q => LStrat ι m) (fun _ => LStratSet ι m)
      (gameUtility m q M gt) ε μ) :
    ∃ P : Matrix (Fin μ.support.card) (Fin μ.support.card) ℝ, IsStochastic P ∧
      IsStationary P (fun i => μ (μ.support.equivFin.symm i).1) ∧
      ∑ i, μ (μ.support.equivFin.symm i).1 *
        nnorm (projX ((μ.support.equivFin.symm i).1 none) -
          ∑ j, P i j • g (projX ((μ.support.equivFin.symm j).1 none))) ≤
        2 * (1 + q * M) * Real.sqrt (ε + (4 : ℝ) ^ (-((m : ℤ) + 1))) +
          3 * q * Real.sqrt (M⁻¹ + (2 * q + 1) * Real.sqrt (ε + (4 : ℝ) ^ (-((m : ℤ) + 1)))) := by
  set c : ℝ := (4:ℝ) ^ (-((m:ℤ) + 1)) with hc
  set ρ := Real.sqrt (ε + c) with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hM0 : 0 < M := by linarith
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hqM : 0 < 1 + q * M := by positivity
  set lam : ℝ := (1 + q * M)⁻¹ with hlam
  have hlam0 : 0 < lam := inv_pos.mpr hqM
  have hlam1 : lam ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hlamq : (1 + q * M) * lam = 1 := mul_inv_cancel₀ hqM.ne'
  set k := μ.support.card with hk
  let e : Fin k ≃ {x // x ∈ μ.support} := μ.support.equivFin.symm
  let prof : Fin k → (Role q → LStrat ι m) := fun i => (e i).1
  have hmem : ∀ i, prof i ∈ μ.support := fun i => (e i).2
  have hsum : ∀ f : (Role q → LStrat ι m) → ℝ, ∑ x ∈ μ.support, f x = ∑ i, f (prof i) := by
    intro f
    rw [← Finset.sum_coe_sort μ.support f]
    exact (Equiv.sum_comp e (fun x => f x.1)).symm
  have hw : ∀ i, 0 < μ (prof i) := fun i =>
    lt_of_le_of_ne (hμ.1 _) (Ne.symm (Finsupp.mem_support_iff.mp (hmem i)))
  have hs1 : ∑ i, μ (prof i) = 1 := by
    have h := hμ.2.1
    rw [Finsupp.sum, hsum (fun x => μ x)] at h
    exact h
  have hstrat : ∀ i R, prof i R ∈ LStratSet ι m := fun i R => hμ.2.2.1 _ (hmem i) R
  have hpm : ∀ i R, projX (prof i R) ∈ Set.Icc (0 : ι → ℝ) 1 :=
    fun i R => projX_mem _ (hstrat i R)
  let Vxf : (Role q → LStrat ι m) → ι → ℝ :=
    fun s => lam • (projX (s (some none)) + M • ∑ j, projX (s (some (some j))))
  let Gtf : (Role q → LStrat ι m) → ι → ℝ := fun s => gt (fun j => projX (s (some (some j))))
  have hVx_mem : ∀ i, Vxf (prof i) ∈ Set.Icc (0 : ι → ℝ) 1 := by
    intro i
    have hy := icc_coord (hpm i (some none))
    have hz := fun j => icc_coord (hpm i (some (some j)))
    have hs : ∀ a, ∑ j, projX (prof i (some (some j))) a ≤ q := by
      intro a
      calc ∑ j, projX (prof i (some (some j))) a ≤ ∑ _j : Fin q, (1:ℝ) :=
            Finset.sum_le_sum (fun j _ => (hz j a).2)
        _ = q := by simp
    have hs0 : ∀ a, 0 ≤ ∑ j, projX (prof i (some (some j))) a :=
      fun a => Finset.sum_nonneg (fun j _ => (hz j a).1)
    have e1 : ∀ a, Vxf (prof i) a =
        lam * (projX (prof i (some none)) a + M * ∑ j, projX (prof i (some (some j))) a) := by
      intro a; simp [Vxf, Finset.sum_apply]; ring
    constructor
    · intro a
      show 0 ≤ Vxf (prof i) a
      rw [e1]
      exact mul_nonneg hlam0.le (add_nonneg (hy a).1 (mul_nonneg hM0.le (hs0 a)))
    · intro a
      show Vxf (prof i) a ≤ 1
      rw [e1]
      calc lam * (projX (prof i (some none)) a + M * ∑ j, projX (prof i (some (some j))) a)
          ≤ lam * (1 + q * M) := by
            apply mul_le_mul_of_nonneg_left _ hlam0.le
            have := (hy a).2
            have := hs a
            nlinarith
        _ = 1 := by rw [mul_comm]; exact hlamq
  have hux : ∀ s σ, gameUtility m q M gt none (Function.update s none σ) =
      2 * nip (projX σ) (Vxf s) - lcost σ := by
    intro s σ
    simp only [gameUtility, Function.update_self, ne_eq, reduceCtorEq, not_false_eq_true,
      Function.update_of_ne]
    rw [show Vxf s = lam • (projX (s (some none)) + M • ∑ j, projX (s (some (some j)))) from rfl,
      nip_smul_right]
    simp only [nip, ip, hlam, div_eq_mul_inv, mul_inv]
    ring
  have huy : ∀ s σ, gameUtility m q M gt (some none) (Function.update s (some none) σ) =
      2 * nip (projX σ) (Gtf s) - lcost σ := by
    intro s σ
    simp only [gameUtility, Function.update_self, ne_eq, reduceCtorEq, not_false_eq_true,
      Function.update_of_ne, Option.some.injEq]
    simp only [Gtf, nip, ip]
    ring
  have huz : ∀ j : Fin q, ∀ s σ, gameUtility m q M gt (some (some j))
      (Function.update s (some (some j)) σ) = 2 * nip (projX σ) (projX (s none)) - lcost σ := by
    intro j s σ
    simp only [gameUtility, Function.update_self, ne_eq, reduceCtorEq, not_false_eq_true,
      Function.update_of_ne]
    simp only [nip, ip]
    ring
  have hD1 := dev M gt ε μ hμ prof hmem hsum hw hs1 none Vxf hVx_mem hux
  have hD2 := dev M gt ε μ hμ prof hmem hsum hw hs1 (some none) Gtf
    (fun i => hgt _ (fun j => hpm i (some (some j)))) huy
  have hD3 := fun j : Fin q => dev M gt ε μ hμ prof hmem hsum hw hs1 (some (some j))
    (fun s => projX (s none)) (fun i => hpm i none) (huz j)
  set w : Fin k → ℝ := fun i => μ (prof i) with hwdef
  have hw' : ∀ i, 0 < w i := hw
  have hw0 : ∀ i, 0 ≤ w i := fun i => (hw i).le
  have hs1' : ∑ i, w i = 1 := hs1
  let X : Matrix (Fin k) ι ℝ := Matrix.of fun i => projX (prof i none)
  let Y : Matrix (Fin k) ι ℝ := Matrix.of fun i => projX (prof i (some none))
  let Z : Fin q → Matrix (Fin k) ι ℝ := fun j => Matrix.of fun i => projX (prof i (some (some j)))
  let Gt : Matrix (Fin k) ι ℝ := Matrix.of fun i => Gtf (prof i)
  let GG : Matrix (Fin k) ι ℝ := Matrix.of fun i => g (projX (prof i none))
  let Vx : Matrix (Fin k) ι ℝ := Matrix.of fun i => Vxf (prof i)
  let Kx := kern (fun i => prof i none) w
  let Ky := kern (fun i => prof i (some none)) w
  let Kz : Fin q → Matrix (Fin k) (Fin k) ℝ := fun j => kern (fun i => prof i (some (some j))) w
  have hD1' : ∑ i, w i * nsq ((X - Kx * Vx) i) ≤ ε + c := hD1
  have hD2' : ∑ i, w i * nsq ((Y - Ky * Gt) i) ≤ ε + c := hD2
  have hD3' : ∀ j, ∑ i, w i * nsq ((Z j - Kz j * X) i) ≤ ε + c := hD3
  have hKx : IsStochastic Kx ∧ IsStationary Kx w := ⟨kern_stoch hw', kern_stationary hw' hs1'⟩
  have hKy : IsStochastic Ky ∧ IsStationary Ky w := ⟨kern_stoch hw', kern_stationary hw' hs1'⟩
  have hKz : ∀ j, IsStochastic (Kz j) ∧ IsStationary (Kz j) w :=
    fun j => ⟨kern_stoch hw', kern_stationary hw' hs1'⟩
  have hproj1 : ∑ i, w i * nip (X i) ((Kx * Vx) i) = ∑ i, w i * nip (X i) (Vx i) :=
    kern_proj (κ := fun i => prof i none) hw' (fun i => X i)
      (fun i j h => congrArg projX h) Vx
  have hproj3 : ∀ j, ∑ i, w i * nip (Z j i) ((Kz j * X) i) = ∑ i, w i * nip (Z j i) (X i) :=
    fun j => kern_proj (κ := fun i => prof i (some (some j))) hw' (fun i => Z j i)
      (fun i i' h => congrArg projX h) X
  have hVx : ∀ i, Vx i = lam • (Y i + M • ∑ j, Z j i) := by
    intro i; ext a; simp [Vx, Vxf, Y, Z, Finset.sum_apply]
    try ring
  have h14' : ∀ i, nnorm (Gt i - GG i) ≤ 3 * q * Real.sqrt (∑ j, nsq (Z j i - X i)) := by
    intro i
    have := h14 (fun j => projX (prof i (some (some j)))) (projX (prof i none))
      (fun j => hpm i _) (hpm i none)
    simp only [nnorm_sq] at this
    exact this
  have hgoal : ∀ P : Matrix (Fin k) (Fin k) ℝ,
      ∑ i, w i * nnorm (projX (prof i none) - ∑ j, P i j • g (projX (prof j none))) =
        WN w (X - P * GG) := by
    intro P; unfold WN; apply Finset.sum_congr rfl; intro i _
    congr 2
    show _ = X i - (P * GG) i
    rw [kern_mul_row]; rfl
  have hXm : ∀ i, X i ∈ Set.Icc (0 : ι → ℝ) 1 := fun i => hpm i none
  have hYm : ∀ i, Y i ∈ Set.Icc (0 : ι → ℝ) 1 := fun i => hpm i (some none)
  have hZm : ∀ j i, Z j i ∈ Set.Icc (0 : ι → ℝ) 1 := fun j i => hpm i (some (some j))
  have hXprof : ∀ i, ∃ s ∈ μ.support, X i = projX (s none) := fun i => ⟨prof i, hmem i, rfl⟩
  set Pz : Matrix (Fin k) (Fin k) ℝ := (1 / (q:ℝ)) • ∑ j, Kx * Kz j with hPzdef
  have hPz : IsStochastic Pz := stoch_avg hq _ (fun j => stoch_mul hKx.1 (hKz j).1)
  have hPzs : IsStationary Pz w := stat_avg hq _ (fun j => stat_mul hKx.2 (hKz j).2)
  obtain ⟨_, hgA, _, _, hgst, hgstat, _⟩ := Red.geo_basic Pz hPz lam hlam0 hlam1
  set G := geo Pz lam with hGdef
  have hP : IsStochastic (G * (Kx * Ky)) := stoch_mul hgst (stoch_mul hKx.1 hKy.1)
  have hPs : IsStationary (G * (Kx * Ky)) w := stat_mul (hgstat w hPzs) (stat_mul hKx.2 hKy.2)
  refine ⟨G * (Kx * Ky), hP, hPs, ?_⟩
  show (∑ i, w i * nnorm ((fun i => X i) i - ∑ j, (G * (Kx * Ky)) i j • g ((fun i => X i) j))) ≤ _
  rw [show (∑ i, w i * nnorm ((fun i => X i) i - ∑ j, (G * (Kx * Ky)) i j • g ((fun i => X i) j))) =
      WN w (X - (G * (Kx * Ky)) * GG) from hgoal _]
  clear_value X Y Z Gt GG Vx Kx Ky Kz
  obtain ⟨E1, hE1⟩ : ∃ E, E = X - Kx * Vx := ⟨_, rfl⟩
  obtain ⟨E2, hE2⟩ : ∃ E, E = Y - Ky * Gt := ⟨_, rfl⟩
  obtain ⟨E3, hE3⟩ : ∃ E : Fin q → Matrix (Fin k) ι ℝ, E = fun j => Z j - Kz j * X := ⟨_, rfl⟩
  have hE1b : WN w E1 ≤ ρ := by
    rw [hE1]; exact (WN_le_sqrt hw0 hs1' _).trans (Real.sqrt_le_sqrt hD1')
  have hE2b : WN w E2 ≤ ρ := by
    rw [hE2]; exact (WN_le_sqrt hw0 hs1' _).trans (Real.sqrt_le_sqrt hD2')
  have hE3b : ∀ j, WN w (E3 j) ≤ ρ := by
    intro j; rw [hE3]; exact (WN_le_sqrt hw0 hs1' _).trans (Real.sqrt_le_sqrt (hD3' j))
  have hnipE : ∀ (u : Fin k → ι → ℝ) (E : Matrix (Fin k) ι ℝ),
      (∀ i, u i ∈ Set.Icc (0 : ι → ℝ) 1) → ∑ i, w i * nip (u i) (E i) ≤ WN w E := by
    intro u E hu
    unfold WN
    refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (hw0 i))
    have h1 := nip_le (u i) (E i)
    have h2 := nnorm_le_one _ (hu i)
    have h3 := nnorm_nonneg' (E i)
    nlinarith
  have hB : ∑ i, w i * nip (X i) (X i - Vx i) ≤ ρ := by
    have e : ∀ i, w i * nip (X i) (X i - Vx i) = w i * nip (X i) (E1 i) +
        (w i * nip (X i) ((Kx * Vx) i) - w i * nip (X i) (Vx i)) := by
      intro i; rw [hE1]; show _ = w i * nip (X i) (X i - (Kx * Vx) i) + _
      rw [nip_sub_right, nip_sub_right]; ring
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      hproj1, sub_self, add_zero]
    exact (hnipE _ _ hXm).trans hE1b
  have hC : ∀ j, ∑ i, w i * nip (Z j i) (Z j i - X i) ≤ ρ := by
    intro j
    have e : ∀ i, w i * nip (Z j i) (Z j i - X i) = w i * nip (Z j i) (E3 j i) +
        (w i * nip (Z j i) ((Kz j * X) i) - w i * nip (Z j i) (X i)) := by
      intro i; rw [hE3]; show _ = w i * nip (Z j i) (Z j i - (Kz j * X) i) + _
      rw [nip_sub_right, nip_sub_right]; ring
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      hproj3 j, sub_self, add_zero]
    exact (hnipE _ _ (hZm j)).trans (hE3b j)
  have hA1 : ∑ i, w i * nip (X i) (Y i - X i) ≤ 1 := by
    calc ∑ i, w i * nip (X i) (Y i - X i) ≤ ∑ i, w i * 1 :=
          Finset.sum_le_sum (fun i _ =>
            mul_le_mul_of_nonneg_left (nip_le_one _ _ (hXm i) (hYm i)) (hw0 i))
      _ = 1 := by simp only [mul_one]; exact hs1'
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = ∑ i, w i * ∑ j, nsq (Z j i - X i) := ⟨_, rfl⟩
  have hMQ : M * Q ≤ 1 + (1 + 2 * q * M) * ρ := by
    have hpt : ∀ i, M * (w i * ∑ j, nsq (Z j i - X i)) = w i * nip (X i) (Y i - X i) +
        (1 + q * M) * (w i * nip (X i) (X i - Vx i)) +
        M * ∑ j, w i * nip (Z j i) (Z j i - X i) := by
      intro i
      have := cc_point (X i) (Y i) (fun j => Z j i) lam M hlamq
      beta_reduce at this
      rw [← hVx i] at this
      rw [← Finset.mul_sum]
      linear_combination (w i) * this
    have hsumC : ∑ i, ∑ j, w i * nip (Z j i) (Z j i - X i) ≤ q * ρ := by
      rw [Finset.sum_comm]
      calc ∑ j, ∑ i, w i * nip (Z j i) (Z j i - X i) ≤ ∑ _j : Fin q, ρ :=
            Finset.sum_le_sum (fun j _ => hC j)
        _ = q * ρ := by simp
    have e2 : M * Q = ∑ i, w i * nip (X i) (Y i - X i) +
        (1 + q * M) * ∑ i, w i * nip (X i) (X i - Vx i) +
        M * ∑ i, ∑ j, w i * nip (Z j i) (Z j i - X i) := by
      rw [hQdef, Finset.mul_sum, Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have t1 := mul_le_mul_of_nonneg_left hB hqM.le
    have t2 := mul_le_mul_of_nonneg_left hsumC hM0.le
    rw [e2]
    nlinarith
  have hQ : Q ≤ M⁻¹ + (2 * q + 1) * ρ := by
    have h1 : M * Q ≤ M * (M⁻¹ + (2 * q + 1) * ρ) := by
      rw [mul_add, mul_inv_cancel₀ hM0.ne']
      have : 0 ≤ (M - 1) * ρ := mul_nonneg (by linarith) hρ0
      nlinarith
    exact le_of_mul_le_mul_left h1 hM0
  have hSnn : ∀ i, 0 ≤ ∑ j, nsq (Z j i - X i) :=
    fun i => Finset.sum_nonneg (fun j _ => nsq_nonneg _)
  have hTg : WN w (Gt - GG) ≤ 3 * q * Real.sqrt (M⁻¹ + (2 * q + 1) * ρ) := by
    have hJ := wsum_le_sqrt w (fun i => Real.sqrt (∑ j, nsq (Z j i - X i))) hw0 hs1'
    beta_reduce at hJ
    have e : ∀ i, w i * Real.sqrt (∑ j, nsq (Z j i - X i)) ^ 2 = w i * ∑ j, nsq (Z j i - X i) :=
      fun i => by rw [Real.sq_sqrt (hSnn i)]
    simp only [e, ← hQdef] at hJ
    calc WN w (Gt - GG) = ∑ i, w i * nnorm (Gt i - GG i) := rfl
      _ ≤ ∑ i, w i * (3 * q * Real.sqrt (∑ j, nsq (Z j i - X i))) :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h14' i) (hw0 i))
      _ = 3 * q * ∑ i, w i * Real.sqrt (∑ j, nsq (Z j i - X i)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
      _ ≤ 3 * q * Real.sqrt Q := mul_le_mul_of_nonneg_left hJ (by positivity)
      _ ≤ 3 * q * Real.sqrt (M⁻¹ + (2 * q + 1) * ρ) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hQ) (by positivity)
  have hc1 : (1 - lam) * (1 / (q:ℝ)) = lam * M := by
    rw [hlam]; field_simp; ring
  have hA : (1 - (1 - lam) • Pz) * X = X - (lam * M) • ∑ j, Kx * (Kz j * X) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hPzdef, Matrix.smul_mul, Matrix.sum_mul,
      smul_smul, hc1]
    simp only [Matrix.mul_assoc]
  have h1 : X = Kx * Vx + E1 := by rw [hE1]; abel
  have h2 : Y = Ky * Gt + E2 := by rw [hE2]; abel
  have h3 : ∀ j, Z j = Kz j * X + E3 j := by intro j; rw [hE3]; simp only; abel
  have hVxM : Vx = lam • (Y + M • ∑ j, Z j) := by
    funext i
    rw [hVx i, show (lam • (Y + M • ∑ j, Z j)) i = lam • (Y i + M • (∑ j, Z j) i) from rfl,
      msum_row]
  have hKV : Kx * Vx = lam • (Kx * (Ky * Gt)) + lam • (Kx * E2) +
      (lam * M) • ∑ j, Kx * (Kz j * X) + (lam * M) • ∑ j, Kx * E3 j := by
    rw [hVxM, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sum, h2]
    simp_rw [h3]
    simp only [Matrix.mul_add, Finset.sum_add_distrib, smul_add, smul_smul]
    abel
  have hXexp : X - (lam * M) • ∑ j, Kx * (Kz j * X) = lam • (Kx * (Ky * Gt)) + lam • (Kx * E2) +
      (lam * M) • ∑ j, Kx * E3 j + E1 := by
    calc X - (lam * M) • ∑ j, Kx * (Kz j * X) = Kx * Vx + E1 - (lam * M) • ∑ j, Kx * (Kz j * X) := by
          rw [← h1]
      _ = _ := by rw [hKV]; abel
  obtain ⟨Etot, hEtot⟩ : ∃ E, E = lam • (Kx * (Ky * (Gt - GG) + E2)) +
      (lam * M) • ∑ j, Kx * E3 j + E1 := ⟨_, rfl⟩
  have key : (1 - (1 - lam) • Pz) * X = lam • ((Kx * Ky) * GG) + Etot := by
    rw [hA, hXexp, hEtot]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc, smul_add, smul_sub]
    abel
  have hlamX : lam • X = lam • ((G * (Kx * Ky)) * GG) + G * Etot := by
    have h := congrArg (fun A => G * A) key
    try simp only at h
    rw [← Matrix.mul_assoc, hgA, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_add,
      Matrix.mul_smul] at h
    rw [Matrix.mul_assoc]; exact h
  have hXP : X - (G * (Kx * Ky)) * GG = (1 + q * M) • (G * Etot) := by
    have h3' : lam • (X - (G * (Kx * Ky)) * GG) = G * Etot := by rw [smul_sub, hlamX]; abel
    calc X - (G * (Kx * Ky)) * GG = lam⁻¹ • (lam • (X - (G * (Kx * Ky)) * GG)) := by
          rw [smul_smul, inv_mul_cancel₀ hlam0.ne', one_smul]
      _ = (1 + q * M) • (G * Etot) := by rw [h3', hlam, inv_inv]
  have hEtot_b : WN w Etot ≤ lam * (WN w (Gt - GG) + ρ) + lam * M * (q * ρ) + ρ := by
    rw [hEtot]
    have t1 := WN_add_le hw0 (lam • (Kx * (Ky * (Gt - GG) + E2)) + (lam * M) • ∑ j, Kx * E3 j) E1
    have t2 := WN_add_le hw0 (lam • (Kx * (Ky * (Gt - GG) + E2))) ((lam * M) • ∑ j, Kx * E3 j)
    rw [WN_smul, WN_smul, abs_of_pos hlam0, abs_of_pos (mul_pos hlam0 hM0)] at t2
    have t3 := WN_mul_le hKx.1 hKx.2 (Ky * (Gt - GG) + E2)
    have t4 := WN_add_le hw0 (Ky * (Gt - GG)) E2
    have t5 := WN_mul_le hKy.1 hKy.2 (Gt - GG)
    have t6 := WN_sum_le hw0 (fun j => Kx * E3 j)
    have t7 : ∑ j, WN w (Kx * E3 j) ≤ q * ρ := by
      calc ∑ j, WN w (Kx * E3 j) ≤ ∑ _j : Fin q, ρ :=
            Finset.sum_le_sum (fun j _ => (WN_mul_le hKx.1 hKx.2 _).trans (hE3b j))
        _ = q * ρ := by simp
    have t8 := mul_le_mul_of_nonneg_left (t3.trans (t4.trans (add_le_add t5 hE2b))) hlam0.le
    have t9 := mul_le_mul_of_nonneg_left (t6.trans t7) (mul_pos hlam0 hM0).le
    linarith
  calc WN w (X - (G * (Kx * Ky)) * GG) = (1 + q * M) * WN w (G * Etot) := by
        rw [hXP, WN_smul, abs_of_pos hqM]
    _ ≤ (1 + q * M) * WN w Etot :=
        mul_le_mul_of_nonneg_left (WN_mul_le hgst (hgstat w hPzs) _) hqM.le
    _ ≤ (1 + q * M) * (lam * (WN w (Gt - GG) + ρ) + lam * M * (q * ρ) + ρ) :=
        mul_le_mul_of_nonneg_left hEtot_b hqM.le
    _ = WN w (Gt - GG) + 2 * (1 + q * M) * ρ := by
        linear_combination (WN w (Gt - GG) + ρ + M * (q * ρ)) * hlamq
    _ ≤ 2 * (1 + q * M) * ρ + 3 * q * Real.sqrt (M⁻¹ + (2 * q + 1) * ρ) := by linarith
end CEFSD
namespace CEPolytopeHard.K44
open CEPolytopeHard
theorem jensen_fs {ι κ : Type} [Fintype ι] [Fintype κ] (g : (ι → ℝ) → ι → ℝ) (ε : ℝ)
    (Xp : κ → ι → ℝ) (hXp : ∀ i, Xp i ∈ Set.Icc (0 : ι → ℝ) 1)
    (hg : ∀ x ∈ Set.Icc (0 : ι → ℝ) 1, g x ∈ Set.Icc (0 : ι → ℝ) 1)
    (P : Matrix κ κ ℝ) (w : κ → ℝ) (hP : IsStochastic P) (hw : IsStationary P w)
    (hfix : ∑ i, w i * nnorm (Xp i - ∑ j, P i j • g (Xp j)) ≤ ε)
    (Q : (ι → ℝ) → ℝ) (hQ : ConvexOn ℝ (Set.Icc (0 : ι → ℝ) 1) Q)
    (hQL : ∀ x ∈ Set.Icc (0 : ι → ℝ) 1, ∀ y ∈ Set.Icc (0 : ι → ℝ) 1, |Q x - Q y| ≤ nnorm (x - y)) :
    ∑ i, w i * (Q (Xp i) - Q (g (Xp i))) ≤ ε := by
  obtain ⟨hP0, hP1⟩ := hP
  obtain ⟨hw0, _, hwst⟩ := hw
  have hfS : ∀ y, g (Xp y) ∈ Set.Icc (0 : ι → ℝ) 1 := fun y => hg _ (hXp y)
  have hmem : ∀ x, ∑ y, P x y • g (Xp y) ∈ Set.Icc (0 : ι → ℝ) 1 := fun x =>
    (convex_Icc _ _).sum_mem (fun y _ => hP0 x y) (hP1 x) (fun y _ => hfS y)
  have hst : ∑ x, w x * Q (g (Xp x)) = ∑ x, w x * ∑ y, P x y * Q (g (Xp y)) := by
    calc ∑ x, w x * Q (g (Xp x)) = ∑ y, (∑ x, w x * P x y) * Q (g (Xp y)) := by
          refine Finset.sum_congr rfl fun y _ => ?_; rw [hwst y]
      _ = _ := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hJ : ∀ x, Q (∑ y, P x y • g (Xp y)) ≤ ∑ y, P x y * Q (g (Xp y)) := by
    intro x
    have := hQ.map_sum_le (t := Finset.univ) (w := fun y => P x y) (p := fun y => g (Xp y))
      (fun y _ => hP0 x y) (hP1 x) (fun y _ => hfS y)
    simpa [smul_eq_mul] using this
  calc ∑ x, w x * (Q (Xp x) - Q (g (Xp x)))
      = ∑ x, w x * Q (Xp x) - ∑ x, w x * ∑ y, P x y * Q (g (Xp y)) := by
        rw [← hst, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
    _ ≤ ∑ x, w x * Q (Xp x) - ∑ x, w x * Q (∑ y, P x y • g (Xp y)) := by
        apply sub_le_sub_left
        exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hJ x) (hw0 x)
    _ = ∑ x, w x * (Q (Xp x) - Q (∑ y, P x y • g (Xp y))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
    _ ≤ ∑ x, w x * nnorm (Xp x - ∑ y, P x y • g (Xp y)) := by
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hw0 x)
        exact le_trans (le_abs_self _) (hQL _ (hXp x) _ (hmem x))
    _ ≤ ε := hfix
end CEPolytopeHard.K44
open CEPolytopeHard
theorem solution {ι : Type} [Fintype ι] [Nonempty ι] (m q : ℕ) (hq : 1 ≤ q) (M : ℝ) (hM : 1 ≤ M)
    (g : (ι → ℝ) → ι → ℝ) (hg : ∀ x ∈ Set.Icc (0 : ι → ℝ) 1, g x ∈ Set.Icc (0 : ι → ℝ) 1)
    (gt : (Fin q → ι → ℝ) → ι → ℝ)
    (hgt : ∀ z : Fin q → ι → ℝ, (∀ j, z j ∈ Set.Icc (0 : ι → ℝ) 1) → gt z ∈ Set.Icc (0 : ι → ℝ) 1)
    (h14 : ∀ (z : Fin q → ι → ℝ) (x : ι → ℝ), (∀ j, z j ∈ Set.Icc (0 : ι → ℝ) 1) →
      x ∈ Set.Icc (0 : ι → ℝ) 1 →
        nnorm (gt z - g x) ≤ 3 * q * Real.sqrt (∑ j, nnorm (z j - x) ^ 2))
    (ε : ℝ) (μ : (Role q → LStrat ι m) →₀ ℝ)
    (hμ : IsApproxCE (E := fun _ : Role q => LStrat ι m) (fun _ => LStratSet ι m)
      (gameUtility m q M gt) ε μ) :
    IsConvexEFP (Set.Icc (0 : ι → ℝ) 1) g
      (2 * (1 + q * M) * Real.sqrt (ε + (4 : ℝ) ^ (-((m : ℤ) + 1))) +
        3 * q * Real.sqrt (M⁻¹ + (2 * q + 1) * Real.sqrt (ε + (4 : ℝ) ^ (-((m : ℤ) + 1)))))
      (μ.mapDomain fun s => projX (s none)) := by
  obtain ⟨P, hP, hPs, hb⟩ := CEFSD.main_fs m q hq M hM g hg gt hgt h14 ε μ hμ
  set e := μ.support.equivFin.symm with he
  have hpm : ∀ s ∈ μ.support, projX (s none) ∈ Set.Icc (0 : ι → ℝ) 1 :=
    fun s hs => CEFSD.projX_mem _ (hμ.2.2.1 _ hs none)
  have hmapsum : ∀ h : (ι → ℝ) → ℝ,
      ∑ z ∈ (μ.mapDomain fun s => projX (s none)).support,
        (μ.mapDomain fun s => projX (s none)) z * h z =
      ∑ i, μ (e i).1 * h (projX ((e i).1 none)) := by
    intro h
    have := Finsupp.sum_mapDomain_index (f := fun s : Role q → LStrat ι m => projX (s none))
      (s := μ) (h := fun z w => w * h z) (fun z => zero_mul _) (fun z a b => add_mul a b (h z))
    unfold Finsupp.sum at this
    rw [this, ← Finset.sum_coe_sort μ.support]
    exact (Equiv.sum_comp e (fun x => μ x.1 * h (projX (x.1 none)))).symm
  refine ⟨fun z => ?_, ?_, ?_, ?_⟩
  · rw [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply]
    refine Finset.sum_nonneg fun s _ => ?_
    rw [Finsupp.single_apply]; split_ifs
    · exact hμ.1 s
    · exact le_rfl
  · rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    exact hμ.2.1
  · intro z hz
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hz)
    exact hpm s hs
  · intro Q hQ hQL
    rw [hmapsum (fun z => Q z - Q (g z))]
    exact K44.jensen_fs g _ (fun i => projX ((e i).1 none)) (fun i => hpm _ (e i).2) hg P _ hP hPs
      hb Q hQ hQL
