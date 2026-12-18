-- Prove2me | solution 1 for SharpQCap.proposition_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:11:29.348218+00:00
-- url     : https://prove2.me/submissions/5dd7078e-65cc-4ddb-9511-fa2b3a9c2248

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_90.hex_ff.Def_SharpQCap_Channels
import Definitions.hex_74.hex_86.Def_SharpQCap_Codes

open Matrix Filter
open scoped Kronecker

namespace SharpQCap
namespace P7
open WildeQIT

lemma rev3 {α β γ M : Type*} [AddCommMonoid M] [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → M) : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ a, ∑ c, f a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, f a b c := Finset.sum_congr rfl (fun b _ => Finset.sum_comm)
    _ = ∑ c, ∑ b, ∑ a, f a b c := Finset.sum_comm

lemma swap22 {α β γ δ M : Type*} [AddCommMonoid M] [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun a _ => Finset.sum_comm))
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl (fun c _ => Finset.sum_comm)

section General

variable {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]

/-- transition coefficients `N(|x⟩⟨x'|)_{y y'}` of a Kraus channel -/
def T (N : QChannel A' B) (y y' : B) (x x' : A') : ℂ := ∑ i, N.K i y x * star (N.K i y' x')

lemma apply_entry (N : QChannel A' B) (X : Matrix A' A' ℂ) (y y' : B) :
    N.apply X y y' = ∑ x, ∑ x', T N y y' x x' * X x x' := by
  simp only [QChannel.apply, T, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
    Finset.sum_mul]
  rw [rev3]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ =>
    Finset.sum_congr rfl (fun i _ => ?_)))
  ring

lemma T_single (N : QChannel A' B) (y y' : B) (x x' : A') :
    N.apply (Matrix.single x x' 1) y y' = T N y y' x x' := by
  rw [apply_entry]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single x']
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    simp [Ne.symm ha]
  · simp

lemma kron_one_mul_apply {R Y Xs C : Type} [Fintype R] [DecidableEq R] [Fintype Xs]
    (P : Matrix Y Xs ℂ) (X : Matrix (R × Xs) C ℂ) (r : R) (y : Y) (c : C) :
    ((1 : Matrix R R ℂ) ⊗ₖ P * X) (r, y) c = ∑ x, P y x * X (r, x) c := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
  · simp [kroneckerMap_apply, Matrix.one_apply]
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro x _
    simp [kroneckerMap_apply, Matrix.one_apply, Ne.symm hb]
  · simp

lemma mul_kron_one_conj_apply {R Y Xs C : Type} [Fintype R] [DecidableEq R] [Fintype Xs]
    (Z : Matrix C (R × Xs) ℂ) (P : Matrix Y Xs ℂ) (c : C) (r' : R) (y' : Y) :
    (Z * ((1 : Matrix R R ℂ) ⊗ₖ P)ᴴ) c (r', y') = ∑ x', Z c (r', x') * star (P y' x') := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r']
  · simp [kroneckerMap_apply, Matrix.one_apply, conjTranspose_apply]
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro x _
    simp [kroneckerMap_apply, conjTranspose_apply, Ne.symm hb]
  · simp

/-- the entries of `(id_R ⊗ N^{⊗n})(X)` only depend on the transition coefficients -/
lemma refPow_entry (N : QChannel A' B) (n : ℕ) (R : Type) [Fintype R] [DecidableEq R]
    (X : Matrix (R × (Fin n → A')) (R × (Fin n → A')) ℂ) (r r' : R) (y y' : Fin n → B) :
    refPowApply N n R X (r, y) (r', y') =
      ∑ x, ∑ x', (∏ j, T N (y j) (y' j) (x j) (x' j)) * X (r, x) (r', x') := by
  have hprod : ∀ x x' : Fin n → A', ∏ j, T N (y j) (y' j) (x j) (x' j) =
      ∑ k : Fin n → N.ι, powKraus N n k y x * star (powKraus N n k y' x') := by
    intro x x'
    simp only [T]
    rw [Fintype.prod_sum (fun j (i : N.ι) => N.K i (y j) (x j) * star (N.K i (y' j) (x' j)))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [powKraus, Matrix.of_apply, star_prod, Finset.prod_mul_distrib]
  simp only [refPowApply, Matrix.sum_apply, mul_kron_one_conj_apply, kron_one_mul_apply,
    hprod, Finset.sum_mul]
  rw [rev3]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ =>
    Finset.sum_congr rfl (fun k _ => ?_)))
  ring

end General

section Comp

variable {A' Bh B : Type} [Fintype A'] [DecidableEq A'] [Fintype Bh] [DecidableEq Bh]
  [Fintype B] [DecidableEq B]

lemma T_comp (Nh : QChannel A' Bh) (R : QChannel Bh B) (N : QChannel A' B)
    (hN : ∀ X : Matrix A' A' ℂ, N.apply X = R.apply (Nh.apply X)) (y y' : B) (x x' : A') :
    T N y y' x x' = ∑ a, ∑ b, T R y y' a b * T Nh a b x x' := by
  rw [← T_single, hN, apply_entry]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [T_single]

/-- `N^{⊗n} = R^{⊗n} ∘ N̂^{⊗n}`, with an untouched reference system -/
lemma refPow_comp (Nh : QChannel A' Bh) (R : QChannel Bh B) (N : QChannel A' B)
    (hN : ∀ X : Matrix A' A' ℂ, N.apply X = R.apply (Nh.apply X)) (n : ℕ)
    (Rf : Type) [Fintype Rf] [DecidableEq Rf]
    (X : Matrix (Rf × (Fin n → A')) (Rf × (Fin n → A')) ℂ) :
    refPowApply N n Rf X = refPowApply R n Rf (refPowApply Nh n Rf X) := by
  ext ⟨r, y⟩ ⟨r', y'⟩
  rw [refPow_entry, refPow_entry]
  simp only [refPow_entry, Finset.mul_sum]
  have key : ∀ x x' : Fin n → A',
      ∑ z : Fin n → Bh, ∑ z' : Fin n → Bh,
        (∏ j, T R (y j) (y' j) (z j) (z' j)) * (∏ j, T Nh (z j) (z' j) (x j) (x' j)) =
        ∏ j, T N (y j) (y' j) (x j) (x' j) := by
    intro x x'
    simp only [T_comp Nh R N hN]
    rw [Fintype.prod_sum (fun j (a : Bh) => ∑ b, T R (y j) (y' j) a b * T Nh a b (x j) (x' j))]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [Fintype.prod_sum (fun j (b : Bh) =>
      T R (y j) (y' j) (z j) b * T Nh (z j) b (x j) (x' j))]
    refine Finset.sum_congr rfl (fun z' _ => ?_)
    rw [Finset.prod_mul_distrib]
  rw [swap22]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => ?_))
  rw [← key x x', Finset.sum_mul]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun z' _ => ?_)
  ring

lemma powKraus_complete (R : QChannel Bh B) (n : ℕ) :
    ∑ k : Fin n → R.ι, (powKraus R n k)ᴴ * powKraus R n k = 1 := by
  ext x x'
  have h1 : ∀ a a' : Bh, ∑ i, ∑ b, star (R.K i b a) * R.K i b a' =
      (1 : Matrix Bh Bh ℂ) a a' := by
    intro a a'
    rw [← R.complete]
    simp [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply]
  have h2 : ∑ k : Fin n → R.ι, ((powKraus R n k)ᴴ * powKraus R n k) x x' =
      ∏ j, ∑ i, ∑ b, star (R.K i b (x j)) * R.K i b (x' j) := by
    rw [Fintype.prod_sum (fun j (i : R.ι) => ∑ b, star (R.K i b (x j)) * R.K i b (x' j))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [Matrix.mul_apply, conjTranspose_apply, powKraus, Matrix.of_apply, star_prod]
    rw [Fintype.prod_sum (fun j (b : B) => star (R.K (k j) b (x j)) * R.K (k j) b (x' j))]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.prod_mul_distrib]
  rw [Matrix.sum_apply, h2]
  simp only [h1, Matrix.one_apply]
  by_cases hxx : x = x'
  · subst hxx
    simp
  · rw [if_neg hxx]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hxx
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

/-- the decoder `D ∘ R^{⊗n}` as a Kraus channel -/
noncomputable def compD {M n : ℕ} (D : QChannel (Fin n → B) (Fin M)) (R : QChannel Bh B) :
    QChannel (Fin n → Bh) (Fin M) where
  ι := D.ι × (Fin n → R.ι)
  K p := D.K p.1 * powKraus R n p.2
  complete := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have h : ∀ k : Fin n → R.ι, ∑ d, (D.K d * powKraus R n k)ᴴ * (D.K d * powKraus R n k) =
        (powKraus R n k)ᴴ * powKraus R n k := by
      intro k
      calc ∑ d, (D.K d * powKraus R n k)ᴴ * (D.K d * powKraus R n k)
          = (powKraus R n k)ᴴ * (∑ d, (D.K d)ᴴ * D.K d) * powKraus R n k := by
            rw [Matrix.mul_sum, Matrix.sum_mul]
            refine Finset.sum_congr rfl (fun d _ => ?_)
            rw [conjTranspose_mul]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [D.complete, Matrix.mul_one]
    simp only [h]
    exact powKraus_complete R n

lemma refApply_comp {M n : ℕ} (D : QChannel (Fin n → B) (Fin M)) (R : QChannel Bh B)
    (Rf : Type) [Fintype Rf] [DecidableEq Rf]
    (Y : Matrix (Rf × (Fin n → Bh)) (Rf × (Fin n → Bh)) ℂ) :
    refApply (compD D R) Rf Y = refApply D Rf (refPowApply R n Rf Y) := by
  simp only [refApply, refPowApply]
  show ∑ p : D.ι × (Fin n → R.ι), ((1 : Matrix Rf Rf ℂ) ⊗ₖ (D.K p.1 * powKraus R n p.2)) * Y *
      ((1 : Matrix Rf Rf ℂ) ⊗ₖ (D.K p.1 * powKraus R n p.2))ᴴ = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have h1 : (1 : Matrix Rf Rf ℂ) ⊗ₖ (D.K d * powKraus R n k) =
      ((1 : Matrix Rf Rf ℂ) ⊗ₖ D.K d) * ((1 : Matrix Rf Rf ℂ) ⊗ₖ powKraus R n k) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  rw [h1, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

lemma fid_comp {M n : ℕ} (Nh : QChannel A' Bh) (R : QChannel Bh B) (N : QChannel A' B)
    (hN : ∀ X : Matrix A' A' ℂ, N.apply X = R.apply (Nh.apply X))
    (ρ : Matrix (Fin M × (Fin n → A')) (Fin M × (Fin n → A')) ℂ)
    (D : QChannel (Fin n → B) (Fin M)) :
    schemeFidelity Nh n M ρ (compD D R) = schemeFidelity N n M ρ D := by
  simp only [schemeFidelity]
  rw [refApply_comp, ← refPow_comp Nh R N hN]

theorem main (Nh : QChannel A' Bh) (R : QChannel Bh B) (N : QChannel A' B)
    (hN : ∀ X : Matrix A' A' ℂ, N.apply X = R.apply (Nh.apply X)) :
    (∀ r : ℝ, IsExpSCRate Nh r → IsExpSCRate N r) ∧ Qexp N ≤ Qexp Nh := by
  have hrate : ∀ r : ℝ, IsExpSCRate Nh r → IsExpSCRate N r := by
    intro r hr r' hr'
    obtain ⟨γ, hγ, hcodes⟩ := hr r' hr'
    refine ⟨γ, hγ, fun c hc => ?_⟩
    let c' : CodeSeq Nh := ⟨c.M, fun n => ⟨(c.code n).E, compD (c.code n).D R⟩⟩
    have hrate' : c'.liminfRate = c.liminfRate := rfl
    have hfid : ∀ n, c'.fidelity n = c.fidelity n := by
      intro n
      exact fid_comp Nh R N hN _ _
    have h := hcodes c' (by rw [hrate']; exact hc)
    filter_upwards [h] with n hn
    rw [← hfid n]
    exact hn
  refine ⟨hrate, ?_⟩
  apply sInf_le_sInf
  rintro x ⟨r, hr, rfl⟩
  exact ⟨r, hrate r hr, rfl⟩

end Comp

end P7
end SharpQCap

open SharpQCap
open WildeQIT

theorem solution {A' Bh B : Type} [Fintype A'] [DecidableEq A'] [Fintype Bh]
    [DecidableEq Bh] [Fintype B] [DecidableEq B]
    (Nh : QChannel A' Bh) (R : QChannel Bh B) (N : QChannel A' B)
    (hN : ∀ X : Matrix A' A' ℂ, N.apply X = R.apply (Nh.apply X)) :
    (∀ r : ℝ, IsExpSCRate Nh r → IsExpSCRate N r) ∧ Qexp N ≤ Qexp Nh :=
  P7.main Nh R N hN
