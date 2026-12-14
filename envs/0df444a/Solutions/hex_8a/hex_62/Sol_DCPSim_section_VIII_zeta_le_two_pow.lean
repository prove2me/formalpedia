-- Prove2me | solution 1 for DCPSim.section_VIII_zeta_le_two_pow
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:10:47.824012+00:00
-- url     : https://prove2.me/submissions/e2bc72f0-d8f0-4f64-b027-c990e8009960

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_ab.hex_c4.Def_DCPSim_Stab
import Definitions.hex_a5.hex_cc.Def_DCPSim_Circuit

open DCPSim

namespace P2M_8a62dae2

open scoped Classical

lemma omega8_pow_four : ω8 ^ 4 = -1 := by
  unfold ω8
  rw [← Complex.exp_nat_mul]
  have : ((4 : ℕ) : ℂ) * (↑Real.pi / 4 * Complex.I) = ↑Real.pi * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_pi_mul_I]

lemma omega8_pow_eight : ω8 ^ 8 = 1 := by
  rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, omega8_pow_four]
  norm_num

lemma Sq_pow_four {n : ℕ} (j : Fin n) : Sq j ^ 4 = 1 := by
  unfold Sq
  rw [Matrix.diagonal_pow, ← Matrix.diagonal_one]
  congr 1
  funext y
  simp only [Pi.pow_apply, Pi.one_apply]
  split_ifs
  · rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
  · simp

lemma w_pow_eight {n : ℕ} : (ω8 • (1 : Mat n)) ^ 8 = 1 := by
  rw [smul_pow, omega8_pow_eight, one_pow, one_smul]

noncomputable def sUnit {n : ℕ} (j : Fin n) : (Mat n)ˣ :=
  Units.ofPowEqOne (Sq j) 4 (Sq_pow_four j) (by norm_num)

noncomputable def wUnit (n : ℕ) : (Mat n)ˣ :=
  Units.ofPowEqOne (ω8 • (1 : Mat n)) 8 w_pow_eight (by norm_num)

lemma sUnit_mem {n : ℕ} (j : Fin n) : sUnit j ∈ DCPGroup n := by
  apply Subgroup.subset_closure
  show ((sUnit j : (Mat n)ˣ) : Mat n) ∈ dcpGens n
  simp only [sUnit, Units.val_ofPowEqOne]
  exact Or.inr (Or.inr (Or.inl ⟨j, rfl⟩))

lemma wUnit_mem (n : ℕ) : wUnit n ∈ DCPGroup n := by
  apply Subgroup.subset_closure
  show ((wUnit n : (Mat n)ˣ) : Mat n) ∈ dcpGens n
  simp only [wUnit, Units.val_ofPowEqOne]
  exact Or.inl rfl

lemma Sq_sq {n : ℕ} (j : Fin n) :
    Sq j ^ 2 = Matrix.diagonal fun y : Bits n => if y j = 1 then (-1 : ℂ) else 1 := by
  unfold Sq
  rw [Matrix.diagonal_pow]
  congr 1
  funext y
  simp only [Pi.pow_apply]
  split_ifs
  · exact Complex.I_sq
  · simp

/-- A DCP group element diagonal with entry `1` where `y j = x j` and `-1` elsewhere. -/
lemma exists_flip {n : ℕ} (x : Bits n) (j : Fin n) :
    ∃ g ∈ DCPGroup n, (g : Mat n) =
      Matrix.diagonal fun y : Bits n => if y j = x j then (1 : ℂ) else -1 := by
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h01 (x j) with h | h
  · refine ⟨sUnit j ^ 2, pow_mem (sUnit_mem j) 2, ?_⟩
    rw [Units.val_pow_eq_pow_val, sUnit, Units.val_ofPowEqOne, Sq_sq, h]
    congr 1
    funext y
    rcases h01 (y j) with h' | h' <;> simp [h']
  · refine ⟨wUnit n ^ 4 * sUnit j ^ 2,
      mul_mem (pow_mem (wUnit_mem n) 4) (pow_mem (sUnit_mem j) 2), ?_⟩
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, sUnit, wUnit,
      Units.val_ofPowEqOne, Units.val_ofPowEqOne, Sq_sq, h, smul_pow, omega8_pow_four, one_pow,
      neg_smul, one_smul, neg_one_mul, Matrix.diagonal_neg]
    congr 1
    funext y
    rcases h01 (y j) with h' | h' <;> simp [h']

lemma ket_ne_zero {n : ℕ} (x : Bits n) : ket x ≠ 0 := by
  intro h
  have := congrFun h x
  simp [ket] at this

lemma ket_isDCP {n : ℕ} (x : Bits n) : IsDCPState (ket x) := by
  refine ⟨?_, ?_⟩
  · unfold IsUnitVec vnorm
    rw [Finset.sum_eq_single x]
    · simp [ket]
    · intro y _ hy
      simp [ket, Pi.single_apply, hy]
    · intro h; exact absurd (Finset.mem_univ x) h
  · have hfix : FixG (Dstab (ket x)) = Submodule.span ℂ {ket x} := by
      apply le_antisymm
      · intro v hv
        rw [Submodule.mem_span_singleton]
        refine ⟨v x, ?_⟩
        funext y
        by_cases hy : y = x
        · subst hy; simp [ket]
        · have : ∃ j, y j ≠ x j := by
            by_contra hc
            push Not at hc
            exact hy (funext hc)
          obtain ⟨j, hj⟩ := this
          obtain ⟨g, hg, hgd⟩ := exists_flip x j
          have hgx : g ∈ Dstab (ket x) := by
            refine Subgroup.mem_inf.mpr ⟨hg, ?_⟩
            intro w hw
            rw [Set.mem_singleton_iff] at hw
            subst hw
            rw [hgd]
            funext z
            rw [Matrix.mulVec_diagonal]
            by_cases hz : z = x
            · subst hz; simp
            · simp [ket, Pi.single_apply, hz]
          have hv' := hv (g : Mat n) ⟨g, hgx, rfl⟩
          have hvy := congrFun hv' y
          rw [hgd, Matrix.mulVec_diagonal, if_neg hj] at hvy
          have : v y = 0 := by
            have h2 : (2 : ℂ) * v y = 0 := by linear_combination -hvy
            simpa using h2
          simp [ket, Pi.single_apply, hy, this]
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        intro U hU
        obtain ⟨g, hg, rfl⟩ := hU
        exact (Subgroup.mem_inf.mp hg).2 (ket x) rfl
    rw [hfix, finrank_span_singleton (ket_ne_zero x)]

lemma rank_le_card {n : ℕ} (ψ : Bits n → ℂ) :
    dcpRank ψ ≤ (Finset.univ.filter fun x => ψ x ≠ 0).card := by
  set S := Finset.univ.filter fun x => ψ x ≠ 0 with hS
  apply Nat.sInf_le
  let e : Fin S.card ≃ S := S.equivFin.symm
  refine ⟨fun j => ψ (e j), fun j => ket (e j), fun j => ket_isDCP _, ?_⟩
  funext y
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, ket, Pi.single_apply, mul_ite, mul_one, mul_zero]
  rw [Equiv.sum_comp e (fun s : S => if y = (s : Bits n) then ψ s else 0)]
  rw [Finset.sum_coe_sort S (fun s => if y = s then ψ s else 0)]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [hS, Finset.mem_filter] at h
    push Not at h
    exact h (Finset.mem_univ y)

lemma supp_mulVec {n : ℕ} (M : Mat n) (ψ : Bits n → ℂ) (F : Bits n → Finset (Bits n)) (k : ℕ)
    (hF : ∀ y x, M y x ≠ 0 → y ∈ F x) (hk : ∀ x, (F x).card ≤ k) :
    (Finset.univ.filter fun y => (M.mulVec ψ) y ≠ 0).card ≤
      k * (Finset.univ.filter fun x => ψ x ≠ 0).card := by
  calc _ ≤ ((Finset.univ.filter fun x => ψ x ≠ 0).biUnion F).card := by
        apply Finset.card_le_card
        intro y hy
        rw [Finset.mem_filter] at hy
        have hy2 : ∑ x, M y x * ψ x ≠ 0 := hy.2
        obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy2
        rw [Finset.mem_biUnion]
        refine ⟨x, ?_, hF y x (left_ne_zero_of_mul hx)⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ x, right_ne_zero_of_mul hx⟩
    _ ≤ ∑ x ∈ (Finset.univ.filter fun x => ψ x ≠ 0), (F x).card := Finset.card_biUnion_le
    _ ≤ ∑ x ∈ (Finset.univ.filter fun x => ψ x ≠ 0), k := Finset.sum_le_sum (fun x _ => hk x)
    _ = k * (Finset.univ.filter fun x => ψ x ≠ 0).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

lemma gate_supp {n : ℕ} (g : CTHGate n) (ψ : Bits n → ℂ) :
    (Finset.univ.filter fun y => (g.mat.mulVec ψ) y ≠ 0).card ≤
      (if g.isH then 2 else 1) * (Finset.univ.filter fun x => ψ x ≠ 0).card := by
  cases g with
  | cnot c t h =>
    apply supp_mulVec _ _ (fun x => {x + Pi.single t (x c)}) 1
    · intro y x hyx
      simp only [CTHGate.mat, CNOT, Matrix.of_apply] at hyx
      rw [Finset.mem_singleton]
      by_contra hc
      exact hyx (if_neg hc)
    · intro x; simp
  | T j =>
    apply supp_mulVec _ _ (fun x => {x}) 1
    · intro y x hyx
      simp only [CTHGate.mat, Tq] at hyx
      rw [Finset.mem_singleton]
      by_contra hc
      exact hyx (Matrix.diagonal_apply_ne _ hc)
    · intro x; simp
  | H j =>
    apply supp_mulVec _ _ (fun x => {Function.update x j 0, Function.update x j 1}) 2
    · intro y x hyx
      simp only [CTHGate.mat, Hq, Matrix.of_apply] at hyx
      have hagree : ∀ i, i ≠ j → y i = x i := by
        by_contra hc
        exact hyx (if_neg hc)
      have hy : y = Function.update x j (y j) := by
        funext i
        by_cases hi : i = j
        · subst hi; simp
        · rw [Function.update_of_ne hi]; exact hagree i hi
      have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases h01 (y j) with h | h
      · left; rw [hy, h]
      · right; rw [hy, h]
    · intro x; exact Finset.card_le_two

lemma circ_supp {n : ℕ} (gs : List (CTHGate n)) : ∀ ψ : Bits n → ℂ,
    (Finset.univ.filter fun y => ((circuitMat CTHGate.mat gs).mulVec ψ) y ≠ 0).card ≤
      2 ^ cthHadamards gs * (Finset.univ.filter fun x => ψ x ≠ 0).card := by
  induction gs with
  | nil =>
    intro ψ
    simp [circuitMat, cthHadamards]
  | cons g gs ih =>
    intro ψ
    have hc : circuitMat CTHGate.mat (g :: gs) = circuitMat CTHGate.mat gs * g.mat := by
      simp [circuitMat, List.reverse_cons, List.prod_append]
    have hh : cthHadamards (g :: gs) = (if g.isH then 1 else 0) + cthHadamards gs := by
      unfold cthHadamards
      rw [List.filter_cons]
      split_ifs <;> simp [add_comm]
    rw [hc, ← Matrix.mulVec_mulVec]
    calc _ ≤ 2 ^ cthHadamards gs *
          (Finset.univ.filter fun y => (g.mat.mulVec ψ) y ≠ 0).card := ih _
      _ ≤ 2 ^ cthHadamards gs *
          ((if g.isH then 2 else 1) * (Finset.univ.filter fun x => ψ x ≠ 0).card) :=
          Nat.mul_le_mul_left _ (gate_supp g ψ)
      _ = 2 ^ cthHadamards (g :: gs) * (Finset.univ.filter fun x => ψ x ≠ 0).card := by
          rw [hh]
          split_ifs <;> ring

lemma card_supp_ket {n : ℕ} (x : Bits n) :
    (Finset.univ.filter fun y => ket x y ≠ 0).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨x, ?_⟩
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  by_cases hy : y = x
  · subst hy; simp [ket]
  · simp [ket, hy]

theorem main {n : ℕ} (gs : List (CTHGate n)) :
    dcpRank ((circuitMat CTHGate.mat gs).mulVec (ket (0 : Bits n))) ≤ 2 ^ cthHadamards gs := by
  refine le_trans (rank_le_card _) (le_trans (circ_supp gs _) ?_)
  rw [card_supp_ket, mul_one]

end P2M_8a62dae2

theorem solution {n : ℕ} (gs : List (CTHGate n)) :
    dcpRank ((circuitMat CTHGate.mat gs).mulVec (ket (0 : Bits n))) ≤ 2 ^ cthHadamards gs :=
  P2M_8a62dae2.main gs
