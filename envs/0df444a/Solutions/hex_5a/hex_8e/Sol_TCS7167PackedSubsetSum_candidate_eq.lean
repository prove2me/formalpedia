-- Prove2me | solution 1 for TCS7167PackedSubsetSum.candidate_eq
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T07:22:16.70447+00:00
-- url     : https://prove2.me/submissions/edc2a07e-8a4e-4a51-bc9a-42e8aa2e971a

import Definitions.hex_69.hex_11.Def_TCS7167_PlantedSubsetSum
import Mathlib.Algebra.BigOperators.Fin

open Atlas500.B TCS7167PackedSubsetSum

namespace TCS7167PackedSubsetSum.CandidateEq

theorem budget_level_le (N : ℕ) : budget (level N) ≤ N :=
  Nat.findGreatest_spec (P := fun k => budget k ≤ N) (Nat.zero_le N)
    (by simp [budget, items, width])

theorem finEquiv_val {N : ℕ} [NeZero N] (f : Fin N) :
    ZMod.finEquiv N f = ((f : ℕ) : ZMod N) := by
  cases N with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ N => exact (ZMod.natCast_zmod_val (n := N+1) f).symm

theorem finEquiv_symm_val {N : ℕ} [NeZero N] (t : ZMod N) :
    (((ZMod.finEquiv N).symm t : Fin N) : ℕ) = t.val := by
  cases N with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ N => rfl

theorem residueBits_apply (k : ℕ) (c : Cube (width k)) :
    residueBits k c = ((∑ j : Fin (width k), (c j).toNat * 2^(j:ℕ) : ℕ) : Residue k) := by
  simp only [residueBits, Equiv.trans_apply, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv,
    finEquiv_val, finFunctionFinEquiv_apply, Equiv.piCongrRight_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.map_apply]
  cases c j <;> rfl

theorem residueBits_symm_apply (k : ℕ) (t : Residue k) (j : Fin (width k)) :
    (residueBits k).symm t j = t.val.testBit j := by
  simp only [residueBits, Equiv.symm_trans_apply, RingEquiv.toEquiv_eq_coe,
    Equiv.piCongrRight_symm_apply, Equiv.symm_symm]
  have hv := finFunctionFinEquiv_symm_apply_val ((ZMod.finEquiv (2^(width k))).symm t) j
  rw [finEquiv_symm_val] at hv
  rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow] at *
  generalize hd : finFunctionFinEquiv.symm ((ZMod.finEquiv (2^(width k))).symm t) j = d at hv
  rw [Nat.shiftRight_eq_div_pow] at *
  have h2 : t.val / 2^(j:ℕ) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  fin_cases d <;> simp_all [finTwoEquiv]

theorem ofFn_split_symm {p q : ℕ} (x : Cube p) (y : Cube q) :
    List.ofFn ((split p q).symm (x, y)) = List.ofFn x ++ List.ofFn y := by
  rw [List.ofFn_add]
  congr 1 <;> congr 1 <;> funext i
  · simp only [split, Equiv.symm_trans_apply, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply,
      Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_symm_mk, Equiv.symm_symm, Equiv.refl_symm,
      Equiv.coe_refl, Function.comp_apply, id]
    exact congrArg (Sum.elim x y) (finSumFinEquiv_symm_apply_castAdd i)
  · simp [split, Equiv.arrowCongr_apply, Equiv.sumArrowEquivProdArrow]

theorem getD_eq_get (w : Word) (i : ℕ) (h : i < w.length) :
    w.getD i false = w.get ⟨i, h⟩ := by
  simp [List.getD_eq_getElem?_getD, h]

theorem item_lt (N : ℕ) (i : ℕ) (hi : i < items (level N) * width (level N)) :
    items (level N) + i < N := by
  have := budget_level_le N
  unfold budget at this
  omega

theorem plant_lt (N : ℕ) (i : ℕ) (hi : i < items (level N)) : i < N := by
  have := budget_level_le N
  unfold budget at this
  omega

theorem layout_fst (N : ℕ) (u : Cube N) :
    (layout N u).1 =
      (weightBits (level N)
          (fun i : Fin (items (level N) * width (level N)) =>
            u ⟨items (level N) + i, item_lt N i i.isLt⟩),
       fun i : Fin (items (level N)) => u ⟨i, plant_lt N i i.isLt⟩) := rfl

theorem publicBits_symm (k : ℕ) (a : Weights k) (t : Residue k) :
    (publicBits k).symm (a, t) = (split _ _).symm ((weightBits k).symm a, (residueBits k).symm t) :=
  rfl

end TCS7167PackedSubsetSum.CandidateEq

open TCS7167PackedSubsetSum.CandidateEq in
theorem solution (w : Word) :
    candidate w =
      let n := items (level w.length)
      let m := width (level w.length)
      let T := ∑ i ∈ Finset.range n, (w.getD i false).toNat *
        ∑ j ∈ Finset.range m, (w.getD (n + m*i + j) false).toNat * 2^j
      List.replicate w.length true ++
        false :: ((w.drop n).take (n*m) ++ List.ofFn (fun j : Fin m => T.testBit j)) := by
  dsimp only
  let g : Cube (items (level w.length) * width (level w.length)) :=
    fun i => w.get ⟨items (level w.length) + i, item_lt _ i i.isLt⟩
  let x : Plant (level w.length) := fun i => w.get ⟨i, plant_lt _ i i.isLt⟩
  have hcand : candidate w =
      output w.length (weightBits _ g) (value (weightBits _ g) x) := by
    unfold candidate
    rw [layout_fst]
  have hw (i : Fin (items (level w.length))) :
      ((∑ j ∈ Finset.range (width (level w.length)),
          (w.getD (items (level w.length) + width (level w.length) * i + j) false).toNat * 2^j
          : ℕ) : Residue (level w.length)) = weightBits _ g i := by
    have ha : weightBits _ g i =
        residueBits _ (fun j => g (finProdFinEquiv (i, j))) := rfl
    rw [ha, residueBits_apply, Finset.sum_range]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : items (level w.length) + width (level w.length) * (i:ℕ) + (j:ℕ) < w.length := by
      have := item_lt w.length ((width (level w.length)) * i + j) (by
        have := i.isLt; have := j.isLt
        calc (width (level w.length)) * (i:ℕ) + j
            < (width (level w.length)) * i + width (level w.length) := by omega
          _ = width (level w.length) * (i + 1) := by ring
          _ ≤ width (level w.length) * items (level w.length) :=
            Nat.mul_le_mul_left _ (by omega)
          _ = items (level w.length) * width (level w.length) := by ring)
      simpa [add_assoc] using this
    rw [getD_eq_get w _ hj]
    congr 3
    apply Fin.ext
    simp [finProdFinEquiv_apply_val]
    ring
  have hT : ((∑ i ∈ Finset.range (items (level w.length)), (w.getD i false).toNat *
      ∑ j ∈ Finset.range (width (level w.length)),
        (w.getD (items (level w.length) + width (level w.length) * i + j) false).toNat * 2^j
        : ℕ) : Residue (level w.length)) = value (weightBits _ g) x := by
    unfold value
    rw [Finset.sum_range, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.cast_mul, hw i, getD_eq_get w i (plant_lt _ i i.isLt)]
    rcases Bool.eq_false_or_eq_true (w.get ⟨i, plant_lt _ i i.isLt⟩) with hx | hx <;>
      · simp only [List.get_eq_getElem] at hx
        simp [x, hx]
  rw [hcand]
  unfold output tag
  rw [publicBits_symm, Equiv.symm_apply_apply, ofFn_split_symm]
  congr 3
  · -- weight bits are copied
    apply List.ext_getElem (by
      have := budget_level_le w.length
      simp only [List.length_ofFn, List.length_take, List.length_drop]
      unfold budget at *; omega)
    intro i h₁ h₂
    simp [g]
  · -- target bits
    congr 1
    funext j
    rw [residueBits_symm_apply, ← hT, ZMod.val_natCast, Nat.testBit_mod_two_pow]
    simp [j.isLt]
