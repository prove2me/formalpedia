-- Prove2me | solution 1 for PPSLattice.homEvalNand_valid
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T21:24:48.00363+00:00
-- url     : https://prove2.me/submissions/da2b8088-03ba-4fc9-8036-dda15e4e8ade

import Mathlib
import Definitions.hex_c9.hex_42.Def_PPSLattice_HomEvalNand
import Definitions.hex_79.hex_94.Def_PPSLattice_HomEval_Valid

set_option autoImplicit false

namespace PPSLattice

open HomEvalNand
open scoped BigOperators

private theorem sum_binary_digits (v k : ℕ) (hv : v < 2 ^ k) :
    (∑ t ∈ Finset.range k, if v.testBit t then 2 ^ t else 0) = v := by
  have hfilter : (Finset.range k).filter (fun t => v.testBit t) = v.bitIndices.toFinset := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, Nat.mem_bitIndices]
    refine ⟨And.right, fun ht => ⟨?_, ht⟩⟩
    by_contra h
    have hvt : v < 2 ^ t := lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.testBit_eq_false_of_lt hvt] at ht
  rw [← Finset.sum_filter, hfilter, List.sum_toFinset _ v.bitIndices_nodup]
  exact v.sum_map_two_pow_bitIndices

/-- The published binary digit decomposition is a right inverse to left multiplication
by the gadget matrix, including when its binary blocks are padded with extra columns. -/
private theorem gadget_mul_gadgetInv {q n m c : ℕ} [NeZero q]
    (hq : 1 < q) (hm : n * Nat.clog 2 q ≤ m)
    (P : Matrix (Fin n) (Fin c) (ZMod q)) :
    gadget q n m * gadgetInv q n m P = P := by
  classical
  let k := Nat.clog 2 q
  have hk : 0 < k := by
    by_contra h
    have he : k = 0 := by omega
    have hqk : q ≤ 2 ^ k := Nat.le_pow_clog (by decide) q
    simp [he] at hqk
    omega
  ext i j
  rw [Matrix.mul_apply]
  let sameRow (r : Fin m) : Prop := r.val < k * n ∧ r.val / k = i.val
  let digitColumn (t : Fin k) : Fin m := ⟨k * i.val + t.val, by
    have hstep := Nat.mul_le_mul_left k i.isLt
    rw [Nat.mul_succ] at hstep
    have hb : k * n ≤ m := by simpa [k, Nat.mul_comm] using hm
    omega⟩
  have hcolumnBound (t : Fin k) : (digitColumn t).val < k * n := by
    change k * i.val + t.val < k * n
    have hstep := Nat.mul_le_mul_left k i.isLt
    rw [Nat.mul_succ] at hstep
    omega
  have hcolumnDiv (t : Fin k) : (digitColumn t).val / k = i.val := by
    simp [digitColumn, Nat.mul_add_div hk, Nat.div_eq_of_lt t.isLt]
  have hcolumnMod (t : Fin k) : (digitColumn t).val % k = t.val := by
    simp [digitColumn, Nat.mod_eq_of_lt t.isLt]
  calc
    (∑ r : Fin m, gadget q n m i r * gadgetInv q n m P r j) =
        ∑ r ∈ Finset.univ.filter sameRow, gadget q n m i r * gadgetInv q n m P r j := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro r _ hr
      have hnr : ¬ sameRow r := by simpa using hr
      have hg : gadget q n m i r = 0 := by
        change (if sameRow r then (2 : ZMod q) ^ (r.val % k) else 0) = 0
        exact if_neg hnr
      rw [hg, zero_mul]
    _ = ∑ t : Fin k, if (P i j).val.testBit t.val then (2 : ZMod q) ^ t.val else 0 := by
      apply Finset.sum_bij'
        (fun r _ => (⟨r.val % k, Nat.mod_lt _ hk⟩ : Fin k)) (fun t _ => digitColumn t)
      · simp
      · intro t _
        simp [sameRow, hcolumnBound t, hcolumnDiv t]
      · intro r hr
        have hh : r.val / k = i.val := (Finset.mem_filter.mp hr).2.2
        apply Fin.ext
        change k * i.val + r.val % k = r.val
        rw [← hh]
        exact Nat.div_add_mod _ _
      · intro t _
        apply Fin.ext
        exact hcolumnMod t
      · intro r hr
        have hh := (Finset.mem_filter.mp hr).2
        have hi : (⟨r.val / k, Nat.div_lt_of_lt_mul hh.1⟩ : Fin n) = i := Fin.ext hh.2
        change
          (if r.val < k * n ∧ r.val / k = i.val then (2 : ZMod q) ^ (r.val % k) else 0) *
            (if h : r.val < k * n then
              if (P ⟨r.val / k, Nat.div_lt_of_lt_mul h⟩ j).val.testBit (r.val % k)
              then 1 else 0
              else 0) = _
        rw [if_pos hh, dif_pos hh.1, hi]
        split <;> simp [*]
    _ = P i j := by
      rw [Fin.sum_univ_eq_sum_range
        (fun t : ℕ => if (P i j).val.testBit t then (2 : ZMod q) ^ t else 0)]
      have hv : (P i j).val < 2 ^ k :=
        (ZMod.val_lt (P i j)).trans_le (Nat.le_pow_clog (by decide) q)
      have hsum := congrArg (fun a : ℕ => (a : ZMod q)) (sum_binary_digits _ _ hv)
      simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero,
        ZMod.natCast_zmod_val] using hsum

/-- The matrix identity for extending a homomorphic evaluation across one NAND gate.
If the two input wires satisfy the evaluation invariant and the right input matrix
has a gadget decomposition, the formula for the new witness satisfies the same invariant. -/
private theorem homEval_nand_step {R : Type} [Ring R]
    {n m w : ℕ} (A : Matrix (Fin n) (Fin w) R)
    (G B₁ B₂ : Matrix (Fin n) (Fin m) R)
    (H₁ H₂ : Matrix (Fin w) (Fin m) R) (D : Matrix (Fin m) (Fin m) R)
    (x₁ x₂ : Bool)
    (hD : G * D = B₂)
    (h₁ : A * H₁ = B₁ - if x₁ then G else 0)
    (h₂ : A * H₂ = B₂ - if x₂ then G else 0) :
    A * (-(H₁ * D) - if x₁ then H₂ else 0) =
      G - B₁ * D - if !(x₁ && x₂) then G else 0 := by
  have h₁D : A * (H₁ * D) = B₁ * D - if x₁ then B₂ else 0 := by
    rw [← Matrix.mul_assoc, h₁, Matrix.sub_mul]
    cases x₁ <;> simp [hD]
  cases x₁ <;> cases x₂ <;>
    simp [Matrix.mul_sub, Matrix.mul_neg] at h₁D h₂ ⊢ <;>
    rw [h₁D] <;> simp_all

private theorem cnorm_zero (q : ℕ) : cnorm (0 : ZMod q) = 0 := by
  simp [cnorm]

private theorem cnorm_neg {q : ℕ} [NeZero q] (a : ZMod q) :
    cnorm (-a) = cnorm a := by
  simpa only [ZMod.valMinAbs_natAbs_eq_min, cnorm] using ZMod.natAbs_valMinAbs_neg a

private theorem cnorm_add_le {q : ℕ} [NeZero q] (a b : ZMod q) :
    cnorm (a + b) ≤ cnorm a + cnorm b := by
  have h := (ZMod.natAbs_valMinAbs_add_le a b).trans (Int.natAbs_add_le a.valMinAbs b.valMinAbs)
  simpa only [ZMod.valMinAbs_natAbs_eq_min, cnorm] using h

private theorem cnorm_sum_le {q : ℕ} [NeZero q] {ι : Type}
    (s : Finset ι) (f : ι → ZMod q) :
    cnorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, cnorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cnorm_zero]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (cnorm_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem cnorm_apply_le_normInf {q a b : ℕ}
    (A : Matrix (Fin a) (Fin b) (ZMod q)) (i : Fin a) (j : Fin b) :
    cnorm (A i j) ≤ normInf A := by
  exact Finset.le_sup (f := fun p : Fin a × Fin b => cnorm (A p.1 p.2))
    (Finset.mem_univ (i, j))

private theorem gadgetInv_entry_binary {q n m c : ℕ}
    (P : Matrix (Fin n) (Fin c) (ZMod q)) (i : Fin m) (j : Fin c) :
    gadgetInv q n m P i j = 0 ∨ gadgetInv q n m P i j = 1 := by
  unfold gadgetInv
  simp only [Matrix.of_apply]
  split
  · split <;> simp
  · simp

/-- One NAND gate increases the entrywise centered norm by at most the
number of gadget columns times the left witness norm, plus the right witness norm. -/
private theorem homEval_nand_witness_bound {q n m w : ℕ} [NeZero q]
    (B : Matrix (Fin n) (Fin m) (ZMod q))
    (H₁ H₂ : Matrix (Fin w) (Fin m) (ZMod q)) (x₁ : Bool) :
    normInf (-(H₁ * gadgetInv q n m B) - if x₁ then H₂ else 0)
      ≤ m * normInf H₁ + normInf H₂ := by
  classical
  unfold normInf
  apply Finset.sup_le
  intro p _
  rcases p with ⟨i, j⟩
  have hmul : cnorm ((H₁ * gadgetInv q n m B) i j) ≤ m * normInf H₁ := by
    rw [Matrix.mul_apply]
    refine (cnorm_sum_le _ _).trans ?_
    calc
      (∑ k : Fin m, cnorm (H₁ i k * gadgetInv q n m B k j))
          ≤ ∑ _ : Fin m, normInf H₁ := by
        apply Finset.sum_le_sum
        intro k _
        rcases gadgetInv_entry_binary B k j with hd | hd
        · simp [hd, cnorm_zero]
        · simpa [hd] using cnorm_apply_le_normInf H₁ i k
      _ = _ := by simp
  have hbit :
      cnorm ((if x₁ then H₂ else 0) i j) ≤ normInf H₂ := by
    cases x₁
    · simp [cnorm_zero]
    · simpa using cnorm_apply_le_normInf H₂ i j
  change cnorm (-(H₁ * gadgetInv q n m B) i j - (if x₁ then H₂ else 0) i j) ≤ _
  rw [sub_eq_add_neg]
  exact (cnorm_add_le _ _).trans (by rw [cnorm_neg, cnorm_neg]; exact Nat.add_le_add hmul hbit)

private theorem map_extendWires {α β : Type} (f : α → β) (fallback : α)
    (nand : α → α → α) (nand' : β → β → β)
    (h : ∀ a b, f (nand a b) = nand' (f a) (f b))
    (wires : List α) (gate : ℕ × ℕ) :
    extendWires (f fallback) nand' (wires.map f) gate =
      (extendWires fallback nand wires gate).map f := by
  simp [extendWires, h]

private theorem evaluatedImages_eq {q n m ell : ℕ}
    (B : Matrix (Fin n) (Fin (ell * m)) (ZMod q)) (f : RestrictedDec.Circuit) (x : List Bool) :
    evaluatedImages B f = (evaluatedWires B f x).map (EvalWire.image (q:=q) (n:=n) (m:=m) (ell:=ell)) := by
  unfold evaluatedImages evaluatedWires
  change f.gates.foldl
      (extendWires (EvalWire.fallback q n m ell).image imageNand)
      (List.ofFn (inputImage B)) = _
  rw [← show (List.ofFn (EvalWire.input B x)).map EvalWire.image = List.ofFn (inputImage B) by
    rw [List.map_ofFn]; rfl]
  apply List.foldl_hom
  exact map_extendWires EvalWire.image _ _ _ (fun _ _ => rfl)

private theorem evaluatedValues_eq {q n m ell : ℕ}
    (B : Matrix (Fin n) (Fin (ell * m)) (ZMod q)) (f : RestrictedDec.Circuit)
    (x : List Bool) (hx : x.length = ell) :
    f.gates.foldl (extendWires false (fun a b => !(a && b))) x =
      (evaluatedWires B f x).map (EvalWire.value (q:=q) (n:=n) (m:=m) (ell:=ell)) := by
  unfold evaluatedWires
  have hmap : (List.ofFn (EvalWire.input B x)).map EvalWire.value = x := by
    rw [List.map_ofFn]
    subst ell
    conv_rhs => rw [← List.ofFn_get x]
    congr 1
    funext i
    simp [EvalWire.input]
  change f.gates.foldl
      (extendWires (EvalWire.fallback q n m ell).value (fun a b => !(a && b))) x = _
  nth_rw 1 [← hmap]
  apply List.foldl_hom
  exact map_extendWires EvalWire.value _ _ _ (fun _ _ => rfl)

private theorem evaluatedDepths_eq {q n m ell : ℕ}
    (B : Matrix (Fin n) (Fin (ell * m)) (ZMod q)) (f : RestrictedDec.Circuit) (x : List Bool) :
    wireDepths ell f =
      (evaluatedWires B f x).map (EvalWire.depth (q:=q) (n:=n) (m:=m) (ell:=ell)) := by
  unfold wireDepths evaluatedWires
  have hmap : (List.ofFn (EvalWire.input B x)).map EvalWire.depth = List.replicate ell 0 := by
    rw [List.map_ofFn]
    simp [Function.comp_def, EvalWire.input, List.ofFn_const]
  change f.gates.foldl
      (extendWires (EvalWire.fallback q n m ell).depth (fun a b => 1 + max a b))
      (List.replicate ell 0) = _
  rw [← hmap]
  apply List.foldl_hom
  exact map_extendWires EvalWire.depth _ _ _ (fun _ _ => rfl)

private theorem mul_inputWitness {q n m ell : ℕ}
    (A : Matrix (Fin n) (Fin (ell * m)) (ZMod q)) (i : Fin ell) :
    A * inputWitness q i = inputImage A i := by
  classical
  ext r c
  change (∑ c' : Fin (ell * m), A r c' *
      (if c' = finProdFinEquiv (i, c) then (1 : ZMod q) else 0)) = A r (finProdFinEquiv (i, c))
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem inputImage_sub_kronG {q n m ell : ℕ}
    (B : Matrix (Fin n) (Fin (ell * m)) (ZMod q)) (x : List Bool) (i : Fin ell) :
    inputImage (B - kronG q n m ell x) i =
      inputImage B i - if x.getD i false then gadget q n m else 0 := by
  ext r c
  simp only [inputImage, kronG, Matrix.of_apply, Matrix.sub_apply, Equiv.symm_apply_apply]
  split <;> simp

private def EvalWire.Valid {q n m ell : ℕ}
    (A : Matrix (Fin n) (Fin (ell * m)) (ZMod q)) (w : EvalWire q n m ell) : Prop :=
  A * w.witness = w.image - (if w.value then gadget q n m else 0) ∧
    (2 ≤ m → normInf w.witness ≤ m ^ (2 * (w.depth + 1)))

private theorem normInf_zero {q a b : ℕ} :
    normInf (0 : Matrix (Fin a) (Fin b) (ZMod q)) = 0 := by
  simp [normInf, cnorm]

private theorem EvalWire.valid_fallback {q n m ell : ℕ}
    (A : Matrix (Fin n) (Fin (ell * m)) (ZMod q)) :
    EvalWire.Valid A (EvalWire.fallback q n m ell) := by
  simp [EvalWire.Valid, EvalWire.fallback, normInf_zero]

private theorem EvalWire.valid_input {q n m ell : ℕ} (hq : 1 < q)
    (B : Matrix (Fin n) (Fin (ell * m)) (ZMod q)) (x : List Bool) (i : Fin ell) :
    EvalWire.Valid (B - kronG q n m ell x) (EvalWire.input B x i) := by
  constructor
  · exact (mul_inputWitness _ i).trans (inputImage_sub_kronG B x i)
  · intro hm
    have hbound : normInf (inputWitness q (m := m) i) ≤ 1 := by
      unfold normInf
      apply Finset.sup_le
      intro p _
      rcases p with ⟨r,c⟩
      change cnorm (if r = finProdFinEquiv (i,c) then (1 : ZMod q) else 0) ≤ 1
      have : Fact (1 < q) := ⟨hq⟩
      split <;> simp [cnorm, ZMod.val_one]
    exact hbound.trans (Nat.one_le_pow _ _ (by omega))

private theorem EvalWire.valid_nand {q n m ell : ℕ} [NeZero q]
    (hq : 1 < q) (hm : n * Nat.clog 2 q ≤ m)
    (A : Matrix (Fin n) (Fin (ell * m)) (ZMod q)) (a b : EvalWire q n m ell)
    (ha : EvalWire.Valid A a) (hb : EvalWire.Valid A b) :
    EvalWire.Valid A (a.nand b) := by
  constructor
  · exact homEval_nand_step A _ _ _ _ _ _ _ _
      (gadget_mul_gadgetInv hq hm b.image) ha.1 hb.1
  · intro hm2
    let d := max a.depth b.depth
    let bound := m ^ (2 * (d + 1))
    have hmpos : 0 < m := by omega
    have haBound : normInf a.witness ≤ bound := (ha.2 hm2).trans
      (Nat.pow_le_pow_right hmpos (Nat.mul_le_mul_left _ (Nat.succ_le_succ (le_max_left _ _))))
    have hbBound : normInf b.witness ≤ bound := (hb.2 hm2).trans
      (Nat.pow_le_pow_right hmpos (Nat.mul_le_mul_left _ (Nat.succ_le_succ (le_max_right _ _))))
    have hscale : m + 1 ≤ m ^ 2 := by
      have hmul := Nat.mul_le_mul_right m hm2
      rw [pow_two]
      omega
    calc
      normInf (a.nand b).witness ≤ m * normInf a.witness + normInf b.witness :=
        homEval_nand_witness_bound _ _ _ _
      _ ≤ (m + 1) * bound := by
        rw [Nat.add_mul, one_mul]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ haBound) hbBound
      _ ≤ m ^ 2 * bound := Nat.mul_le_mul_right _ hscale
      _ = m ^ (2 * ((a.nand b).depth + 1)) := by
        unfold bound
        rw [← Nat.pow_add]
        congr 1
        simp [EvalWire.nand, d]
        omega

private theorem evalWire_getD_valid {q n m ell : ℕ}
    (A : Matrix (Fin n) (Fin (ell * m)) (ZMod q)) (wires : List (EvalWire q n m ell))
    (hv : ∀ w ∈ wires, EvalWire.Valid A w) (r : ℕ) :
    EvalWire.Valid A (wires.getD r (EvalWire.fallback q n m ell)) := by
  by_cases hr : r < wires.length
  · rw [List.getD_eq_getElem _ _ hr]
    exact hv _ (List.getElem_mem hr)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact EvalWire.valid_fallback A

private theorem evalWire_foldl_valid {q n m ell : ℕ} [NeZero q]
    (hq : 1 < q) (hm : n * Nat.clog 2 q ≤ m)
    (A : Matrix (Fin n) (Fin (ell * m)) (ZMod q))
    (gates : List (ℕ × ℕ)) (init : List (EvalWire q n m ell))
    (hi : ∀ w ∈ init, EvalWire.Valid A w) :
    ∀ w ∈ gates.foldl (extendWires (EvalWire.fallback q n m ell) EvalWire.nand) init,
      EvalWire.Valid A w := by
  induction gates generalizing init with
  | nil => exact hi
  | cons g gs ih =>
      rw [List.foldl_cons]
      apply ih
      intro w hw
      simp only [extendWires, List.mem_append, List.mem_singleton] at hw
      rcases hw with h | rfl
      · exact hi _ h
      · exact EvalWire.valid_nand hq hm A _ _ (evalWire_getD_valid A init hi g.1)
          (evalWire_getD_valid A init hi g.2)

private theorem evaluatedWires_valid {q n m ell : ℕ} [NeZero q]
    (hq : 1 < q) (hm : n * Nat.clog 2 q ≤ m)
    (B : Matrix (Fin n) (Fin (ell * m)) (ZMod q)) (f : RestrictedDec.Circuit) (x : List Bool)
    (r : ℕ) : EvalWire.Valid (B - kronG q n m ell x)
        ((evaluatedWires B f x).getD r (EvalWire.fallback q n m ell)) := by
  apply evalWire_getD_valid
  unfold evaluatedWires
  apply evalWire_foldl_valid hq hm
  intro w hw
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
  exact EvalWire.valid_input hq B x i

end PPSLattice

open PPSLattice PPSLattice.HomEvalNand

/-- The NAND construction satisfies both algebraic requirements of homomorphic computation.
The centered witness norm is bounded by the square of the gadget width per depth level. -/
theorem solution : PPSLattice.homEvalNand.Valid 2 := by
  intro q n m ell hprime hdim B f x hf hx
  let : NeZero q := ⟨hprime.ne_zero⟩
  by_cases hn : n = 0
  · subst n
    constructor
    · ext i
      exact Fin.elim0 i
    · simp [homEvalNand, normInf_zero]
  obtain ⟨r, houts⟩ := List.length_eq_one_iff.mp hf
  let fallback := EvalWire.fallback q n m ell
  let w := (evaluatedWires B f x).getD r fallback
  have hvalid : EvalWire.Valid (B - kronG q n m ell x) w :=
    evaluatedWires_valid hprime.one_lt hdim B f x r
  have hEvalF : homEvalNand.evalF q n m ell B f = w.image := by
    have hi := congrArg (fun l => l.getD r fallback.image) (evaluatedImages_eq B f x)
    rw [List.getD_map] at hi
    simpa [homEvalNand, houts, w, fallback, EvalWire.fallback] using hi
  have hEvalFX : homEvalNand.evalFX q n m ell B f x = w.witness := by
    simp [homEvalNand, hn, houts, w, fallback]
  have hval : (f.eval x).headD false = w.value := by
    have hv := congrArg (fun l => l.getD r fallback.value) (evaluatedValues_eq B f x hx)
    rw [List.getD_map] at hv
    unfold extendWires at hv
    simpa [RestrictedDec.Circuit.eval, houts, w, fallback, EvalWire.fallback] using hv
  have hdepth : circDepth ell f = w.depth := by
    have hd := congrArg (fun l => l.getD r fallback.depth) (evaluatedDepths_eq B f x)
    rw [List.getD_map] at hd
    simpa [circDepth, houts, w, fallback, EvalWire.fallback] using hd
  rw [hEvalF, hEvalFX, hval, hdepth]
  constructor
  · have h := hvalid.1
    cases hbit : w.value <;> simpa [hbit] using h
  · by_cases hm2 : 2 ≤ m
    · exact hvalid.2 hm2
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      have hlog : Nat.clog 2 q ≤ m :=
        (Nat.le_mul_of_pos_left _ hnpos).trans hdim
      have hmpos : 0 < m := (Nat.clog_pos (by decide) hprime.one_lt).trans_le hlog
      have hm1 : m = 1 := by omega
      have hqle : q ≤ 2 := by
        rw [hm1] at hlog
        simpa using (Nat.clog_le_iff_le_pow (by decide)).mp hlog
      have hq2 : q = 2 := le_antisymm hqle hprime.two_le
      have hpow : m ^ (2 * (w.depth + 1)) = 1 :=
        (congrArg (fun a : ℕ => a ^ (2 * (w.depth + 1))) hm1).trans (one_pow _)
      rw [hpow]
      unfold normInf
      apply Finset.sup_le
      intro p _
      have h := (ZMod.natAbs_valMinAbs_le (w.witness p.1 p.2)).trans
        (show q / 2 ≤ 1 by omega)
      simpa only [ZMod.valMinAbs_natAbs_eq_min, cnorm] using h

#print axioms solution
