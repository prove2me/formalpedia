-- Prove2me | solution 1 for WalkingCat.q54_parameters
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T06:35:52.467554+00:00
-- url     : https://prove2.me/submissions/d25f1287-faba-47ec-abf4-eb68a369b93f

import Mathlib
import Definitions.hex_85.hex_b1.Def_BBCode_Setting
import Definitions.hex_00.hex_07.Def_WalkingCat_Codes
import Theorems.hex_ab.hex_d6.Thm_WalkingCat_q54_minimal_z_left
import Theorems.hex_22.hex_eb.Thm_WalkingCat_q54_minimal_z_right

namespace BBCode

open Matrix

private def negGrp (l m : ℕ) : Grp l m ≃ Grp l m where
  toFun x := -x
  invFun x := -x
  left_inv := neg_neg
  right_inv := neg_neg

private def dualQubit (l m : ℕ) : Qubit l m ≃ Qubit l m :=
  (Equiv.sumCongr (negGrp l m) (negGrp l m)).trans (Equiv.sumComm _ _)

private theorem dualQubit_involutive {l m : ℕ} : Function.Involutive (dualQubit l m) := by
  intro q
  rcases q with x | x <;> simp [dualQubit, negGrp]

private theorem hz_from_hx {l m : ℕ} (A B : Poly l m) :
    (HX A B).submatrix (negGrp l m) (dualQubit l m) = HZ A B := by
  ext g q
  rcases q with x | x <;>
    simp [HX, HZ, circulant, Matrix.submatrix, dualQubit, negGrp, sub_eq_add_neg, add_comm]

private theorem hx_from_hz {l m : ℕ} (A B : Poly l m) :
    (HZ A B).submatrix (negGrp l m) (dualQubit l m) = HX A B := by
  rw [← hz_from_hx A B]
  ext g q
  simp only [Matrix.submatrix_apply, (dualQubit_involutive q)]
  change HX A B (-(-g)) q = HX A B g q
  rw [neg_neg]

private theorem ker_equiv {R R' C C' : Type} [Fintype C] [Fintype C'] (M : Matrix R C (ZMod 2))
    (er : R' ≃ R) (ec : C' ≃ C) (v : C → ZMod 2) :
    (M.submatrix er ec) *ᵥ (v ∘ ec) = (M *ᵥ v) ∘ er := by
  funext i
  exact ec.sum_comp (fun j => M (er i) j * v j)

private theorem rows_equiv {R R' C C' : Type} (M : Matrix R C (ZMod 2))
    (er : R' ≃ R) (ec : C' ≃ C) :
    rowSpace (M.submatrix er ec) =
      (rowSpace M).map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) ec).toLinearMap := by
  rw [rowSpace, rowSpace, Submodule.map_span]
  congr 1
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨M (er i), ⟨er i, rfl⟩, rfl⟩
  · rintro ⟨w, ⟨i, rfl⟩, rfl⟩
    refine ⟨er.symm i, ?_⟩
    funext j
    change M (er (er.symm i)) (ec j) = M i (ec j)
    rw [er.apply_symm_apply]

private theorem dual_logical {l m : ℕ} [NeZero l] [NeZero m] (A B : Poly l m)
    (v : Qubit l m → ZMod 2) (hv : IsXLogical A B v) :
    IsZLogical A B (v ∘ dualQubit l m) := by
  obtain ⟨hker, hrow⟩ := hv
  constructor
  · rw [← hx_from_hz A B, ker_equiv, hker]
    rfl
  · rw [← hz_from_hx A B, rows_equiv]
    rintro ⟨w, hw, he⟩
    apply hrow
    have he' : w = v := (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (dualQubit l m)).injective he
    exact he' ▸ hw

private theorem weight_equiv {C C' : Type} [Fintype C] [Fintype C'] (ec : C' ≃ C) (v : C → ZMod 2) :
    weight (v ∘ ec) = weight v := by
  classical
  simp only [weight, Finset.card_eq_sum_ones, Finset.sum_filter, Function.comp_apply]
  exact ec.sum_comp (fun x => if v x ≠ 0 then 1 else 0)

end BBCode

namespace BBCode

open Matrix

private def shiftEquiv {G : Type} [AddGroup G] (g : G) : G ≃ G where
  toFun x := x + g
  invFun x := x - g
  left_inv := fun _ => add_sub_cancel_right _ _
  right_inv := fun _ => sub_add_cancel _ _

private def shiftQubit {l m : ℕ} (g : Grp l m) : Qubit l m ≃ Qubit l m :=
  Equiv.sumCongr (shiftEquiv g) (shiftEquiv g)

private theorem hx_shift {l m : ℕ} (A B : Poly l m) (g : Grp l m) :
    (HX A B).submatrix (shiftEquiv g) (shiftQubit g) = HX A B := by
  ext i q
  rcases q with a | b <;>
    simp [HX, circulant, Matrix.submatrix, shiftEquiv, shiftQubit, add_sub_add_right_eq_sub]

private theorem hz_shift {l m : ℕ} (A B : Poly l m) (g : Grp l m) :
    (HZ A B).submatrix (shiftEquiv g) (shiftQubit g) = HZ A B := by
  ext i q
  rcases q with a | b <;>
    simp [HZ, circulant, Matrix.submatrix, shiftEquiv, shiftQubit, add_sub_add_right_eq_sub]

private theorem shift_logical {l m : ℕ} [NeZero l] [NeZero m] (A B : Poly l m)
    (v : Qubit l m → ZMod 2) (hv : IsZLogical A B v) (g : Grp l m) :
    IsZLogical A B (v ∘ shiftQubit g) := by
  obtain ⟨hker, hrow⟩ := hv
  constructor
  · rw [← hx_shift A B g, ker_equiv, hker]
    rfl
  · rw [← hz_shift A B g, rows_equiv]
    rintro ⟨w, hw, he⟩
    apply hrow
    have he' : w = v :=
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (shiftQubit g)).injective he
    exact he' ▸ hw

private theorem anchored {l m : ℕ} [NeZero l] [NeZero m] (A B : Poly l m)
    (v : Qubit l m → ZMod 2) (hv : IsZLogical A B v) :
    ∃ w, IsZLogical A B w ∧ weight w = weight v ∧
      (w (Sum.inl 0) ≠ 0 ∨ w (Sum.inr 0) ≠ 0) := by
  classical
  have hn : v ≠ 0 := fun h => hv.2 (h ▸ Submodule.zero_mem _)
  obtain ⟨q, hq⟩ : ∃ q, v q ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  rcases q with a | b
  · refine ⟨v ∘ shiftQubit a, shift_logical A B v hv a, weight_equiv _ _, Or.inl ?_⟩
    simpa [shiftQubit, shiftEquiv] using hq
  · refine ⟨v ∘ shiftQubit b, shift_logical A B v hv b, weight_equiv _ _, Or.inr ?_⟩
    simpa [shiftQubit, shiftEquiv] using hq

end BBCode

namespace BBCode
open Matrix

private def grpIndex (l m : ℕ) [NeZero l] [NeZero m] : Fin (l*m) ≃ Grp l m :=
  finProdFinEquiv.symm.trans
    (Equiv.prodCongr (ZMod.finEquiv l).toEquiv (ZMod.finEquiv m).toEquiv)

private def qubitIndex (l m : ℕ) [NeZero l] [NeZero m] : Fin (l*m+l*m) ≃ Qubit l m :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (grpIndex l m) (grpIndex l m))

private def bitZ (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem bitZ_xor (a b : Bool) : bitZ (a ^^ b) = bitZ a + bitZ b := by
  cases a <;> cases b <;> decide

private theorem bitZ_eq_zero (b : Bool) : bitZ b = 0 ↔ ¬ b := by cases b <;> decide

private theorem nonzero_bitZ (b : Bool) : bitZ b ≠ 0 ↔ b = true := by cases b <;> decide

private def packBits {n : ℕ} (f : Fin n → ZMod 2) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn (fun i => decide (f i ≠ 0)))).cast List.length_ofFn

private theorem get_pack {n : ℕ} (f : Fin n → ZMod 2) (i : Fin n) :
    (packBits f).getLsbD i = decide (f i ≠ 0) := by
  unfold packBits
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simpa using i.isLt), Option.getD_some, List.getElem_ofFn]

private theorem bitZ_get_pack {n : ℕ} (f : Fin n → ZMod 2) (i : Fin n) :
    bitZ ((packBits f).getLsbD i) = f i := by
  rw [get_pack]
  have hz : ∀ x : ZMod 2, bitZ (decide (x ≠ 0)) = x := by decide
  exact hz _

private theorem cpop_sum {n k : ℕ} (b : BitVec n) :
    b.cpopNatRec k 0 = ∑ i : Fin k, (b.getLsbD i).toNat := by
  induction k with
  | zero => simp [BitVec.cpopNatRec]
  | succ k ih =>
    rw [BitVec.cpopNatRec_succ, BitVec.cpopNatRec_add, ih, Fin.sum_univ_castSucc]
    simp [Nat.add_comm]

private theorem cpop_weight {n : ℕ} (v : Fin n → ZMod 2) :
    (packBits v).cpop.toNat = weight v := by
  rw [BitVec.toNat_cpop, cpop_sum]
  simp only [weight, Finset.card_eq_sum_ones, Finset.sum_filter, get_pack]
  exact Finset.sum_congr rfl fun i _ => by by_cases h : v i ≠ 0 <;> simp [h]

private def parity {n : ℕ} (b : BitVec n) (s : List (Fin n)) : Bool :=
  s.foldr (fun i acc => b.getLsbD i ^^ acc) false

private def maskRow {n : ℕ} (s : List (Fin n)) (j : Fin n) : ZMod 2 :=
  (s.map (fun i => if j = i then (1 : ZMod 2) else 0)).sum

private theorem dot_mask {n : ℕ} (s : List (Fin n)) (v : Fin n → ZMod 2) :
    maskRow s ⬝ᵥ v = bitZ (parity (packBits v) s) := by
  induction s with
  | nil => simp [maskRow, parity, bitZ, dotProduct]
  | cons i rest ih =>
    have hs : maskRow (i :: rest) = (fun j => if j = i then 1 else 0) + maskRow rest := rfl
    rw [hs, add_dotProduct, ih]
    have hi : (fun j => if j = i then 1 else 0) ⬝ᵥ v = v i := by
      simp [dotProduct, ite_mul]
    rw [hi]
    change v i + bitZ (parity (packBits v) rest) =
      bitZ ((packBits v).getLsbD i ^^ parity (packBits v) rest)
    rw [bitZ_xor, bitZ_get_pack]

end BBCode

namespace BBCode

open Matrix Module

private def matrixEntriesDecidable {r c : Type} [Fintype r] [Fintype c]
    (A B : Matrix r c (ZMod 2)) : Decidable (∀ i j, A i j = B i j) :=
  @Fintype.decidableForallFintype r _
    (fun i => @Fintype.decidableForallFintype c _
      (fun j => let d : DecidableEq (ZMod 2) := inferInstance; d (A i j) (B i j)) _) _

private theorem matrixByEntries {r c : Type} [Fintype r] [Fintype c]
    {A B : Matrix r c (ZMod 2)}
    (h : @decide _ (matrixEntriesDecidable A B) = true) : A = B :=
  Matrix.ext (@of_decide_eq_true _ (matrixEntriesDecidable A B) h)

private theorem rankCertificate {r c : Type} [Fintype r] [Fintype c] {k : ℕ}
    (M : Matrix r c (ZMod 2)) (s : Fin k → r) (t : Fin k → c)
    (I : Matrix (Fin k) (Fin k) (ZMod 2)) (U : Matrix r (Fin k) (ZMod 2))
    (hinv : M.submatrix s t * I = 1) (hfac : U * M.submatrix s id = M) :
    M.rank = k := by
  apply le_antisymm
  · calc
      M.rank = (U * M.submatrix s id).rank := congrArg Matrix.rank hfac.symm
      _ ≤ U.rank := Matrix.rank_mul_le_left _ _
      _ ≤ k := by simpa only [Fintype.card_fin] using U.rank_le_card_width
  · calc
      k = (M.submatrix s t * I).rank := by rw [hinv, Matrix.rank_one, Fintype.card_fin]
      _ ≤ (M.submatrix s t).rank := Matrix.rank_mul_le_left _ _
      _ ≤ M.rank := M.rank_submatrix_le _ _

private theorem rowEqualsKernel {r s c : Type} [Fintype r] [Fintype s] [Fintype c]
    (H : Matrix r c (ZMod 2)) (M : Matrix s c (ZMod 2))
    (ho : M * Hᵀ = 0) (hr : M.rank + H.rank = Fintype.card c) :
    rowSpace H = LinearMap.ker M.mulVecLin := by
  have hdim := M.mulVecLin.finrank_range_add_finrank_ker
  change M.rank + _ = _ at hdim
  rw [Module.finrank_fintype_fun_eq_card] at hdim
  change Submodule.span (ZMod 2) (Set.range (Matrix.row H)) = _
  rw [← Matrix.col_transpose, ← Matrix.range_mulVecLin]
  apply Submodule.eq_of_le_of_finrank_le
  · rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul, ho, Matrix.mulVecLin_zero]
  · change _ ≤ Hᵀ.rank
    rw [Matrix.rank_transpose]
    omega

private def binaryRow {n : ℕ} (m : ℕ) (i : Fin n) : ZMod 2 :=
  bitZ (m.testBit i)

end BBCode

namespace BBCode

open Matrix

private theorem indexZ {l m : ℕ} [NeZero l] [NeZero m]
    (A B : Poly l m) (v : Qubit l m → ZMod 2) :
    let e := qubitIndex l m
    let f := grpIndex l m
    IsZLogical A B v ↔
      (HX A B).submatrix f e *ᵥ (v ∘ e) = 0 ∧
      (v ∘ e) ∉ rowSpace ((HZ A B).submatrix f e) := by
  dsimp only
  rw [IsZLogical, ker_equiv, rows_equiv]
  constructor
  · rintro ⟨hker, hrow⟩
    refine ⟨by rw [hker]; rfl, ?_⟩
    rintro ⟨w, hw, he⟩
    apply hrow
    have hv : w = v :=
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (qubitIndex l m)).injective he
    exact hv ▸ hw
  · rintro ⟨hker, hrow⟩
    refine ⟨?_, fun hv => hrow ⟨v, hv, rfl⟩⟩
    funext j
    obtain ⟨i, rfl⟩ := (grpIndex l m).surjective j
    exact congrFun hker i

set_option maxHeartbeats 2000000 in
private theorem distanceCertificate {l m : ℕ} [NeZero l] [NeZero m]
    (A B : Poly l m) (n k d x : ℕ)
    (hn : n = 2 * (l * m)) (hk : x + x + k = 2 * (l * m))
    (e0 : qubitIndex l m ⟨0, by have := NeZero.ne (l*m); omega⟩ = Sum.inl 0)
    (e1 : qubitIndex l m ⟨l*m, by have := NeZero.ne (l*m); omega⟩ = Sum.inr 0)
    (checks : Fin (l*m) → List (Fin (l*m+l*m))) {s : ℕ}
    (logs : Fin s → List (Fin (l*m+l*m)))
    (hrX : ((HX A B).submatrix (grpIndex l m) (qubitIndex l m)).rank = x)
    (hX : (HX A B).submatrix (grpIndex l m) (qubitIndex l m) = fun i => maskRow (checks i))
    (horth : (Matrix.fromRows (fun i => maskRow (checks i)) (fun i => maskRow (logs i))) *
      ((HZ A B).submatrix (grpIndex l m) (qubitIndex l m))ᵀ = 0)
    (hrC : (Matrix.fromRows (fun i => maskRow (checks i)) (fun i => maskRow (logs i)) :
        Matrix (Fin (l*m) ⊕ Fin s) (Fin (l*m+l*m)) (ZMod 2)).rank + x = l*m+l*m)
    (lower : ∀ v : Qubit l m → ZMod 2, IsZLogical A B v → d ≤ weight v)
    (upper : ∃ w : Fin (l*m+l*m) → ZMod 2,
      (∀ i, maskRow (checks i) ⬝ᵥ w = 0) ∧
        (∃ j, maskRow (logs j) ⬝ᵥ w ≠ 0) ∧ weight w = d) :
    WalkingCat.HasParameters A B n k d := by
  let e := qubitIndex l m
  let f := grpIndex l m
  let X := (HX A B).submatrix f e
  let Z := (HZ A B).submatrix f e
  let M : Matrix (Fin (l*m) ⊕ Fin s) (Fin (l*m+l*m)) (ZMod 2) :=
    Matrix.fromRows (fun i => maskRow (checks i)) (fun i => maskRow (logs i))
  have hrHX : (HX A B).rank = x := by simpa only [Matrix.rank_submatrix] using hrX
  have hrHZ : (HZ A B).rank = x := by
    rw [← hz_from_hx A B, Matrix.rank_submatrix, hrHX]
  have hrZ : Z.rank = x := by simpa [Z] using hrHZ
  have hK : rowSpace Z = LinearMap.ker M.mulVecLin := by
    apply rowEqualsKernel Z M horth
    rw [hrZ, Fintype.card_fin]
    exact hrC
  have characterize (w : Fin (l*m+l*m) → ZMod 2) :
    X *ᵥ w = 0 ∧ w ∉ rowSpace Z ↔
    (∀ i, maskRow (checks i) ⬝ᵥ w = 0) ∧ (∃ j, maskRow (logs j) ⬝ᵥ w ≠ 0) := by
    have hx : X *ᵥ w = 0 ↔ ∀ i, maskRow (checks i) ⬝ᵥ w = 0 := by
      change _ at hX
      rw [show X = _ from hX]
      exact ⟨fun h i => congrFun h i, funext⟩
    have hm : w ∈ rowSpace Z ↔ (∀ i, maskRow (checks i) ⬝ᵥ w = 0) ∧
        (∀ j, maskRow (logs j) ⬝ᵥ w = 0) := by
      rw [hK, LinearMap.mem_ker]
      change M *ᵥ w = 0 ↔ _
      constructor
      · intro h
        exact ⟨fun i => congrFun h (Sum.inl i), fun j => congrFun h (Sum.inr j)⟩
      · rintro ⟨a, b⟩
        funext q
        rcases q with i | j
        · exact a i
        · exact b j
    rw [hx, hm]
    constructor
    · rintro ⟨h, hn⟩
      refine ⟨h, ?_⟩
      by_contra! he
      exact hn ⟨h, he⟩
    · rintro ⟨h, i, hi⟩
      exact ⟨h, fun h' => hi (h'.2 i)⟩
  refine ⟨hn, by unfold NumLogical; rw [hrHX, hrHZ]; exact hk, ?_, ?_⟩
  · obtain ⟨w, hs⟩ := upper
    let v := w ∘ e.symm
    have he : v ∘ e = w := funext fun i => congrArg w (e.symm_apply_apply i)
    refine ⟨v, Or.inr ((indexZ A B v).mpr ?_), ?_⟩
    · change X *ᵥ (v ∘ e) = 0 ∧ (v ∘ e) ∉ rowSpace Z
      rw [he]
      exact (characterize w).mpr ⟨hs.1, hs.2.1⟩
    · exact (weight_equiv e.symm w).trans hs.2.2
  · intro v hv
    rcases hv with h | h
    · simpa only [weight_equiv] using lower _ (dual_logical A B v h)
    · exact lower v h

end BBCode

namespace BBCode
open Matrix

private def mulRowBits : (n : ℕ) → ℕ → (Fin n → ℕ) → ℕ
  | 0, _, _ => 0
  | n + 1, a, b =>
    mulRowBits n a (fun i => b i.castSucc) ^^^ (if a.testBit n then b (Fin.last n) else 0)

private theorem binaryRow_xor {n : ℕ} (a b : ℕ) (i : Fin n) :
    binaryRow (a ^^^ b) i = binaryRow a i + binaryRow b i := by
  simp only [binaryRow, Nat.testBit_xor, bitZ_xor]

private theorem binary_mulRow {k n : ℕ} (a : ℕ) (b : Fin k → ℕ) (j : Fin n) :
    binaryRow (mulRowBits k a b) j = ∑ i, binaryRow a i * binaryRow (b i) j := by
  induction k with
  | zero => simp [mulRowBits, binaryRow, bitZ]
  | succ k ih =>
    rw [mulRowBits, binaryRow_xor, ih, Fin.sum_univ_castSucc]
    congr 1
    change binaryRow (if a.testBit k then b (Fin.last k) else 0) j =
      bitZ (a.testBit k) * binaryRow (b (Fin.last k)) j
    cases a.testBit k <;> simp [binaryRow, bitZ]

private def binaryMatrix {r c : ℕ} (data : Fin r → ℕ) : Matrix (Fin r) (Fin c) (ZMod 2) :=
  fun i => binaryRow (data i)

private theorem mulBinaryMatrix {r k c : ℕ} (a : Fin r → ℕ) (b : Fin k → ℕ)
    (out : Fin r → ℕ)
    (h : @decide _ (@Fintype.decidableForallFintype (Fin r)
      (fun i => mulRowBits k (a i) b = out i) (fun _ => Nat.decEq _ _) _) = true) :
    binaryMatrix (c := k) a * binaryMatrix (c := c) b = binaryMatrix out := by
  have ho := @of_decide_eq_true _ (@Fintype.decidableForallFintype (Fin r)
    (fun i => mulRowBits k (a i) b = out i) (fun _ => Nat.decEq _ _) _) h
  ext i j
  change (∑ i', binaryRow (a i) i' * binaryRow (b i') j) = binaryRow (out i) j
  rw [← binary_mulRow, ho]

end BBCode

namespace BBCode
open Matrix
open WalkingCat

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def checks : Fin 27 → List (Fin 54) := ![[8, 13, 15, 16, 34, 35, 37, 42], [9, 14, 16, 17, 35, 36, 38, 43], [10, 15, 17, 18, 36, 37, 39, 44], [11, 16, 18, 19, 37, 38, 40, 45], [12, 17, 19, 20, 38, 39, 41, 46], [13, 18, 20, 21, 39, 40, 42, 47], [14, 19, 21, 22, 40, 41, 43, 48], [15, 20, 22, 23, 41, 42, 44, 49], [16, 21, 23, 24, 42, 43, 45, 50], [17, 22, 24, 25, 43, 44, 46, 51], [18, 23, 25, 26, 44, 45, 47, 52], [0, 19, 24, 26, 45, 46, 48, 53], [0, 1, 20, 25, 27, 46, 47, 49], [1, 2, 21, 26, 28, 47, 48, 50], [0, 2, 3, 22, 29, 48, 49, 51], [1, 3, 4, 23, 30, 49, 50, 52], [2, 4, 5, 24, 31, 50, 51, 53], [3, 5, 6, 25, 27, 32, 51, 52], [4, 6, 7, 26, 28, 33, 52, 53], [0, 5, 7, 8, 27, 29, 34, 53], [1, 6, 8, 9, 27, 28, 30, 35], [2, 7, 9, 10, 28, 29, 31, 36], [3, 8, 10, 11, 29, 30, 32, 37], [4, 9, 11, 12, 30, 31, 33, 38], [5, 10, 12, 13, 31, 32, 34, 39], [6, 11, 13, 14, 32, 33, 35, 40], [7, 12, 14, 15, 33, 34, 36, 41]]
private def logs : Fin 2 → List (Fin 54) := ![[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 6, 7, 8, 9, 11, 15, 17, 19, 22, 27]]
private def matXBits : Fin 27 → ℕ := ![4587025178880, 9174050357760, 18348100715520, 36696201431040, 73392402862080, 146784805724160, 293569611448320, 587139222896640, 1174278445793280, 2348556891586560, 4697113783173120, 9394227432128513, 774056354775043, 1548112709550086, 3096225284882445, 6192450569764890, 12384901139529780, 6755403903795304, 13510807807590608, 9007217105699233, 35836134210, 71672268420, 143344536840, 286689073680, 573378147360, 1146756294720, 2293512589440]
private def matX : Matrix (Fin 27) (Fin 54) (ZMod 2) := binaryMatrix matXBits
private def matZ : Matrix (Fin 27) (Fin 54) (ZMod 2) :=
  fun i => binaryRow (![73392402862080, 146784805724160, 293569611448320, 587139222896640, 1174278445793280, 2348556891586560, 4697113783173120, 9394227432128513, 774056354775043, 1548112709550086, 3096225284882445, 6192450569764890, 12384901139529780, 6755403903795304, 13510807807590608, 9007217105699233, 35836134210, 71672268420, 143344536840, 286689073680, 573378147360, 1146756294720, 2293512589440, 4587025178880, 9174050357760, 18348100715520, 36696201431040] i)
private def matFullBits : Fin 29 → ℕ := ![4587025178880, 9174050357760, 18348100715520, 36696201431040, 73392402862080, 146784805724160, 293569611448320, 587139222896640, 1174278445793280, 2348556891586560, 4697113783173120, 9394227432128513, 774056354775043, 1548112709550086, 3096225284882445, 6192450569764890, 12384901139529780, 6755403903795304, 13510807807590608, 9007217105699233, 35836134210, 71672268420, 143344536840, 286689073680, 573378147360, 1146756294720, 2293512589440, 134217727, 139103169]
private def matFull : Matrix (Fin 29) (Fin 54) (ZMod 2) := binaryMatrix matFullBits

private theorem matchX : (HX q54A q54B).submatrix (grpIndex 27 1) (qubitIndex 27 1) = matX := by
  apply matrixByEntries
  decide +kernel

private theorem matchZ : (HZ q54A q54B).submatrix (grpIndex 27 1) (qubitIndex 27 1) = matZ := by
  apply matrixByEntries
  decide +kernel

private theorem matchChecks : matX = fun i => maskRow (checks i) := by
  apply matrixByEntries
  decide +kernel

private theorem matchFull : (Matrix.fromRows (fun i => maskRow (checks i)) (fun i => maskRow (logs i))).submatrix
    finSumFinEquiv.symm (Equiv.refl (Fin 54)) = matFull := by
  apply matrixByEntries
  decide +kernel

private theorem rank_matX : matX.rank = 26 := by
  let minor : Fin 26 → ℕ := ![106752, 213504, 427008, 854016, 1708032, 3416064, 6832128, 13664256, 27328512, 54657024, 42205184, 17301505, 34603011, 2097158, 4194317, 8388634, 16777268, 33554536, 208, 417, 834, 1668, 3336, 6672, 13344, 26688]
  let inverse : Fin 26 → ℕ := ![45685686, 3461925, 47234556, 15179697, 58074324, 61517281, 34848651, 23173983, 8006920, 38617510, 31221509, 16897468, 12234958, 63732266, 48107549, 16434291, 55350096, 64996073, 49897883, 11806591, 64050504, 48516825, 9337339, 61204544, 34419913, 22842843]
  let selected : Fin 26 → ℕ := fun i => matXBits (![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] i)
  let coefficients : Fin 27 → ℕ := ![1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576, 2097152, 4194304, 8388608, 16777216, 33554432, 67108863]
  apply rankCertificate (s := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]) (t := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25])
    (I := binaryMatrix inverse) (U := binaryMatrix coefficients)
  · have hm : matX.submatrix ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] = binaryMatrix minor := by
      apply matrixByEntries
      decide +kernel
    have hi : (1 : Matrix (Fin 26) (Fin 26) (ZMod 2)) =
        binaryMatrix (fun i => (1 : ℕ) <<< i.val) := by
      apply matrixByEntries
      decide +kernel
    rw [hm, hi]
    apply mulBinaryMatrix
    decide +kernel
  · change binaryMatrix coefficients * binaryMatrix selected = binaryMatrix matXBits
    apply mulBinaryMatrix
    decide +kernel

private theorem rank_matFull : matFull.rank = 28 := by
  let minor : Fin 28 → ℕ := ![106752, 213504, 427008, 854016, 1708032, 3416064, 6832128, 13664256, 27328512, 54657024, 109314048, 84410369, 168820739, 69206022, 4194317, 8388634, 16777268, 167772264, 67109072, 134218145, 134218562, 1668, 3336, 6672, 13344, 26688, 134217727, 139103169]
  let inverse : Fin 28 → ℕ := ![208037407, 118059234, 99425851, 131742838, 72058643, 77008422, 214745634, 264169206, 245715105, 210910223, 115459266, 266250261, 126292745, 82958829, 98808794, 237353434, 74526871, 218152768, 96780892, 241916630, 82638479, 98168094, 240190546, 77089671, 87070478, 107032092, 121480135, 165863022]
  let selected : Fin 28 → ℕ := fun i => matFullBits (![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28] i)
  let coefficients : Fin 29 → ℕ := ![1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576, 2097152, 4194304, 8388608, 16777216, 33554432, 67108863, 67108864, 134217728]
  apply rankCertificate (s := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28]) (t := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27])
    (I := binaryMatrix inverse) (U := binaryMatrix coefficients)
  · have hm : matFull.submatrix ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] = binaryMatrix minor := by
      apply matrixByEntries
      decide +kernel
    have hi : (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) =
        binaryMatrix (fun i => (1 : ℕ) <<< i.val) := by
      apply matrixByEntries
      decide +kernel
    rw [hm, hi]
    apply mulBinaryMatrix
    decide +kernel
  · change binaryMatrix coefficients * binaryMatrix selected = binaryMatrix matFullBits
    apply mulBinaryMatrix
    decide +kernel

private theorem orthogonal :
    (Matrix.fromRows (fun i => maskRow (checks i)) (fun i => maskRow (logs i))) * matZᵀ = 0 := by
  have hz : matZᵀ = binaryMatrix ![34176, 68352, 136704, 273408, 546816, 1093632, 2187264, 4374528, 8749056, 17498112, 34996224, 69992448, 5767169, 11534338, 23068676, 46137352, 92274704, 50331681, 100663362, 67108997, 267, 534, 1068, 2136, 4272, 8544, 17088, 106752, 213504, 427008, 854016, 1708032, 3416064, 6832128, 13664256, 27328512, 54657024, 109314048, 84410369, 34603011, 69206022, 4194317, 8388634, 16777268, 33554536, 67109072, 417, 834, 1668, 3336, 6672, 13344, 26688, 53376] := by
    apply matrixByEntries
    decide +kernel
  have he : (matFull * matZᵀ) = 0 := by
    rw [hz, show (0 : Matrix (Fin 29) (Fin 27) (ZMod 2)) = binaryMatrix (fun _ => 0) by
      ext i j
      simp [binaryMatrix, binaryRow, bitZ]]
    apply mulBinaryMatrix
    decide +kernel
  ext i j
  obtain ⟨p, rfl⟩ := (finSumFinEquiv.symm : Fin (27+2) ≃ _).surjective i
  have hh := congrFun (congrFun (matchFull) p)
  have hc := congrFun (congrFun he p) j
  simp only [Matrix.mul_apply, Matrix.zero_apply] at hc ⊢
  simp_rw [← hh] at hc
  exact hc


private theorem q54_lower (v : Qubit 27 1 → ZMod 2) (hv : IsZLogical q54A q54B v) :
    10 ≤ weight v := by
  have aux : ∀ N : ℕ, ∀ v : Qubit 27 1 → ZMod 2, weight v = N → IsZLogical q54A q54B v → 10 ≤ N := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro w hwn hw
      obtain ⟨z, hz, heq, horigin⟩ := anchored q54A q54B w hw
      have hj : weight z = N := heq.trans hwn
      by_contra! hN
      have hmin (u : Qubit 27 1 → ZMod 2) (hu : weight u < weight z) : ¬ IsZLogical q54A q54B u := by
        intro hU
        have hh := ih (weight u) (hj ▸ hu) u rfl hU
        omega
      have hZ : 10 ≤ weight z := by
        rcases horigin with hL | hR
        · exact WalkingCat.q54_minimal_z_left z hz hL hmin
        · exact WalkingCat.q54_minimal_z_right z hz hR hmin
      omega
  exact aux _ v rfl hv

theorem _root_.solution : HasParameters q54A q54B 54 2 10 := by
  apply distanceCertificate q54A q54B 54 2 10 26 rfl rfl (by decide) (by decide) checks logs
  · rw [matchX]
    exact rank_matX
  · exact matchX.trans matchChecks
  · rw [matchZ]
    exact orthogonal
  · rw [← Matrix.rank_submatrix _ finSumFinEquiv.symm (Equiv.refl (Fin 54)), matchFull, rank_matFull]
  · exact q54_lower
  · refine ⟨binaryRow 9007237909447479, ?_, ⟨0, ?_⟩, ?_⟩ <;> decide +kernel

end BBCode

#print axioms solution
