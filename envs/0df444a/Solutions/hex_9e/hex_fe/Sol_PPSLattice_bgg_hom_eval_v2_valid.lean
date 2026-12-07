-- Prove2me | solution 1 for PPSLattice.bgg_hom_eval_v2_valid
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:21:58.761272+00:00
-- url     : https://prove2.me/submissions/96a7acc0-dcee-4d67-aabc-1c1e322360df

import Mathlib
import Definitions.hex_79.hex_94.Def_PPSLattice_HomEval_Valid
import Definitions.hex_a5.hex_e0.Def_PPSLattice_BGGHomEvalV2

set_option autoImplicit false

namespace BGGV
open PPSLattice

theorem bits_sum (k v : ℕ) (hv : v < 2 ^ k) :
    ∑ t ∈ Finset.range k, (if v.testBit t then 2 ^ t else 0) = v := by
  induction k generalizing v with
  | zero => simp at hv; simp [hv]
  | succ k ih =>
    rw [Finset.sum_range_succ']
    have h2 : v / 2 < 2 ^ k := by
      rw [pow_succ] at hv; omega
    have := ih (v / 2) h2
    simp only [Nat.testBit_succ, pow_succ]
    have e : ∑ t ∈ Finset.range k, (if (v / 2).testBit t then 2 ^ t * 2 else 0) =
        2 * ∑ t ∈ Finset.range k, (if (v / 2).testBit t then 2 ^ t else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> ring
    rw [e, this, Nat.testBit_zero]
    by_cases h : v % 2 = 1
    · simp [h]; omega
    · simp [h]; omega

/-- `G · G⁻¹(P) = P`. -/
theorem gadget_mul_inv (q n m : ℕ) (hq : q.Prime) (hm : n * Nat.clog 2 q ≤ m) {c : ℕ}
    (P : Matrix (Fin n) (Fin c) (ZMod q)) : gadget q n m * gadgetInv q n m P = P := by
  set k := Nat.clog 2 q with hk
  have hk0 : 0 < k := Nat.clog_pos (by norm_num) hq.one_lt
  have hqk : q ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) q
  haveI : NeZero q := ⟨hq.ne_zero⟩
  ext i j
  rw [Matrix.mul_apply]
  let F : ℕ → ZMod q := fun r => if h : r < m then
      gadget q n m i ⟨r, h⟩ * gadgetInv q n m P ⟨r, h⟩ j else 0
  have h1 : ∑ r : Fin m, gadget q n m i r * gadgetInv q n m P r j = ∑ r : Fin m, F r :=
    Finset.sum_congr rfl fun r _ => by simp only [F, dif_pos r.isLt]
  have hik : i.val * k + k ≤ m := by
    have := i.isLt
    calc i.val * k + k = (i.val + 1) * k := by ring
      _ ≤ n * k := Nat.mul_le_mul_right _ this
      _ ≤ m := by rw [mul_comm] at hm; linarith [hm, Nat.mul_comm n k]
  have h2 : ∑ r ∈ Finset.range m, F r = ∑ r ∈ Finset.Ico (i.val * k) (i.val * k + k), F r := by
    symm
    refine Finset.sum_subset (fun r hr => ?_) (fun r hr hr' => ?_)
    · simp only [Finset.mem_Ico] at hr; simp only [Finset.mem_range]; omega
    · simp only [Finset.mem_range] at hr
      simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hr'
      simp only [F, dif_pos hr, gadget, Matrix.of_apply]
      rw [if_neg, zero_mul]
      rintro ⟨-, h⟩
      rw [← hk] at h
      have h3 := Nat.div_add_mod r k
      have h4 := Nat.mod_lt r hk0
      rw [h] at h3
      have e : k * i.val = i.val * k := Nat.mul_comm _ _
      rw [e] at h3
      generalize i.val * k = A at *
      omega
  have h3 : ∀ t < k, F (i.val * k + t) = (2 : ZMod q) ^ t *
      (if (P i j).val.testBit t then 1 else 0) := by
    intro t ht
    have hlt : i.val * k + t < m := by omega
    have hdiv : (i.val * k + t) / k = i.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk0, Nat.div_eq_of_lt ht, zero_add]
    have hmod : (i.val * k + t) % k = t := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
    have hkn : i.val * k + t < k * n := by
      have := i.isLt
      calc i.val * k + t < i.val * k + k := by omega
        _ = (i.val + 1) * k := by ring
        _ ≤ n * k := Nat.mul_le_mul_right _ this
        _ = k * n := Nat.mul_comm _ _
    simp only [F, dif_pos hlt, gadget, gadgetInv, Matrix.of_apply, ← hk]
    rw [dif_pos hkn, if_pos ⟨hkn, hdiv⟩, hmod]
    have hfin : (⟨(i.val * k + t) / k, Nat.div_lt_of_lt_mul hkn⟩ : Fin n) = i := Fin.ext hdiv
    rw [hfin]
  rw [h1, Fin.sum_univ_eq_sum_range F m, h2,
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  rw [Finset.sum_congr rfl fun t ht => h3 t (Finset.mem_range.1 ht)]
  have hv : (P i j).val < 2 ^ k := lt_of_lt_of_le (ZMod.val_lt (P i j)) hqk
  calc ∑ t ∈ Finset.range k, (2 : ZMod q) ^ t * (if (P i j).val.testBit t then 1 else 0)
      = ((∑ t ∈ Finset.range k, (if (P i j).val.testBit t then 2 ^ t else 0) : ℕ) : ZMod q) := by
        push_cast
        refine Finset.sum_congr rfl fun t _ => ?_
        split_ifs <;> simp
    _ = P i j := by rw [bits_sum k _ hv, ZMod.natCast_zmod_val]

theorem cnorm_eq {q : ℕ} [NeZero q] (x : ZMod q) : cnorm x = x.valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min]; rfl

theorem cnorm_le_natAbs {q : ℕ} [NeZero q] (x : ZMod q) (z : ℤ) (hz : (z : ZMod q) = x) :
    cnorm x ≤ z.natAbs := by
  rw [cnorm_eq]
  exact ZMod.natAbs_min_of_le_div_two q _ _ (by rw [ZMod.coe_valMinAbs, hz])
    (ZMod.natAbs_valMinAbs_le x)

theorem cnorm_add {q : ℕ} [NeZero q] (a b : ZMod q) : cnorm (a + b) ≤ cnorm a + cnorm b := by
  have := cnorm_le_natAbs (a + b) (a.valMinAbs + b.valMinAbs)
    (by push_cast; simp)
  rw [cnorm_eq a, cnorm_eq b]; exact this.trans (Int.natAbs_add_le _ _)

theorem cnorm_mul {q : ℕ} [NeZero q] (a b : ZMod q) : cnorm (a * b) ≤ cnorm a * cnorm b := by
  have := cnorm_le_natAbs (a * b) (a.valMinAbs * b.valMinAbs)
    (by push_cast; simp)
  rw [cnorm_eq a, cnorm_eq b, ← Int.natAbs_mul]; exact this

theorem cnorm_neg {q : ℕ} [NeZero q] (a : ZMod q) : cnorm (-a) ≤ cnorm a := by
  have := cnorm_le_natAbs (-a) (-a.valMinAbs) (by push_cast; simp)
  rw [cnorm_eq a, ← Int.natAbs_neg]; exact this

theorem cnorm_zero {q : ℕ} [NeZero q] : cnorm (0 : ZMod q) = 0 := by
  rw [cnorm_eq, ZMod.valMinAbs_zero]; rfl

theorem cnorm_bit {q : ℕ} [NeZero q] (b : Bool) : cnorm (bggBit (q := q) b) ≤ 1 := by
  cases b
  · simp [bggBit, cnorm_zero]
  · have := cnorm_le_natAbs (1 : ZMod q) 1 (by simp)
    simpa [bggBit] using this

theorem cnorm_sum {q : ℕ} [NeZero q] {ι : Type*} (s : Finset ι) (f : ι → ZMod q) :
    cnorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, cnorm (f i) :=
  Finset.le_sum_of_subadditive cnorm cnorm_zero.le cnorm_add s f

theorem normInf_le {q a b : ℕ} (A : Matrix (Fin a) (Fin b) (ZMod q)) (K : ℕ)
    (h : ∀ i j, cnorm (A i j) ≤ K) : normInf A ≤ K :=
  Finset.sup_le fun p _ => h p.1 p.2

theorem le_normInf {q a b : ℕ} (A : Matrix (Fin a) (Fin b) (ZMod q)) (i : Fin a) (j : Fin b) :
    cnorm (A i j) ≤ normInf A :=
  Finset.le_sup (f := fun p : Fin a × Fin b => cnorm (A p.1 p.2)) (Finset.mem_univ (i, j))

theorem normInf_zero {q a b : ℕ} [NeZero q] : normInf (0 : Matrix (Fin a) (Fin b) (ZMod q)) = 0 :=
  le_antisymm (normInf_le _ 0 fun i j => by simp [cnorm_zero]) (Nat.zero_le _)

theorem foldl_inv2 {α β γ : Type*} (f : α → γ → α) (g : β → γ → β) (P : α → β → Prop)
    (hs : ∀ a b c, P a b → P (f a c) (g b c)) :
    ∀ (l : List γ) (a : α) (b : β), P a b → P (l.foldl f a) (l.foldl g b)
  | [], _, _, h => h
  | c :: l, a, b, h => foldl_inv2 f g P hs l _ _ (hs a b c h)

theorem getD_snoc {α : Type*} (l : List α) (a d : α) (i : ℕ) :
    (l ++ [a]).getD i d = if i < l.length then l.getD i d else if i = l.length then a else d := by
  by_cases h : i < l.length
  · rw [if_pos h, List.getD_append _ _ _ _ h]
  · rw [if_neg h, List.getD_append_right _ _ _ _ (not_lt.1 h)]
    by_cases h2 : i = l.length
    · subst h2; simp
    · rw [if_neg h2]
      have : 1 ≤ i - l.length := by omega
      rw [List.getD_eq_default]; simp; omega

theorem cnorm_gadgetInv (q n m : ℕ) [NeZero q] {c : ℕ} (P : Matrix (Fin n) (Fin c) (ZMod q))
    (r : Fin m) (j : Fin c) : cnorm (gadgetInv q n m P r j) ≤ 1 := by
  unfold gadgetInv
  simp only [Matrix.of_apply]
  split_ifs
  · simpa [bggBit] using cnorm_bit (q := q) true
  · simp [cnorm_zero]
  · simp [cnorm_zero]

def stepV2 (q n m ell : ℕ) (st : BGGFoldState q n m ell) (g : ℕ × ℕ) : BGGFoldState q n m ell :=
  { wireMatrices := st.wireMatrices ++
        [gadget q n m - (st.wireMatrices.getD g.1 0) * gadgetInv q n m (st.wireMatrices.getD g.2 0)]
    evalMatrices := st.evalMatrices ++
        [- (st.evalMatrices.getD g.1 0) * gadgetInv q n m (st.wireMatrices.getD g.2 0) -
          bggBit (q := q) (st.wireValues.getD g.1 false) • (st.evalMatrices.getD g.2 0)]
    wireValues := st.wireValues ++
      [!(st.wireValues.getD g.1 false && st.wireValues.getD g.2 false)] }

def dstep (ds : List ℕ) (g : ℕ × ℕ) : List ℕ := ds ++ [1 + max (ds.getD g.1 0) (ds.getD g.2 0)]

def Inv (q n m ell : ℕ) (B : Matrix (Fin n) (Fin (ell * m)) (ZMod q)) (x : List Bool)
    (st : BGGFoldState q n m ell) (ds : List ℕ) : Prop :=
  st.evalMatrices.length = st.wireMatrices.length ∧
  st.wireValues.length = st.wireMatrices.length ∧
  ds.length = st.wireMatrices.length ∧
  (∀ i, (B - kronG q n m ell x) * st.evalMatrices.getD i 0 =
      st.wireMatrices.getD i 0 - bggBit (q := q) (st.wireValues.getD i false) • gadget q n m) ∧
  (∀ i, normInf (st.evalMatrices.getD i 0) ≤ (m + 1) ^ (ds.getD i 0))

theorem nand_alg {q n m c : ℕ} (K : Matrix (Fin n) (Fin c) (ZMod q))
    (G Wa Wb : Matrix (Fin n) (Fin m) (ZMod q)) (Gi : Matrix (Fin m) (Fin m) (ZMod q))
    (Ha Hb : Matrix (Fin c) (Fin m) (ZMod q)) (va vb : Bool)
    (hGG : G * Gi = Wb)
    (ha : K * Ha = Wa - bggBit (q := q) va • G) (hb : K * Hb = Wb - bggBit (q := q) vb • G) :
    K * (-Ha * Gi - bggBit (q := q) va • Hb) =
      G - Wa * Gi - bggBit (q := q) (!(va && vb)) • G := by
  rw [Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_neg, ha, hb,
    Matrix.neg_mul, Matrix.sub_mul, Matrix.smul_mul, hGG]
  cases va <;> cases vb <;> simp [bggBit]

theorem step_inv (q n m ell : ℕ) (hq : q.Prime) (hm : n * Nat.clog 2 q ≤ m)
    (B : Matrix (Fin n) (Fin (ell * m)) (ZMod q)) (x : List Bool)
    (st : BGGFoldState q n m ell) (ds : List ℕ) (g : ℕ × ℕ) (h : Inv q n m ell B x st ds) :
    Inv q n m ell B x (stepV2 q n m ell st g) (dstep ds g) := by
  haveI : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨hl1, hl2, hl3, hv, hn⟩ := h
  refine ⟨by simp [stepV2, hl1], by simp [stepV2, hl2], by simp [dstep, stepV2, hl3], ?_, ?_⟩
  · intro i
    simp only [stepV2, getD_snoc, hl1, hl2]
    split_ifs with h1 h2
    · exact hv i
    · exact nand_alg _ _ _ _ _ _ _ _ _ (gadget_mul_inv q n m hq hm _) (hv g.1) (hv g.2)
    · simp [bggBit]
  · intro i
    simp only [stepV2, dstep, getD_snoc, hl1, hl3]
    split_ifs with h1 h2
    · exact hn i
    · set Ha := st.evalMatrices.getD g.1 0
      set Hb := st.evalMatrices.getD g.2 0
      set D := max (ds.getD g.1 0) (ds.getD g.2 0)
      have hA : normInf Ha ≤ (m + 1) ^ D :=
        (hn g.1).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
      have hB : normInf Hb ≤ (m + 1) ^ D :=
        (hn g.2).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
      refine normInf_le _ _ fun a b => ?_
      simp only [Matrix.sub_apply, Matrix.neg_mul, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul, sub_eq_add_neg]
      refine (cnorm_add _ _).trans ?_
      have e1 : cnorm (-(Ha * gadgetInv q n m (st.wireMatrices.getD g.2 0)) a b) ≤
          m * (m + 1) ^ D := by
        refine (cnorm_neg _).trans ?_
        rw [Matrix.mul_apply]
        refine (cnorm_sum _ _).trans ?_
        calc ∑ r : Fin m, cnorm (Ha a r * gadgetInv q n m (st.wireMatrices.getD g.2 0) r b)
            ≤ ∑ r : Fin m, (m + 1) ^ D := by
              refine Finset.sum_le_sum fun r _ => ?_
              refine (cnorm_mul _ _).trans ?_
              calc cnorm (Ha a r) * cnorm (gadgetInv q n m (st.wireMatrices.getD g.2 0) r b)
                  ≤ (m + 1) ^ D * 1 :=
                    Nat.mul_le_mul ((le_normInf Ha a r).trans hA) (cnorm_gadgetInv _ _ _ _ _ _)
                _ = (m + 1) ^ D := mul_one _
          _ = m * (m + 1) ^ D := by simp
      have e2 : cnorm (-(bggBit (q := q) (st.wireValues.getD g.1 false) * Hb a b)) ≤
          (m + 1) ^ D := by
        refine (cnorm_neg _).trans ((cnorm_mul _ _).trans ?_)
        calc cnorm (bggBit (q := q) (st.wireValues.getD g.1 false)) * cnorm (Hb a b)
            ≤ 1 * (m + 1) ^ D := Nat.mul_le_mul (cnorm_bit _) ((le_normInf Hb a b).trans hB)
          _ = (m + 1) ^ D := one_mul _
      calc _ ≤ m * (m + 1) ^ D + (m + 1) ^ D := Nat.add_le_add e1 e2
        _ = (m + 1) ^ (1 + D) := by ring
    · rw [normInf_zero]; exact Nat.zero_le _

def initV2 (q n m ell : ℕ) (B : Matrix (Fin n) (Fin (ell * m)) (ZMod q)) (x : List Bool) :
    BGGFoldState q n m ell :=
  { wireMatrices := List.ofFn (fun k : Fin ell => bggInputBlock q n m ell B k.val)
    evalMatrices := List.ofFn (fun k : Fin ell => bggSelector q ell m k.val)
    wireValues := x }

theorem ofFn_getD {α : Type*} {k : ℕ} (f : Fin k → α) (i : ℕ) (d : α) :
    (List.ofFn f).getD i d = if h : i < k then f ⟨i, h⟩ else d := by
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp
  · rw [List.getD_eq_default]; simp; omega

theorem init_inv (q n m ell : ℕ) (hq : q.Prime) (B : Matrix (Fin n) (Fin (ell * m)) (ZMod q))
    (x : List Bool) (hx : x.length = ell) :
    Inv q n m ell B x (initV2 q n m ell B x) (List.replicate ell 0) := by
  haveI : NeZero q := ⟨hq.ne_zero⟩
  refine ⟨by simp [initV2], by simp [initV2, hx], by simp [initV2], ?_, ?_⟩
  · intro i
    simp only [initV2, ofFn_getD]
    by_cases hi : i < ell
    · rw [dif_pos hi, dif_pos hi]
      ext a j
      rw [Matrix.mul_apply, Finset.sum_eq_single (finProdFinEquiv (⟨i, hi⟩, j))]
      · simp only [bggSelector, bggInputBlock, kronG, Matrix.of_apply, Matrix.sub_apply,
          Matrix.smul_apply, Equiv.symm_apply_apply, dif_pos hi, and_self, if_true, mul_one,
          smul_eq_mul, bggBit]
      · intro c _ hc
        have hne : finProdFinEquiv.symm c ≠ (⟨i, hi⟩, j) := by
          intro h; apply hc; rw [← h, Equiv.apply_symm_apply]
        simp only [bggSelector, Matrix.of_apply]
        rw [if_neg, mul_zero]
        rintro ⟨h1, h2⟩
        exact hne (Prod.ext (Fin.ext h1) h2)
      · simp
    · rw [dif_neg hi, dif_neg hi, List.getD_eq_default _ _ (by omega)]
      simp [bggBit]
  · intro i
    simp only [initV2, ofFn_getD]
    split_ifs with hi
    · refine (normInf_le _ 1 fun a b => ?_).trans (by simp)
      simp only [bggSelector, Matrix.of_apply]
      split_ifs
      · simpa [bggBit] using cnorm_bit (q := q) true
      · simp [cnorm_zero]
    · rw [normInf_zero]; exact Nat.zero_le _

theorem pow_bound (m d : ℕ) (hm : 2 ≤ m) : (m + 1) ^ d ≤ m ^ (2 * (d + 1)) := by
  calc (m + 1) ^ d ≤ (m ^ 2) ^ d := Nat.pow_le_pow_left (by nlinarith) d
    _ = m ^ (2 * d) := by rw [← pow_mul]
    _ ≤ m ^ (2 * (d + 1)) := Nat.pow_le_pow_right (by omega) (by omega)

end BGGV

open PPSLattice BGGV in
theorem solution : PPSLattice.bggHomEvalV2.Valid 2 := by
  intro q n m ell hq hm B f x hout hx
  haveI : NeZero q := ⟨hq.ne_zero⟩
  by_cases hn0 : n = 0
  · subst hn0
    have h0 : bggHomEvalV2.evalFX q 0 m ell B f x = 0 := by simp [bggHomEvalV2]
    rw [h0, normInf_zero]
    exact ⟨Matrix.ext fun a => a.elim0, Nat.zero_le _⟩
  obtain ⟨o, ho⟩ := List.length_eq_one_iff.1 hout
  have hinv := foldl_inv2 (stepV2 q n m ell) dstep (Inv q n m ell B x)
    (fun st ds g h => step_inv q n m ell hq hm B x st ds g h) f.gates
    (initV2 q n m ell B x) (List.replicate ell 0) (init_inv q n m ell hq B x hx)
  have hW := foldl_inv2 (stepV2 q n m ell)
    (fun ws g => ws ++ [gadget q n m - (ws.getD g.1 0) * gadgetInv q n m (ws.getD g.2 0)])
    (fun st ws => st.wireMatrices = ws) (fun st ws g h => by subst h; rfl) f.gates
    (initV2 q n m ell B x) _ rfl
  have hX := foldl_inv2 (stepV2 q n m ell)
    (fun ws g => ws ++ [!(ws.getD g.1 false && ws.getD g.2 false)])
    (fun st ws => st.wireValues = ws) (fun st ws g h => by subst h; rfl) f.gates
    (initV2 q n m ell B x) x rfl
  set st := f.gates.foldl (stepV2 q n m ell) (initV2 q n m ell B x)
  have hFX : bggHomEvalV2.evalFX q n m ell B f x = st.evalMatrices.getD o 0 := by
    simp only [bggHomEvalV2, if_neg hn0, ho, List.headD_cons]; rfl
  have hF : bggHomEvalV2.evalF q n m ell B f = st.wireMatrices.getD o 0 := by
    simp only [bggHomEvalV2, ho, List.headD_cons]; rw [hW]; rfl
  have hev : (f.eval x).headD false = st.wireValues.getD o false := by
    simp only [RestrictedDec.Circuit.eval, ho, List.map_cons, List.map_nil, List.headD_cons]
    rw [hX]
  rw [hFX, hF, hev]
  refine ⟨hinv.2.2.2.1 o, ?_⟩
  have hd : circDepth ell f = (wireDepths ell f).getD o 0 := by
    simp [circDepth, ho]
  have hds : wireDepths ell f = f.gates.foldl dstep (List.replicate ell 0) := rfl
  rw [hd, hds]
  have hN := hinv.2.2.2.2 o
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · interval_cases m
    · exact (normInf_le _ 0 fun a b => b.elim0).trans (Nat.zero_le _)
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
      have hc : Nat.clog 2 q ≤ 1 := by nlinarith
      have hq2 : q ≤ 2 := by
        have h1 := Nat.le_pow_clog (b := 2) (by norm_num) q
        have h2 : 2 ^ Nat.clog 2 q ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hc
        omega
      refine (normInf_le _ 1 fun a b => ?_).trans (by simp)
      rw [cnorm_eq]
      exact (ZMod.natAbs_valMinAbs_le _).trans (by omega)
  · exact hN.trans (pow_bound m _ hm2)
