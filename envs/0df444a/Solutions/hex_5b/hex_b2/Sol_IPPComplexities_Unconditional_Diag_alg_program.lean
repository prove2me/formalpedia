-- Prove2me | solution 1 for IPPComplexities.Unconditional.Diag.alg_program
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:19:07.178878+00:00
-- url     : https://prove2.me/submissions/40a89e47-9d75-440e-824b-4e368597fd38

import Definitions.hex_58.hex_da.Def_IPPComplexities_Unconditional_DiagLang
namespace IPPComplexities.Unconditional.Diag.Alg
open IPPComplexities.Unconditional.Diag
def seqs (p : IProg) : List IProg → IProg
  | [] => p
  | q :: qs => .seq p (seqs q qs)
def zeroRange (t : ℕ) : ℕ → List IProg
  | 0 => []
  | k + 1 => zeroRange t k ++ [.zero (t + k)]
def frame (s : ℕ → ℕ) (x val t k : ℕ) : ℕ → ℕ :=
  fun v => if v = x then val else if t ≤ v ∧ v < t + k then 0 else s v
def mSetc (x : ℕ) : ℕ → IProg
  | 0 => .zero x
  | c + 1 => .seq (mSetc x c) (.inc x)
def mAdd (x y z t : ℕ) : IProg :=
  seqs (.copy t y) [.copy (t+1) z, .rep (t+1) (.inc t), .copy x t, .zero t, .zero (t+1)]
def mSub (x y z t : ℕ) : IProg :=
  seqs (.copy t y) [.copy (t+1) z, .rep (t+1) (.dec t), .copy x t, .zero t, .zero (t+1)]
def mMul (x y z t : ℕ) : IProg :=
  seqs (.zero t) [.copy (t+1) y, .rep (t+1) (.rep z (.inc t)), .copy x t, .zero t, .zero (t+1)]
def mPow2 (x y t : ℕ) : IProg :=
  seqs (.zero t) [.inc t, .zero (t+2), .copy (t+1) y,
    .rep (t+1) (.seq (.copy (t+2) t) (.rep (t+2) (.inc t))),
    .copy x t, .zero t, .zero (t+1), .zero (t+2)]
def mHalve (x y t : ℕ) : IProg :=
  seqs (.zero t) [.zero (t+1), .copy (t+2) y,
    .rep (t+2) (.ifnz (t+1) (.seq (.inc t) (.zero (t+1))) (.inc (t+1))),
    .copy x t, .zero t, .zero (t+1), .zero (t+2)]
def mShr (x y i t : ℕ) : IProg :=
  seqs (.copy t y) [.copy (t+1) i, .rep (t+1) (mHalve t t (t+2)), .copy x t,
    .zero t, .zero (t+1), .zero (t+2), .zero (t+3), .zero (t+4)]
def mLt (x y z t : ℕ) : IProg :=
  seqs (mSub t z y (t+1)) [.ifnz t (mSetc x 1) (.zero x), .zero t, .zero (t+1), .zero (t+2)]
def mLe (x y z t : ℕ) : IProg :=
  seqs (mLt t z y (t+1)) [.ifnz t (.zero x) (mSetc x 1), .zero t, .zero (t+1), .zero (t+2),
    .zero (t+3)]
def mEq (x y z t : ℕ) : IProg :=
  seqs (mLt t y z (t+2)) [mLt (t+1) z y (t+2), .ifnz t (.zero x) (.ifnz (t+1) (.zero x) (mSetc x 1)),
    .zero t, .zero (t+1), .zero (t+2), .zero (t+3), .zero (t+4)]
def dmCore (y z t : ℕ) : IProg :=
  seqs (.zero (t+1)) [.zero (t+3), .copy t y, .copy (t+2) y,
    .ifnz z (.rep (t+2) (.seq (mLt (t+3) t z (t+4))
      (.ifnz (t+3) (.zero (t+3)) (.seq (mSub t t z (t+4)) (.inc (t+1))))))
      (.zero (t+1))]
def mDiv (x y z t : ℕ) : IProg := seqs (dmCore y z t) ([.copy x (t+1)] ++ zeroRange t 7)
def mMod (x y z t : ℕ) : IProg := seqs (dmCore y z t) ([.copy x t] ++ zeroRange t 7)
def mBit (x a i t : ℕ) : IProg :=
  seqs (mShr t a i (t+1)) ([mSetc (t+1) 2, mMod x t (t+1) (t+2)] ++ zeroRange t 9)
def mAnd (x y z : ℕ) : IProg := .ifnz y (.ifnz z (mSetc x 1) (.zero x)) (.zero x)
def mOr (x y z : ℕ) : IProg := .ifnz y (mSetc x 1) (.ifnz z (mSetc x 1) (.zero x))
def mNot (x y : ℕ) : IProg := .ifnz y (.zero x) (mSetc x 1)
namespace PMacro
open IPPComplexities.Unconditional.Diag
@[simp] theorem seqs_nil (p : IProg) : seqs p [] = p := rfl
@[simp] theorem seqs_cons (p q : IProg) (qs : List IProg) : seqs p (q :: qs) = .seq p (seqs q qs) := rfl
@[simp] theorem ex_seq (p q : IProg) (s : IState) : (IProg.seq p q).exec s = q.exec (p.exec s) := rfl
@[simp] theorem ex_zero (x : ℕ) (s : IState) : (IProg.zero x).exec s = (Function.update s.1 x 0, s.2) := rfl
@[simp] theorem ex_inc (x : ℕ) (s : IState) : (IProg.inc x).exec s = (Function.update s.1 x (s.1 x + 1), s.2) := rfl
@[simp] theorem ex_dec (x : ℕ) (s : IState) : (IProg.dec x).exec s = (Function.update s.1 x (s.1 x - 1), s.2) := rfl
@[simp] theorem ex_copy (x y : ℕ) (s : IState) : (IProg.copy x y).exec s = (Function.update s.1 x (s.1 y), s.2) := rfl
@[simp] theorem ex_rep (x : ℕ) (p : IProg) (s : IState) : (IProg.rep x p).exec s = p.exec^[s.1 x] s := rfl
@[simp] theorem ex_ifnz (x : ℕ) (p q : IProg) (s : IState) :
    (IProg.ifnz x p q).exec s = if s.1 x ≠ 0 then p.exec s else q.exec s := rfl
@[simp] theorem co_seq (p q : IProg) (s : IState) : (IProg.seq p q).cost s = p.cost s + q.cost (p.exec s) + 1 := rfl
@[simp] theorem co_zero (x : ℕ) (s : IState) : (IProg.zero x).cost s = s.1 x + 1 := rfl
@[simp] theorem co_inc (x : ℕ) (s : IState) : (IProg.inc x).cost s = 1 := rfl
@[simp] theorem co_dec (x : ℕ) (s : IState) : (IProg.dec x).cost s = 1 := rfl
@[simp] theorem co_copy (x y : ℕ) (s : IState) : (IProg.copy x y).cost s = s.1 x + s.1 y + 1 := rfl
@[simp] theorem co_rep (x : ℕ) (p : IProg) (s : IState) :
    (IProg.rep x p).cost s = s.1 x + 1 + ∑ i ∈ Finset.range (s.1 x), p.cost (p.exec^[i] s) := rfl
@[simp] theorem co_ifnz (x : ℕ) (p q : IProg) (s : IState) :
    (IProg.ifnz x p q).cost s = s.1 x + 1 + if s.1 x ≠ 0 then p.cost s else q.cost s := rfl
theorem zr7 (t : ℕ) : zeroRange t 7 = [.zero (t+0), .zero (t+1), .zero (t+2), .zero (t+3), .zero (t+4),
    .zero (t+5), .zero (t+6)] := rfl
theorem zr9 (t : ℕ) : zeroRange t 9 = [.zero (t+0), .zero (t+1), .zero (t+2), .zero (t+3), .zero (t+4),
    .zero (t+5), .zero (t+6), .zero (t+7), .zero (t+8)] := rfl
theorem iter_inc (t n : ℕ) (s : IState) :
    (IProg.inc t).exec^[n] s = (Function.update s.1 t (s.1 t + n), s.2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [add_assoc]
theorem iter_dec (t n : ℕ) (s : IState) :
    (IProg.dec t).exec^[n] s = (Function.update s.1 t (s.1 t - n), s.2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [Nat.sub_add_eq]
theorem iter_mul (t z n : ℕ) (h : z ≠ t) (s : IState) :
    (IProg.rep z (.inc t)).exec^[n] s = (Function.update s.1 t (s.1 t + n * s.1 z), s.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [ex_rep, iter_inc, Function.update_of_ne h, Function.update_self, Function.update_idem]
    congr 2; ring
theorem frame_x (f : ℕ → ℕ) (x val t k : ℕ) : frame f x val t k x = val := by simp [frame]
theorem frame_ne (f : ℕ → ℕ) (x val t k w : ℕ) (h1 : w ≠ x) (h2 : w < t ∨ t + k ≤ w) :
    frame f x val t k w = f w := by
  simp only [frame, if_neg h1]; rw [if_neg]; omega
theorem frame_in (f : ℕ → ℕ) (x val t k w : ℕ) (h1 : w ≠ x) (h2 : t ≤ w) (h3 : w < t + k) :
    frame f x val t k w = 0 := by
  simp only [frame, if_neg h1]; rw [if_pos]; omega
end PMacro
open PMacro
theorem mSetc_exec (x c : ℕ) (s : IState) :
    (mSetc x c).exec s = (Function.update s.1 x c, s.2) := by
  induction c with
  | zero => rfl
  | succ c ih => simp [mSetc, ih]
theorem mAdd_exec (x y z t : ℕ) (hx : x < t) (hy : y < t) (hz : z < t) (s : IState) :
    (mAdd x y z t).exec s = (frame s.1 x (s.1 y + s.1 z) t 2, s.2) := by
  simp only [mAdd, seqs_cons, seqs_nil, ex_seq, ex_copy, ex_rep, ex_zero, iter_inc]
  refine Prod.ext (funext fun v => ?_) rfl
  simp only [frame, Function.update_apply]
  split_ifs <;> omega
theorem mSub_exec (x y z t : ℕ) (hx : x < t) (hy : y < t) (hz : z < t) (s : IState) :
    (mSub x y z t).exec s = (frame s.1 x (s.1 y - s.1 z) t 2, s.2) := by
  simp only [mSub, seqs_cons, seqs_nil, ex_seq, ex_copy, ex_rep, ex_zero, iter_dec]
  refine Prod.ext (funext fun v => ?_) rfl
  simp only [frame, Function.update_apply]
  split_ifs <;> omega
theorem mMul_exec (x y z t : ℕ) (hx : x < t) (hy : y < t) (hz : z < t) (s : IState) :
    (mMul x y z t).exec s = (frame s.1 x (s.1 y * s.1 z) t 2, s.2) := by
  simp only [mMul, seqs_cons, seqs_nil, ex_seq, ex_copy, ex_rep, ex_zero, iter_mul t z _ (by omega)]
  refine Prod.ext (funext fun v => ?_) rfl
  simp only [frame, Function.update_apply]
  split_ifs <;> omega
theorem PMacro.iter_pow2 (t n : ℕ) (f : ℕ → ℕ) (l : List Bool) (h1 : f t = 1) (h2 : f (t+2) = 0) :
    (IProg.seq (.copy (t+2) t) (.rep (t+2) (.inc t))).exec^[n] (f, l) =
      (Function.update (Function.update f t (2 ^ n)) (t+2) (2 ^ n / 2), l) := by
  induction n with
  | zero =>
    refine Prod.ext (funext fun v => ?_) rfl
    simp only [Function.iterate_zero, id, Function.update_apply]
    split_ifs <;> simp_all
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [ex_seq, ex_copy, ex_rep, iter_inc]
    refine Prod.ext (funext fun v => ?_) rfl
    have e1 : 2 ^ (n+1) = 2 * 2 ^ n := by rw [pow_succ]; ring
    simp only [Function.update_apply]
    split_ifs <;> omega
theorem PMacro.iter_halve (t n : ℕ) (f : ℕ → ℕ) (l : List Bool) (h1 : f (t+1) = 0) :
    (IProg.ifnz (t+1) (.seq (.inc t) (.zero (t+1))) (.inc (t+1))).exec^[n] (f, l) =
      (Function.update (Function.update f t (f t + n / 2)) (t+1) (n % 2), l) := by
  induction n with
  | zero =>
    refine Prod.ext (funext fun v => ?_) rfl
    simp only [Function.iterate_zero, id, Function.update_apply]
    split_ifs <;> simp_all
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [ex_seq, ex_inc, ex_zero, ex_ifnz, Function.update_self]
    split_ifs with hc <;> refine Prod.ext (funext fun v => ?_) rfl <;>
      simp only [Function.update_apply] <;> split_ifs <;> omega
theorem mPow2_exec (x y t : ℕ) (hx : x < t) (hy : y < t) (s : IState) :
    (mPow2 x y t).exec s = (frame s.1 x (2 ^ s.1 y) t 3, s.2) := by
  simp only [mPow2, seqs_cons, seqs_nil, ex_seq, ex_copy, ex_rep, ex_zero, ex_inc]
  rw [iter_pow2]
  · refine Prod.ext (funext fun v => ?_) rfl
    simp only [frame, Function.update_apply]
    split_ifs <;> omega
  · simp
  · simp
theorem mHalve_exec (x y t : ℕ) (hx : x < t) (hy : y < t) (s : IState) :
    (mHalve x y t).exec s = (frame s.1 x (s.1 y / 2) t 3, s.2) := by
  simp only [mHalve, seqs_cons, seqs_nil, ex_seq, ex_copy, ex_rep, ex_zero]
  rw [iter_halve]
  · refine Prod.ext (funext fun v => ?_) rfl
    simp only [frame, Function.update_apply]
    split_ifs <;> omega
  · simp
theorem PMacro.iter_shr (t n : ℕ) (s : IState) :
    (mHalve t t (t+2)).exec^[n] s = if n = 0 then s else (frame s.1 t (s.1 t / 2 ^ n) (t+2) 3, s.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, mHalve_exec t t (t+2) (by omega) (by omega)]
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, if_false, Nat.add_one_ne_zero]
      refine Prod.ext (funext fun v => ?_) rfl
      simp only [frame]
      split_ifs <;> first | omega | (simp [Nat.div_div_eq_div_mul, pow_succ]) 
theorem mShr_exec (x y i t : ℕ) (hx : x < t) (hy : y < t) (hi : i < t) (s : IState) :
    (mShr x y i t).exec s = (frame s.1 x (s.1 y / 2 ^ s.1 i) t 5, s.2) := by
  simp only [mShr, seqs_cons, seqs_nil, ex_seq, ex_copy, ex_rep, ex_zero, iter_shr, Function.update_self]
  simp (disch := omega) only [frame_x, frame_ne, frame_in, Function.update_self, Function.update_of_ne]
  split_ifs <;> (refine Prod.ext (funext fun v => ?_) rfl; simp only [frame, Function.update_apply]
                 split_ifs <;> first | omega | simp_all)
theorem mLt_exec (x y z t : ℕ) (hx : x < t) (hy : y < t) (hz : z < t) (s : IState) :
    (mLt x y z t).exec s = (frame s.1 x (if s.1 y < s.1 z then 1 else 0) t 3, s.2) := by
  simp only [mLt, seqs_cons, seqs_nil, ex_seq, ex_zero, ex_ifnz,
    mSub_exec t z y (t+1) (by omega) (by omega) (by omega), mSetc_exec]
  simp (disch := omega) only [frame_x, frame_ne, frame_in, Function.update_self, Function.update_of_ne]
  split_ifs <;> (refine Prod.ext (funext fun v => ?_) rfl; simp only [frame, Function.update_apply]
                 split_ifs <;> first | omega | simp_all)
theorem mLe_exec (x y z t : ℕ) (hx : x < t) (hy : y < t) (hz : z < t) (s : IState) :
    (mLe x y z t).exec s = (frame s.1 x (if s.1 y ≤ s.1 z then 1 else 0) t 4, s.2) := by
  simp only [mLe, seqs_cons, seqs_nil, ex_seq, ex_zero, ex_ifnz,
    mLt_exec t z y (t+1) (by omega) (by omega) (by omega), mSetc_exec]
  simp (disch := omega) only [frame_x, frame_ne, frame_in, Function.update_self, Function.update_of_ne]
  split_ifs <;> (refine Prod.ext (funext fun v => ?_) rfl; simp only [frame, Function.update_apply]
                 split_ifs <;> first | omega | simp_all)
theorem mEq_exec (x y z t : ℕ) (hx : x < t) (hy : y < t) (hz : z < t) (s : IState) :
    (mEq x y z t).exec s = (frame s.1 x (if s.1 y = s.1 z then 1 else 0) t 5, s.2) := by
  simp only [mEq, seqs_cons, seqs_nil, ex_seq, ex_zero, ex_ifnz,
    mLt_exec t y z (t+2) (by omega) (by omega) (by omega),
    mLt_exec (t+1) z y (t+2) (by omega) (by omega) (by omega), mSetc_exec]
  simp (disch := omega) only [frame_x, frame_ne, frame_in, Function.update_self, Function.update_of_ne]
  by_cases h1 : s.1 y < s.1 z <;> by_cases h2 : s.1 z < s.1 y <;>
    simp only [h1, h2, if_true, if_false, ne_eq, one_ne_zero, not_true, not_false_eq_true] <;>
    (try omega) <;>
    (refine Prod.ext (funext fun v => ?_) rfl; simp only [frame, Function.update_apply]
     split_ifs <;> omega)
theorem mAnd_exec (x y z : ℕ) (s : IState) :
    (mAnd x y z).exec s =
      (Function.update s.1 x (if s.1 y ≠ 0 ∧ s.1 z ≠ 0 then 1 else 0), s.2) := by
  simp only [mAnd, ex_ifnz, ex_zero, mSetc_exec]
  split_ifs <;> simp_all
theorem mOr_exec (x y z : ℕ) (s : IState) :
    (mOr x y z).exec s =
      (Function.update s.1 x (if s.1 y ≠ 0 ∨ s.1 z ≠ 0 then 1 else 0), s.2) := by
  simp only [mOr, ex_ifnz, ex_zero, mSetc_exec]
  split_ifs <;> simp_all
theorem mNot_exec (x y : ℕ) (s : IState) :
    (mNot x y).exec s = (Function.update s.1 x (if s.1 y = 0 then 1 else 0), s.2) := by
  simp only [mNot, ex_ifnz, ex_zero, mSetc_exec]
  split_ifs <;> simp_all
namespace PMacro
def dmBody (t z : ℕ) : IProg :=
  .seq (mLt (t+3) t z (t+4)) (.ifnz (t+3) (.zero (t+3)) (.seq (mSub t t z (t+4)) (.inc (t+1))))
theorem dmCore_eq (y z t : ℕ) : dmCore y z t = seqs (.zero (t+1)) [.zero (t+3), .copy t y, .copy (t+2) y,
    .ifnz z (.rep (t+2) (dmBody t z)) (.zero (t+1))] := rfl
theorem body_exec (t z : ℕ) (hz : z < t) (f : ℕ → ℕ) (l : List Bool) :
    (dmBody t z).exec (f, l) = (Function.update (Function.update (frame f (t+3) 0 (t+4) 3) t
      (if f t < f z then f t else f t - f z)) (t+1)
      (if f t < f z then f (t+1) else f (t+1) + 1), l) := by
  simp only [dmBody, ex_seq, ex_ifnz, ex_zero, ex_inc, mLt_exec (t+3) t z (t+4) (by omega) (by omega) (by omega),
    mSub_exec t t z (t+4) (by omega) (by omega) (by omega)]
  simp (disch := omega) only [frame_x, frame_ne, frame_in, Function.update_self, Function.update_of_ne]
  by_cases h : f t < f z <;>
    simp only [h, if_true, if_false, ne_eq, one_ne_zero, not_true, not_false_eq_true] <;>
    (refine Prod.ext (funext fun v => ?_) rfl; simp only [frame, Function.update_apply]
     split_ifs <;> first | omega | (subst_vars; omega))
theorem upd7 (g : ℕ → ℕ) (t : ℕ) : Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update g t 0) (t+1) 0) (t+2) 0) (t+3) 0) (t+4) 0) (t+5) 0)
    (t+6) 0 = fun v => if t ≤ v ∧ v < t + 7 then 0 else g v := by
  funext v; simp only [Function.update_apply]; split_ifs <;> omega
theorem upd9 (g : ℕ → ℕ) (t : ℕ) : Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update (Function.update g t 0) (t+1) 0)
    (t+2) 0) (t+3) 0) (t+4) 0) (t+5) 0) (t+6) 0) (t+7) 0) (t+8) 0 =
    fun v => if t ≤ v ∧ v < t + 9 then 0 else g v := by
  funext v; simp only [Function.update_apply]; split_ifs <;> omega
theorem iter_inv {g : IState → IState} (P : ℕ → IState → Prop) (s : IState) (h0 : P 0 s)
    (hs : ∀ k st, P k st → P (k+1) (g st)) (n : ℕ) : P n (g^[n] s) := by
  induction n with
  | zero => exact h0
  | succ n ih => rw [Function.iterate_succ_apply']; exact hs n _ ih
def DmInv (t z : ℕ) (f : ℕ → ℕ) (l : List Bool) (n : ℕ) (st : IState) : Prop :=
  st.2 = l ∧ st.1 t = f t - min n (f t / f z) * f z ∧ st.1 (t+1) = min n (f t / f z) ∧
    (∀ w, w ≠ t → w ≠ t+1 → (w < t+3 ∨ t+7 ≤ w) → st.1 w = f w) ∧
    (∀ w, t+3 ≤ w → w < t+7 → st.1 w ≤ f w)
theorem dm_loop (t z : ℕ) (hz : z < t) (f : ℕ → ℕ) (l : List Bool) (hZ : f z ≠ 0) (h1 : f (t+1) = 0)
    (n : ℕ) : DmInv t z f l n ((dmBody t z).exec^[n] (f, l)) := by
  refine iter_inv (DmInv t z f l) (f, l) ?_ ?_ n
  · refine ⟨rfl, by simp, by simp [h1], fun w _ _ _ => rfl, fun w _ _ => le_refl _⟩
  · rintro k ⟨g, l'⟩ ⟨h2, ht, ht1, hfr, hle⟩
    simp only at h2 ht ht1 hfr hle
    subst h2
    rw [body_exec t z hz]
    have hgz : g z = f z := hfr z (by omega) (by omega) (by omega)
    have hZpos : 0 < f z := Nat.pos_of_ne_zero hZ
    have hmod := Nat.div_add_mod' (f t) (f z)
    have hlt := Nat.mod_lt (f t) hZpos
    have a2 : f t / f z * f z ≤ f t := Nat.div_mul_le_self _ _
    have e : (k+1) * f z = k * f z + f z := by ring
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
      rw [hgz]
      rcases Nat.lt_or_ge k (f t / f z) with h | h
      · have a1 : (k+1) * f z ≤ f t / f z * f z := Nat.mul_le_mul_right _ h
        rw [Nat.min_eq_left (by omega)] at ht; rw [Nat.min_eq_left (by omega), if_neg (by omega)]
        omega
      · rw [Nat.min_eq_right h] at ht; rw [Nat.min_eq_right (by omega), if_pos (by omega)]
        omega
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
      rw [hgz]
      rcases Nat.lt_or_ge k (f t / f z) with h | h
      · have a1 : (k+1) * f z ≤ f t / f z * f z := Nat.mul_le_mul_right _ h
        rw [Nat.min_eq_left (by omega)] at ht ht1; rw [Nat.min_eq_left (by omega), if_neg (by omega)]
        omega
      · rw [Nat.min_eq_right h] at ht ht1; rw [Nat.min_eq_right (by omega), if_pos (by omega)]
        omega
    · intro w hw1 hw2 hw3
      simp only
      rw [Function.update_of_ne hw2, Function.update_of_ne hw1,
        frame_ne _ _ _ _ _ _ (by omega) (by omega)]
      exact hfr w hw1 hw2 hw3
    · intro w hw1 hw2
      simp only
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      by_cases hw : w = t+3
      · subst hw; rw [frame_x]; exact Nat.zero_le _
      · rw [frame_in _ _ _ _ _ _ hw (by omega) (by omega)]; exact Nat.zero_le _
theorem dmCore_spec (y z t : ℕ) (hy : y < t) (hz : z < t) (s : IState) :
    ((dmCore y z t).exec s).2 = s.2 ∧ ((dmCore y z t).exec s).1 t = s.1 y % s.1 z ∧
    ((dmCore y z t).exec s).1 (t+1) = s.1 y / s.1 z ∧
    (∀ w, (w < t ∨ t + 7 ≤ w) → ((dmCore y z t).exec s).1 w = s.1 w) ∧
    (∀ w, t + 2 ≤ w → w < t + 7 → ((dmCore y z t).exec s).1 w ≤ s.1 y + s.1 w) := by
  rw [dmCore_eq]
  simp only [seqs_cons, seqs_nil, ex_seq, ex_zero, ex_copy, ex_ifnz, ex_rep]
  simp (disch := omega) only [Function.update_self, Function.update_of_ne]
  split_ifs with hz0
  · obtain ⟨h2, ht, ht1, hfr, hle⟩ := dm_loop t z hz (Function.update (Function.update (Function.update
      (Function.update s.1 (t+1) 0) (t+3) 0) t (s.1 y)) (t+2) (s.1 y)) s.2
      (by simp (disch := omega) only [Function.update_self, Function.update_of_ne]; exact hz0)
      (by simp (disch := omega) only [Function.update_self, Function.update_of_ne]) (s.1 y)
    simp (disch := omega) only [Function.update_self, Function.update_of_ne] at ht ht1
    have hq : s.1 y / s.1 z ≤ s.1 y := Nat.div_le_self _ _
    rw [Nat.min_eq_right hq] at ht ht1
    have hmod := Nat.div_add_mod' (s.1 y) (s.1 z)
    refine ⟨h2, by omega, ht1, ?_, ?_⟩
    · intro w hw
      rw [hfr w (by omega) (by omega) (by omega)]
      simp (disch := omega) only [Function.update_of_ne]
    · intro w hw1 hw2
      by_cases hw : w = t + 2
      · subst hw
        rw [hfr _ (by omega) (by omega) (by omega)]
        simp only [Function.update_self]; omega
      · have := hle w (by omega) hw2
        revert this
        simp only [Function.update_apply]
        split_ifs <;> omega
  · simp only [not_not] at hz0
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne, hz0, Nat.mod_zero]
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne, hz0, Nat.div_zero]
    · intro w hw
      simp only [Function.update_apply]
      split_ifs <;> omega
    · intro w hw1 hw2
      simp only [Function.update_apply]
      split_ifs <;> omega
end PMacro
theorem mDiv_exec (x y z t : ℕ) (hx : x < t) (hy : y < t) (hz : z < t) (s : IState) :
    (mDiv x y z t).exec s = (frame s.1 x (s.1 y / s.1 z) t 7, s.2) := by
  simp only [mDiv, zr7, List.cons_append, List.nil_append, seqs_cons, seqs_nil, ex_seq, ex_copy, ex_zero, add_zero, upd7]
  obtain ⟨h2, ht, ht1, hfr, -⟩ := dmCore_spec y z t hy hz s
  generalize (dmCore y z t).exec s = st at h2 ht ht1 hfr
  refine Prod.ext (funext fun v => ?_) h2
  simp only [frame, Function.update_apply]
  split_ifs <;> first | omega | (have := hfr v (by omega); omega)
theorem mMod_exec (x y z t : ℕ) (hx : x < t) (hy : y < t) (hz : z < t) (s : IState) :
    (mMod x y z t).exec s = (frame s.1 x (s.1 y % s.1 z) t 7, s.2) := by
  simp only [mMod, zr7, List.cons_append, List.nil_append, seqs_cons, seqs_nil, ex_seq, ex_copy, ex_zero, add_zero, upd7]
  obtain ⟨h2, ht, ht1, hfr, -⟩ := dmCore_spec y z t hy hz s
  generalize (dmCore y z t).exec s = st at h2 ht ht1 hfr
  refine Prod.ext (funext fun v => ?_) h2
  simp only [frame, Function.update_apply]
  split_ifs <;> first | omega | (have := hfr v (by omega); omega)
theorem mBit_exec (x a i t : ℕ) (hx : x < t) (ha : a < t) (hi : i < t) (s : IState) :
    (mBit x a i t).exec s = (frame s.1 x (bit (s.1 a) (s.1 i)) t 9, s.2) := by
  simp only [mBit, zr9, List.cons_append, List.nil_append, seqs_cons, seqs_nil, ex_seq, ex_zero, mSetc_exec,
    mShr_exec t a i (t+1) (by omega) (by omega) (by omega),
    mMod_exec x t (t+1) (t+2) (by omega) (by omega) (by omega), add_zero, upd9]
  simp (disch := omega) only [frame_x, frame_ne, frame_in, Function.update_self, Function.update_of_ne]
  refine Prod.ext (funext fun v => ?_) rfl
  simp only [frame, Function.update_apply, bit]
  split_ifs <;> first | omega | (subst_vars; omega)
end IPPComplexities.Unconditional.Diag.Alg
namespace IPPComplexities.Unconditional.Diag.Alg
open IPPComplexities.Unconditional.Diag
open PMacro
def TB (s : ℕ → ℕ) (t k B : ℕ) : Prop := ∀ v, t ≤ v → v < t + k → s v ≤ B
namespace PMacro
theorem mSetc_cost_eq (x c : ℕ) (s : IState) : (mSetc x c).cost s = s.1 x + 1 + 2 * c := by
  induction c generalizing s with
  | zero => rfl
  | succ c ih =>
    simp only [mSetc, co_seq, co_inc, ih]; ring
theorem sum_le_const (n C : ℕ) (f : ℕ → ℕ) (h : ∀ i < n, f i ≤ C) :
    ∑ i ∈ Finset.range n, f i ≤ n * C := by
  have := Finset.sum_le_card_nsmul (Finset.range n) f C (fun i hi => h i (Finset.mem_range.mp hi))
  simpa using this
theorem geom2 (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
theorem mAdd_tight (x y z t : ℕ) (hx : x < t) (hy : y < t) (hz : z < t) (s : IState) (B : ℕ)
    (hxB : s.1 x ≤ B) (hyB : s.1 y ≤ B) (hzB : s.1 z ≤ B) (htB : TB s.1 t 2 B)
    (hv : s.1 y + s.1 z ≤ B) : (mAdd x y z t).cost s ≤ 10 * B + 11 := by
  simp only [mAdd, seqs_cons, seqs_nil, co_seq, ex_seq, co_copy, co_rep, co_inc, co_zero, ex_copy, ex_rep,
    ex_zero, iter_inc, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  simp (disch := omega) only [Function.update_self, Function.update_of_ne]
  have h1 := htB t (by omega) (by omega); have h2 := htB (t+1) (by omega) (by omega)
  omega
theorem mSub_tight (x y z t : ℕ) (hx : x < t) (hy : y < t) (hz : z < t) (s : IState) (B : ℕ)
    (hxB : s.1 x ≤ B) (hyB : s.1 y ≤ B) (hzB : s.1 z ≤ B) (htB : TB s.1 t 2 B) :
    (mSub x y z t).cost s ≤ 10 * B + 11 := by
  simp only [mSub, seqs_cons, seqs_nil, co_seq, ex_seq, co_copy, co_rep, co_dec, co_zero, ex_copy, ex_rep,
    ex_zero, iter_dec, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  simp (disch := omega) only [Function.update_self, Function.update_of_ne]
  have h1 := htB t (by omega) (by omega); have h2 := htB (t+1) (by omega) (by omega)
  omega
end PMacro
theorem mSetc_cost (x c : ℕ) (s : IState) (B : ℕ) (hx : s.1 x ≤ B) (hc : c ≤ B) :
    (mSetc x c).cost s ≤ 4 * (B + 1) := by
  rw [mSetc_cost_eq]; omega
theorem mAdd_cost (x y z t : ℕ) (hx : x < t) (hy : y < t) (hz : z < t) (s : IState) (B : ℕ)
    (hxB : s.1 x ≤ B) (hyB : s.1 y ≤ B) (hzB : s.1 z ≤ B) (htB : TB s.1 t 2 B)
    (hv : s.1 y + s.1 z ≤ B) : (mAdd x y z t).cost s ≤ 20 * (B + 1) := by
  have := mAdd_tight x y z t hx hy hz s B hxB hyB hzB htB hv; omega
theorem mSub_cost (x y z t : ℕ) (hx : x < t) (hy : y < t) (hz : z < t) (s : IState) (B : ℕ)
    (hxB : s.1 x ≤ B) (hyB : s.1 y ≤ B) (hzB : s.1 z ≤ B) (htB : TB s.1 t 2 B) :
    (mSub x y z t).cost s ≤ 20 * (B + 1) := by
  have := mSub_tight x y z t hx hy hz s B hxB hyB hzB htB; omega
theorem mMul_cost (x y z t : ℕ) (hx : x < t) (hy : y < t) (hz : z < t) (s : IState) (B : ℕ)
    (hxB : s.1 x ≤ B) (hyB : s.1 y ≤ B) (hzB : s.1 z ≤ B) (htB : TB s.1 t 2 B)
    (hv : s.1 y * s.1 z ≤ B) : (mMul x y z t).cost s ≤ 20 * (B + 1) ^ 2 := by
  simp only [mMul, seqs_cons, seqs_nil, co_seq, ex_seq, co_copy, co_rep, co_inc, co_zero, ex_copy, ex_rep,
    ex_zero, iter_mul t z _ (by omega : z ≠ t), iter_inc, Finset.sum_const, Finset.card_range, smul_eq_mul,
    mul_one]
  simp (disch := omega) only [Function.update_self, Function.update_of_ne, Finset.sum_const,
    Finset.card_range, smul_eq_mul, mul_one]
  have h1 := htB t (by omega) (by omega); have h2 := htB (t+1) (by omega) (by omega)
  have e : s.1 y * (s.1 z + 1 + s.1 z) = 2 * (s.1 y * s.1 z) + s.1 y := by ring
  have e2 : (B + 1) ^ 2 = B * B + 2 * B + 1 := by ring
  rw [e, e2]
  omega
namespace PMacro
theorem pow2_body_cost (t i : ℕ) (f : ℕ → ℕ) (l : List Bool) :
    (IProg.seq (.copy (t+2) t) (.rep (t+2) (.inc t))).cost
      (Function.update (Function.update f t (2 ^ i)) (t+2) (2 ^ i / 2), l) ≤ 4 * 2 ^ i + 3 := by
  simp only [co_seq, co_copy, co_rep, co_inc, ex_copy, Finset.sum_const, Finset.card_range, smul_eq_mul,
    mul_one]
  simp (disch := omega) only [Function.update_self, Function.update_of_ne]
  omega
end PMacro
theorem PMacro.pow2_loop_cost (t : ℕ) (st : IState) (h1 : st.1 t = 1) (h2 : st.1 (t+2) = 0) :
    (IProg.rep (t+1) (IProg.seq (.copy (t+2) t) (.rep (t+2) (.inc t)))).cost st ≤
      st.1 (t+1) + 1 + (4 * 2 ^ st.1 (t+1) + 3 * st.1 (t+1)) := by
  obtain ⟨f, l⟩ := st
  simp only at h1 h2
  simp only [co_rep]
  rw [Finset.sum_congr rfl (fun i _ => by rw [iter_pow2 _ _ _ _ h1 h2])]
  have : ∀ n, ∑ i ∈ Finset.range n, (IProg.seq (.copy (t+2) t) (.rep (t+2) (.inc t))).cost
      (Function.update (Function.update f t (2 ^ i)) (t+2) (2 ^ i / 2), l) ≤ 4 * (2 ^ n) + 3 * n := by
    intro n
    calc _ ≤ ∑ i ∈ Finset.range n, (4 * 2 ^ i + 3) := Finset.sum_le_sum (fun i _ => pow2_body_cost _ _ _ _)
      _ = 4 * (∑ i ∈ Finset.range n, 2 ^ i) + 3 * n := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [mul_comm]
      _ ≤ 4 * 2 ^ n + 3 * n := by have := geom2 n; omega
  have := this (f (t+1))
  omega
theorem mPow2_cost (x y t : ℕ) (hx : x < t) (hy : y < t) (s : IState) (B : ℕ)
    (hxB : s.1 x ≤ B) (htB : TB s.1 t 3 B) (hv : 2 ^ s.1 y ≤ B) :
    (mPow2 x y t).cost s ≤ 40 * (B + 1) := by
  simp only [mPow2, seqs_cons, seqs_nil, co_seq, ex_seq, co_copy, co_inc, co_zero, ex_copy, ex_rep,
    ex_zero, ex_inc]
  rw [iter_pow2 _ _ _ _ (by simp) (by simp)]
  generalize hR : (IProg.rep (t+1) _).cost _ = R
  have hRb := hR ▸ pow2_loop_cost t _ (by simp) (by simp)
  simp (disch := omega) only [Function.update_self, Function.update_of_ne] at hRb ⊢
  have h1 := htB t (by omega) (by omega); have h2 := htB (t+1) (by omega) (by omega)
  have h3 := htB (t+2) (by omega) (by omega)
  have hy2 : s.1 y < 2 ^ s.1 y := Nat.lt_two_pow_self
  have hd : 2 ^ s.1 y / 2 ≤ 2 ^ s.1 y := Nat.div_le_self _ _
  omega
theorem PMacro.halve_loop_cost (t : ℕ) (st : IState) (h1 : st.1 (t+1) = 0) :
    (IProg.rep (t+2) (IProg.ifnz (t+1) (.seq (.inc t) (.zero (t+1))) (.inc (t+1)))).cost st ≤
      st.1 (t+2) + 1 + st.1 (t+2) * 6 := by
  obtain ⟨f, l⟩ := st
  simp only at h1 ⊢
  simp only [co_rep]
  refine Nat.add_le_add_left (sum_le_const _ _ _ (fun i _ => ?_)) _
  rw [iter_halve _ _ _ _ h1]
  simp only [co_ifnz, co_seq, co_inc, co_zero, ex_inc]
  simp (disch := omega) only [Function.update_self, Function.update_of_ne]
  split_ifs <;> omega
theorem mHalve_cost (x y t : ℕ) (hx : x < t) (hy : y < t) (s : IState) (B : ℕ)
    (hxB : s.1 x ≤ B) (hyB : s.1 y ≤ B) (htB : TB s.1 t 3 B) :
    (mHalve x y t).cost s ≤ 40 * (B + 1) := by
  simp only [mHalve, seqs_cons, seqs_nil, co_seq, ex_seq, co_copy, co_zero, ex_copy, ex_rep, ex_zero]
  rw [iter_halve _ _ _ _ (by simp)]
  generalize hR : (IProg.rep (t+2) _).cost _ = R
  have hRb := hR ▸ halve_loop_cost t _ (by simp)
  simp (disch := omega) only [Function.update_self, Function.update_of_ne] at hRb ⊢
  have h1 := htB t (by omega) (by omega); have h2 := htB (t+1) (by omega) (by omega)
  have h3 := htB (t+2) (by omega) (by omega)
  have hm : s.1 y * 6 ≤ B * 6 := Nat.mul_le_mul_right _ hyB
  omega
theorem PMacro.shr_loop_cost (t : ℕ) (st : IState) (B : ℕ) (hB : st.1 t ≤ B) (htB : TB st.1 (t+2) 3 B) :
    (IProg.rep (t+1) (mHalve t t (t+2))).cost st ≤ st.1 (t+1) + 1 + st.1 (t+1) * (40 * (B + 1)) := by
  simp only [co_rep]
  refine Nat.add_le_add_left (sum_le_const _ _ _ (fun i _ => ?_)) _
  rw [iter_shr]
  split_ifs with h0
  · exact mHalve_cost t t (t+2) (by omega) (by omega) st B hB hB htB
  · have hd : st.1 t / 2 ^ i ≤ B := le_trans (Nat.div_le_self _ _) hB
    refine mHalve_cost t t (t+2) (by omega) (by omega) _ B ?_ ?_ ?_
    · simp only [frame_x]; exact hd
    · simp only [frame_x]; exact hd
    · intro v h1 h2; simp only; rw [frame_in _ _ _ _ _ _ (by omega) h1 h2]; exact Nat.zero_le _
theorem mShr_cost (x y i t : ℕ) (hx : x < t) (hy : y < t) (hi : i < t) (s : IState) (B : ℕ)
    (hxB : s.1 x ≤ B) (hyB : s.1 y ≤ B) (hiB : s.1 i ≤ B) (htB : TB s.1 t 5 B) :
    (mShr x y i t).cost s ≤ 100 * (B + 1) ^ 2 := by
  simp only [mShr, seqs_cons, seqs_nil, co_seq, ex_seq, co_copy, co_zero, ex_copy, ex_rep, ex_zero, iter_shr]
  generalize hR : (IProg.rep (t+1) _).cost _ = R
  have hRb := hR ▸ shr_loop_cost t _ B (by simp; exact hyB)
    (by intro v h1 h2; simp (disch := omega) only [Function.update_of_ne]; exact htB v (by omega) (by omega))
  simp (disch := omega) only [Function.update_self, Function.update_of_ne] at hRb ⊢
  have h1 := htB t (by omega) (by omega); have h2 := htB (t+1) (by omega) (by omega)
  have h3 := htB (t+2) (by omega) (by omega); have h4 := htB (t+3) (by omega) (by omega)
  have h5 := htB (t+4) (by omega) (by omega)
  have hm : s.1 i * (40 * (B + 1)) ≤ B * (40 * (B + 1)) := Nat.mul_le_mul_right _ hiB
  have e1 : B * (40 * (B + 1)) = 40 * (B * B) + 40 * B := by ring
  have e2 : 100 * (B + 1) ^ 2 = 100 * (B * B) + 200 * B + 100 := by ring
  have hd : s.1 y / 2 ^ s.1 i ≤ s.1 y := Nat.div_le_self _ _
  rw [e2]
  split_ifs with h0 <;>
    simp (disch := omega) only [frame_x, frame_ne, frame_in, Function.update_self, Function.update_of_ne] <;>
    omega
theorem PMacro.mLt_tight (x y z t : ℕ) (hx : x < t) (hy : y < t) (hz : z < t) (s : IState) (B : ℕ)
    (hxB : s.1 x ≤ B) (hyB : s.1 y ≤ B) (hzB : s.1 z ≤ B) (htB : TB s.1 t 3 B) :
    (mLt x y z t).cost s ≤ 16 * B + 24 := by
  have hS := mSub_tight t z y (t+1) (by omega) (by omega) (by omega) s B (htB t (by omega) (by omega))
    hzB hyB (fun v h1 h2 => htB v (by omega) (by omega))
  simp only [mLt, seqs_cons, seqs_nil, co_seq, ex_seq, co_ifnz, co_zero, ex_ifnz, ex_zero,
    mSub_exec t z y (t+1) (by omega) (by omega) (by omega), mSetc_exec, mSetc_cost_eq]
  have h1 := htB t (by omega) (by omega); have h2 := htB (t+1) (by omega) (by omega)
  have h3 := htB (t+2) (by omega) (by omega)
  split_ifs <;>
    simp (disch := omega) only [frame_x, frame_ne, frame_in, Function.update_self, Function.update_of_ne] at * <;>
    omega
theorem mLt_cost (x y z t : ℕ) (hx : x < t) (hy : y < t) (hz : z < t) (s : IState) (B : ℕ)
    (hxB : s.1 x ≤ B) (hyB : s.1 y ≤ B) (hzB : s.1 z ≤ B) (htB : TB s.1 t 3 B) :
    (mLt x y z t).cost s ≤ 40 * (B + 1) := by
  have := mLt_tight x y z t hx hy hz s B hxB hyB hzB htB; omega
theorem mLe_cost (x y z t : ℕ) (hx : x < t) (hy : y < t) (hz : z < t) (s : IState) (B : ℕ)
    (hxB : s.1 x ≤ B) (hyB : s.1 y ≤ B) (hzB : s.1 z ≤ B) (htB : TB s.1 t 4 B) :
    (mLe x y z t).cost s ≤ 60 * (B + 1) := by
  have hS := mLt_tight t z y (t+1) (by omega) (by omega) (by omega) s B (htB t (by omega) (by omega))
    hzB hyB (fun v h1 h2 => htB v (by omega) (by omega))
  simp only [mLe, seqs_cons, seqs_nil, co_seq, ex_seq, co_ifnz, co_zero, ex_ifnz, ex_zero,
    mLt_exec t z y (t+1) (by omega) (by omega) (by omega), mSetc_exec, mSetc_cost_eq]
  have h1 := htB t (by omega) (by omega); have h2 := htB (t+1) (by omega) (by omega)
  have h3 := htB (t+2) (by omega) (by omega); have h4 := htB (t+3) (by omega) (by omega)
  split_ifs <;>
    simp (disch := omega) only [frame_x, frame_ne, frame_in, Function.update_self, Function.update_of_ne] at * <;>
    omega
theorem mEq_cost (x y z t : ℕ) (hx : x < t) (hy : y < t) (hz : z < t) (s : IState) (B : ℕ)
    (hxB : s.1 x ≤ B) (hyB : s.1 y ≤ B) (hzB : s.1 z ≤ B) (htB : TB s.1 t 5 B) :
    (mEq x y z t).cost s ≤ 100 * (B + 1) := by
  have hS := mLt_tight t y z (t+2) (by omega) (by omega) (by omega) s B (htB t (by omega) (by omega))
    hyB hzB (fun v h1 h2 => htB v (by omega) (by omega))
  simp only [mEq, seqs_cons, seqs_nil, co_seq, ex_seq, co_ifnz, co_zero, ex_ifnz, ex_zero,
    mLt_exec t y z (t+2) (by omega) (by omega) (by omega),
    mLt_exec (t+1) z y (t+2) (by omega) (by omega) (by omega), mSetc_exec, mSetc_cost_eq]
  generalize hR : (mLt (t+1) z y (t+2)).cost _ = R
  have hRb := hR ▸ mLt_tight (t+1) z y (t+2) (by omega) (by omega) (by omega) _ B
    (by simp (disch := omega) only [frame_ne]; exact htB (t+1) (by omega) (by omega))
    (by simp (disch := omega) only [frame_ne]; exact hzB)
    (by simp (disch := omega) only [frame_ne]; exact hyB)
    (by intro v h1 h2; simp only; rw [frame_in _ _ _ _ _ _ (by omega) (by omega) (by omega)]; exact Nat.zero_le _)
  have h1 := htB t (by omega) (by omega); have h2 := htB (t+1) (by omega) (by omega)
  have h3 := htB (t+2) (by omega) (by omega); have h4 := htB (t+3) (by omega) (by omega)
  have h5 := htB (t+4) (by omega) (by omega)
  split_ifs <;>
    simp (disch := omega) only [frame_x, frame_ne, frame_in, Function.update_self, Function.update_of_ne] at * <;>
    omega
theorem mAnd_cost (x y z : ℕ) (s : IState) (B : ℕ)
    (hxB : s.1 x ≤ B) (hyB : s.1 y ≤ B) (hzB : s.1 z ≤ B) :
    (mAnd x y z).cost s ≤ 10 * (B + 1) := by
  simp only [mAnd, co_ifnz, co_zero, mSetc_cost_eq]
  split_ifs <;> omega
theorem mOr_cost (x y z : ℕ) (s : IState) (B : ℕ)
    (hxB : s.1 x ≤ B) (hyB : s.1 y ≤ B) (hzB : s.1 z ≤ B) :
    (mOr x y z).cost s ≤ 10 * (B + 1) := by
  simp only [mOr, co_ifnz, co_zero, mSetc_cost_eq]
  split_ifs <;> omega
theorem mNot_cost (x y : ℕ) (s : IState) (B : ℕ) (hxB : s.1 x ≤ B) (hyB : s.1 y ≤ B) :
    (mNot x y).cost s ≤ 10 * (B + 1) := by
  simp only [mNot, co_ifnz, co_zero, mSetc_cost_eq]
  split_ifs <;> omega
namespace PMacro
theorem dm_body_cost (t z : ℕ) (hz : z < t) (st : IState) (B : ℕ) (ht : st.1 t ≤ B) (hzB : st.1 z ≤ B)
    (h3 : ∀ w, t + 3 ≤ w → w < t + 7 → st.1 w ≤ B) : (dmBody t z).cost st ≤ 26 * B + 40 := by
  have hL := mLt_tight (t+3) t z (t+4) (by omega) (by omega) (by omega) st B (h3 (t+3) (by omega) (by omega))
    ht hzB (fun v h1 h2 => h3 v (by omega) (by omega))
  simp only [dmBody, co_seq, co_ifnz, co_zero, co_inc, mLt_exec (t+3) t z (t+4) (by omega) (by omega) (by omega)]
  generalize hR : (mSub t t z (t+4)).cost _ = R
  have hRb := hR ▸ mSub_tight t t z (t+4) (by omega) (by omega) (by omega) _ B
    (by simp (disch := omega) only [frame_ne]; exact ht)
    (by simp (disch := omega) only [frame_ne]; exact ht)
    (by simp (disch := omega) only [frame_ne]; exact hzB)
    (by intro v h1 h2; simp only; rw [frame_in _ _ _ _ _ _ (by omega) (by omega) (by omega)]; exact Nat.zero_le _)
  split_ifs <;>
    simp (disch := omega) only [frame_x, frame_ne, frame_in, Function.update_self, Function.update_of_ne] at * <;>
    omega
theorem dm_loop_cost (t z : ℕ) (hz : z < t) (f : ℕ → ℕ) (l : List Bool) (hZ : f z ≠ 0) (h1 : f (t+1) = 0)
    (B : ℕ) (hft : f t ≤ B) (hfz : f z ≤ B) (h3 : ∀ w, t + 3 ≤ w → w < t + 7 → f w ≤ B) :
    (IProg.rep (t+2) (dmBody t z)).cost (f, l) ≤ f (t+2) + 1 + f (t+2) * (26 * B + 40) := by
  simp only [co_rep]
  refine Nat.add_le_add_left (sum_le_const _ _ _ (fun i _ => ?_)) _
  obtain ⟨h2, ht, ht1, hfr, hle⟩ := dm_loop t z hz f l hZ h1 i
  refine dm_body_cost t z hz _ B ?_ ?_ ?_
  · rw [ht]; omega
  · rw [hfr z (by omega) (by omega) (by omega)]; exact hfz
  · intro w a b; exact le_trans (hle w a b) (h3 w a b)
theorem dmCore_tight (y z t : ℕ) (hy : y < t) (hz : z < t) (s : IState) (B : ℕ)
    (hyB : s.1 y ≤ B) (hzB : s.1 z ≤ B) (htB : TB s.1 t 7 B) :
    (dmCore y z t).cost s ≤ 26 * (B * B) + 50 * B + 20 := by
  rw [dmCore_eq]
  simp only [seqs_cons, seqs_nil, co_seq, ex_seq, co_zero, co_copy, co_ifnz, ex_zero, ex_copy]
  simp (disch := omega) only [Function.update_self, Function.update_of_ne]
  have h0 := htB t (by omega) (by omega); have h1 := htB (t+1) (by omega) (by omega)
  have h2 := htB (t+2) (by omega) (by omega); have h3 := htB (t+3) (by omega) (by omega)
  split_ifs with hz0
  · generalize hR : (IProg.rep (t+2) _).cost _ = R
    have hRb := hR ▸ dm_loop_cost t z hz _ s.2
      (by simp (disch := omega) only [Function.update_self, Function.update_of_ne]; exact hz0)
      (by simp (disch := omega) only [Function.update_self, Function.update_of_ne]) B
      (by simp (disch := omega) only [Function.update_self, Function.update_of_ne]; exact hyB)
      (by simp (disch := omega) only [Function.update_self, Function.update_of_ne]; exact hzB)
      (by intro w a b; simp only [Function.update_apply]
          split_ifs <;> first | omega | exact htB w (by omega) (by omega))
    simp (disch := omega) only [Function.update_self, Function.update_of_ne] at hRb
    have hm : s.1 y * (26 * B + 40) ≤ B * (26 * B + 40) := Nat.mul_le_mul_right _ hyB
    have e1 : B * (26 * B + 40) = 26 * (B * B) + 40 * B := by ring
    omega
  · omega
end PMacro
theorem mDiv_cost (x y z t : ℕ) (hx : x < t) (hy : y < t) (hz : z < t) (s : IState) (B : ℕ)
    (hxB : s.1 x ≤ B) (hyB : s.1 y ≤ B) (hzB : s.1 z ≤ B) (htB : TB s.1 t 7 B) :
    (mDiv x y z t).cost s ≤ 200 * (B + 1) ^ 2 := by
  have hD := dmCore_tight y z t hy hz s B hyB hzB htB
  obtain ⟨h2, ht, ht1, hfr, hle⟩ := dmCore_spec y z t hy hz s
  simp only [mDiv, zr7, List.cons_append, List.nil_append, seqs_cons, seqs_nil, co_seq, ex_seq, co_copy,
    co_zero, ex_copy, ex_zero, add_zero]
  simp (disch := omega) only [Function.update_self, Function.update_of_ne]
  have hxx := hfr x (Or.inl hx)
  have k2 := hle (t+2) (by omega) (by omega); have k3 := hle (t+3) (by omega) (by omega)
  have k4 := hle (t+4) (by omega) (by omega); have k5 := hle (t+5) (by omega) (by omega)
  have k6 := hle (t+6) (by omega) (by omega)
  have j2 := htB (t+2) (by omega) (by omega); have j3 := htB (t+3) (by omega) (by omega)
  have j4 := htB (t+4) (by omega) (by omega); have j5 := htB (t+5) (by omega) (by omega)
  have j6 := htB (t+6) (by omega) (by omega)
  have hm1 : s.1 y % s.1 z ≤ s.1 y := Nat.mod_le _ _
  have hm2 : s.1 y / s.1 z ≤ s.1 y := Nat.div_le_self _ _
  have e2 : 200 * (B + 1) ^ 2 = 200 * (B * B) + 400 * B + 200 := by ring
  omega
theorem mMod_cost (x y z t : ℕ) (hx : x < t) (hy : y < t) (hz : z < t) (s : IState) (B : ℕ)
    (hxB : s.1 x ≤ B) (hyB : s.1 y ≤ B) (hzB : s.1 z ≤ B) (htB : TB s.1 t 7 B) :
    (mMod x y z t).cost s ≤ 200 * (B + 1) ^ 2 := by
  have hD := dmCore_tight y z t hy hz s B hyB hzB htB
  obtain ⟨h2, ht, ht1, hfr, hle⟩ := dmCore_spec y z t hy hz s
  simp only [mMod, zr7, List.cons_append, List.nil_append, seqs_cons, seqs_nil, co_seq, ex_seq, co_copy,
    co_zero, ex_copy, ex_zero, add_zero]
  simp (disch := omega) only [Function.update_self, Function.update_of_ne]
  have hxx := hfr x (Or.inl hx)
  have k2 := hle (t+2) (by omega) (by omega); have k3 := hle (t+3) (by omega) (by omega)
  have k4 := hle (t+4) (by omega) (by omega); have k5 := hle (t+5) (by omega) (by omega)
  have k6 := hle (t+6) (by omega) (by omega)
  have j2 := htB (t+2) (by omega) (by omega); have j3 := htB (t+3) (by omega) (by omega)
  have j4 := htB (t+4) (by omega) (by omega); have j5 := htB (t+5) (by omega) (by omega)
  have j6 := htB (t+6) (by omega) (by omega)
  have hm1 : s.1 y % s.1 z ≤ s.1 y := Nat.mod_le _ _
  have hm2 : s.1 y / s.1 z ≤ s.1 y := Nat.div_le_self _ _
  have e2 : 200 * (B + 1) ^ 2 = 200 * (B * B) + 400 * B + 200 := by ring
  omega
theorem mBit_cost (x a i t : ℕ) (hx : x < t) (ha : a < t) (hi : i < t) (s : IState) (B : ℕ)
    (hB : 2 ≤ B) (hxB : s.1 x ≤ B) (haB : s.1 a ≤ B) (hiB : s.1 i ≤ B) (htB : TB s.1 t 9 B) :
    (mBit x a i t).cost s ≤ 400 * (B + 1) ^ 2 := by
  have hS := mShr_cost t a i (t+1) (by omega) (by omega) (by omega) s B (htB t (by omega) (by omega))
    haB hiB (fun v h1 h2 => htB v (by omega) (by omega))
  have hd : s.1 a / 2 ^ s.1 i ≤ B := le_trans (Nat.div_le_self _ _) haB
  simp only [mBit, zr9, List.cons_append, List.nil_append, seqs_cons, seqs_nil, co_seq, ex_seq, co_zero,
    ex_zero, mSetc_exec, mSetc_cost_eq, mShr_exec t a i (t+1) (by omega) (by omega) (by omega),
    mMod_exec x t (t+1) (t+2) (by omega) (by omega) (by omega), add_zero]
  generalize hR : (mMod x t (t+1) (t+2)).cost _ = R
  have hRb := hR ▸ mMod_cost x t (t+1) (t+2) (by omega) (by omega) (by omega) _ B
    (by simp (disch := omega) only [frame_ne, Function.update_of_ne]; exact hxB)
    (by simp (disch := omega) only [frame_x, Function.update_of_ne]; exact hd)
    (by simp only [Function.update_self]; exact hB)
    (by
      intro w h1 h2; simp only; rw [Function.update_of_ne (by omega)]
      by_cases hw : w < t + 6
      · rw [frame_in _ _ _ _ _ _ (by omega) (by omega) (by omega)]; exact Nat.zero_le _
      · rw [frame_ne _ _ _ _ _ _ (by omega) (by omega)]; exact htB w (by omega) (by omega))
  simp (disch := omega) only [frame_x, frame_ne, frame_in, Function.update_self, Function.update_of_ne]
  have hP : B + 1 ≤ (B + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  omega
end IPPComplexities.Unconditional.Diag.Alg
namespace IPPComplexities.Unconditional.Diag.Alg
open IPPComplexities.Unconditional.Diag
def AllLe (B : ℕ) (s : ℕ → ℕ) : Prop := ∀ v, s v ≤ B
@[simp] lemma exec_seqs_nil (p : IProg) (s : IState) : (seqs p []).exec s = p.exec s := rfl
@[simp] lemma exec_seqs_cons (p q : IProg) (qs : List IProg) (s : IState) :
    (seqs p (q :: qs)).exec s = (seqs q qs).exec (p.exec s) := rfl
@[simp] lemma cost_seqs_nil (p : IProg) (s : IState) : (seqs p []).cost s = p.cost s := rfl
@[simp] lemma cost_seqs_cons (p q : IProg) (qs : List IProg) (s : IState) :
    (seqs p (q :: qs)).cost s = p.cost s + (seqs q qs).cost (p.exec s) + 1 := rfl
@[simp] lemma exec_seq (p q : IProg) (s : IState) : (IProg.seq p q).exec s = q.exec (p.exec s) := rfl
@[simp] lemma cost_seq (p q : IProg) (s : IState) :
    (IProg.seq p q).cost s = p.cost s + q.cost (p.exec s) + 1 := rfl
@[simp] lemma exec_zero (x : ℕ) (s : IState) :
    (IProg.zero x).exec s = (Function.update s.1 x 0, s.2) := rfl
@[simp] lemma exec_inc (x : ℕ) (s : IState) :
    (IProg.inc x).exec s = (Function.update s.1 x (s.1 x + 1), s.2) := rfl
@[simp] lemma exec_dec (x : ℕ) (s : IState) :
    (IProg.dec x).exec s = (Function.update s.1 x (s.1 x - 1), s.2) := rfl
@[simp] lemma exec_copy (x y : ℕ) (s : IState) :
    (IProg.copy x y).exec s = (Function.update s.1 x (s.1 y), s.2) := rfl
@[simp] lemma exec_ifnz (x : ℕ) (p q : IProg) (s : IState) :
    (IProg.ifnz x p q).exec s = if s.1 x ≠ 0 then p.exec s else q.exec s := rfl
@[simp] lemma exec_rep (x : ℕ) (p : IProg) (s : IState) :
    (IProg.rep x p).exec s = p.exec^[s.1 x] s := rfl
@[simp] lemma cost_zero (x : ℕ) (s : IState) : (IProg.zero x).cost s = s.1 x + 1 := rfl
@[simp] lemma cost_inc (x : ℕ) (s : IState) : (IProg.inc x).cost s = 1 := rfl
@[simp] lemma cost_dec (x : ℕ) (s : IState) : (IProg.dec x).cost s = 1 := rfl
@[simp] lemma cost_copy (x y : ℕ) (s : IState) : (IProg.copy x y).cost s = s.1 x + s.1 y + 1 := rfl
@[simp] lemma cost_ifnz (x : ℕ) (p q : IProg) (s : IState) :
    (IProg.ifnz x p q).cost s = s.1 x + 1 + if s.1 x ≠ 0 then p.cost s else q.cost s := rfl
lemma cost_rep (x : ℕ) (p : IProg) (s : IState) :
    (IProg.rep x p).cost s = s.1 x + 1 + ∑ i ∈ Finset.range (s.1 x), p.cost (p.exec^[i] s) := rfl
lemma frame_apply (s : ℕ → ℕ) (x val t k v : ℕ) :
    frame s x val t k v = if v = x then val else if t ≤ v ∧ v < t + k then 0 else s v := rfl
lemma AllLe.update {B : ℕ} {s : ℕ → ℕ} (h : AllLe B s) (x val : ℕ) (hv : val ≤ B) :
    AllLe B (Function.update s x val) := by
  intro v; by_cases hx : v = x
  · subst hx; simpa using hv
  · simpa [Function.update_of_ne hx] using h v
lemma AllLe.frame {B : ℕ} {s : ℕ → ℕ} (h : AllLe B s) (x val t k : ℕ) (hv : val ≤ B) :
    AllLe B (frame s x val t k) := by
  intro v; unfold Alg.frame; split_ifs
  · exact hv
  · exact Nat.zero_le _
  · exact h v
lemma AllLe.tb {B : ℕ} {s : ℕ → ℕ} (h : AllLe B s) (t k : ℕ) : TB s t k B := fun v _ _ => h v
def cloop (N i c a f : ℕ) (body : IProg) : IProg :=
  seqs (.zero a) [.zero i, .copy c N,
    .rep c (seqs body [.ifnz f (.inc a) (.zero f), .inc i])]
theorem cloop_spec (N i c a f : ℕ) (body : IProg) (fr : ℕ → Prop) (G Pre : (ℕ → ℕ) → Prop)
    [DecidablePred G] (B Cb : ℕ) (s0 : IState)
    (hB : 1 ≤ B) (hall : AllLe B s0.1)
    (hNfr : fr N) (hi : ¬ fr i) (hc : ¬ fr c) (ha : ¬ fr a) (hf : ¬ fr f)
    (hic : i ≠ c) (hia : i ≠ a) (hif : i ≠ f) (hca : c ≠ a) (hcf : c ≠ f) (haf : a ≠ f)
    (hbody : ∀ s : IState, Pre s.1 → AllLe B s.1 →
      (body.exec s).2 = s.2 ∧
      (∀ v, (fr v ∨ v = i ∨ v = c ∨ v = a) → (body.exec s).1 v = s.1 v) ∧
      (body.exec s).1 f = (if G s.1 then 1 else 0) ∧
      AllLe B (body.exec s).1 ∧ body.cost s ≤ Cb)
    (hG : ∀ s s' : ℕ → ℕ, (∀ v, fr v ∨ v = i → s v = s' v) → (G s ↔ G s'))
    (hPre : ∀ s : ℕ → ℕ, (∀ v, fr v → s v = s0.1 v) → s i < s0.1 N → Pre s) :
    ((cloop N i c a f body).exec s0).2 = s0.2 ∧
    ((cloop N i c a f body).exec s0).1 a =
      ((Finset.range (s0.1 N)).filter (fun j => G (Function.update s0.1 i j))).card ∧
    (∀ v, fr v → ((cloop N i c a f body).exec s0).1 v = s0.1 v) ∧
    AllLe B ((cloop N i c a f body).exec s0).1 ∧
    (cloop N i c a f body).cost s0 ≤ (B + 1) * (Cb + 20) := by
  set body' := seqs body [.ifnz f (.inc a) (.zero f), .inc i] with hbody'
  set Nv := s0.1 N with hNv
  set s1 : IState := (Function.update (Function.update (Function.update s0.1 a 0) i 0) c Nv, s0.2)
    with hs1
  have hexec : (cloop N i c a f body).exec s0 = body'.exec^[Nv] s1 := by
    simp only [cloop, exec_seqs_cons, exec_seqs_nil, exec_zero, exec_copy, exec_rep]
    have : Function.update (Function.update s0.1 a 0) i 0 N = Nv := by
      rw [Function.update_of_ne, Function.update_of_ne]
      · intro h; exact ha (h ▸ hNfr)
      · intro h; exact hi (h ▸ hNfr)
    rw [this, Function.update_self]
  let J : ℕ → IState → Prop := fun m s =>
    s.2 = s0.2 ∧ s.1 i = m ∧ s.1 c = Nv ∧
    s.1 a = ((Finset.range m).filter (fun j => G (Function.update s0.1 i j))).card ∧
    (∀ v, fr v → s.1 v = s0.1 v) ∧ AllLe B s.1
  have hNB : Nv ≤ B := hall N
  have hJ0 : J 0 s1 := by
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hs1, Function.update_of_ne hic, Function.update_self]
    · simp [hs1, Function.update_self]
    · simp [hs1, Function.update_of_ne hca.symm, Function.update_of_ne hia.symm]
    · intro v hv
      have h1 : v ≠ c := fun h => hc (h ▸ hv)
      have h2 : v ≠ i := fun h => hi (h ▸ hv)
      have h3 : v ≠ a := fun h => ha (h ▸ hv)
      simp [hs1, Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
    · exact ((hall.update a 0 (Nat.zero_le _)).update i 0 (Nat.zero_le _)).update c Nv hNB
  have hstep : ∀ m s, m < Nv → J m s → J (m + 1) (body'.exec s) ∧ body'.cost s ≤ Cb + 10 := by
    intro m s hm ⟨h2, hi', hc', ha', hfr, hal⟩
    have hpre : Pre s.1 := hPre s.1 hfr (by rw [hi']; exact hm)
    obtain ⟨b2, bfr, bf, bal, bc⟩ := hbody s hpre hal
    set s' := body.exec s with hs'
    have hGs : G s.1 ↔ G (Function.update s0.1 i m) := by
      apply hG; intro v hv; rcases hv with hv | hv
      · rw [hfr v hv, Function.update_of_ne (by rintro rfl; exact hi hv)]
      · subst hv; rw [hi', Function.update_self]
    have hs'i : s'.1 i = m := by rw [bfr i (Or.inr (Or.inl rfl)), hi']
    have hs'c : s'.1 c = Nv := by rw [bfr c (Or.inr (Or.inr (Or.inl rfl))), hc']
    have hs'a : s'.1 a = s.1 a := bfr a (Or.inr (Or.inr (Or.inr rfl)))
    have hcard : ((Finset.range (m+1)).filter (fun j => G (Function.update s0.1 i j))).card =
        ((Finset.range m).filter (fun j => G (Function.update s0.1 i j))).card +
          (if G (Function.update s0.1 i m) then 1 else 0) := by
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with hg
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rfl
    have haN : s.1 a ≤ m := by
      rw [ha']; exact (Finset.card_filter_le _ _).trans (by simp)
    by_cases hg : G s.1
    · have hf1 : s'.1 f = 1 := by rw [bf, if_pos hg]
      simp only [hbody', exec_seqs_cons, exec_seqs_nil, cost_seqs_cons, cost_seqs_nil, exec_ifnz,
        cost_ifnz, ← hs', hf1]
      simp only [ne_eq, one_ne_zero, not_false_eq_true, if_true, exec_inc, cost_inc]
      refine ⟨⟨by simp [b2, h2], ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [Function.update_self, Function.update_of_ne hia, hs'i]
      · simp [Function.update_of_ne hic.symm, Function.update_of_ne hca, hs'c]
      · simp [Function.update_of_ne hia.symm, Function.update_self, hs'a, ha', hcard,
          if_pos (hGs.mp hg)]
      · intro v hv
        have h1 : v ≠ i := fun h => hi (h ▸ hv)
        have h3 : v ≠ a := fun h => ha (h ▸ hv)
        simp [Function.update_of_ne h1, Function.update_of_ne h3, bfr v (Or.inl hv), hfr v hv]
      · have hal2 := bal.update a (s'.1 a + 1) (by rw [hs'a]; omega)
        refine hal2.update i _ ?_
        rw [Function.update_of_ne hia, hs'i]; omega
      · have := bal f; omega
    · have hf0 : s'.1 f = 0 := by rw [bf, if_neg hg]
      simp only [hbody', exec_seqs_cons, exec_seqs_nil, cost_seqs_cons, cost_seqs_nil, exec_ifnz,
        cost_ifnz, ← hs', hf0]
      simp only [ne_eq, not_true_eq_false, if_false, exec_zero, exec_inc, cost_zero, cost_inc]
      refine ⟨⟨by simp [b2, h2], ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [Function.update_self, Function.update_of_ne hif, hs'i]
      · simp [Function.update_of_ne hic.symm, Function.update_of_ne hcf, hs'c]
      · simp [Function.update_of_ne hia.symm, Function.update_of_ne haf, hs'a, ha', hcard,
          if_neg (fun h => hg (hGs.mpr h))]
      · intro v hv
        have h1 : v ≠ i := fun h => hi (h ▸ hv)
        have h3 : v ≠ f := fun h => hf (h ▸ hv)
        simp [Function.update_of_ne h1, Function.update_of_ne h3, bfr v (Or.inl hv), hfr v hv]
      · have hal2 := bal.update f 0 (Nat.zero_le _)
        refine hal2.update i _ ?_
        rw [Function.update_of_ne hif, hs'i]; omega
      · simp [Function.update_self]; omega
  have hiter : ∀ m ≤ Nv, J m (body'.exec^[m] s1) ∧
      ∑ j ∈ Finset.range m, body'.cost (body'.exec^[j] s1) ≤ m * (Cb + 10) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨hJ0, by simp⟩
    | succ m ih =>
      intro hm
      obtain ⟨hJm, hcm⟩ := ih (by omega)
      obtain ⟨hJ', hc'⟩ := hstep m _ (by omega) hJm
      refine ⟨by rw [Function.iterate_succ_apply']; exact hJ', ?_⟩
      rw [Finset.sum_range_succ]; nlinarith
  obtain ⟨⟨h2, _, _, ha', hfr, hal⟩, hcost⟩ := hiter Nv le_rfl
  rw [hexec]
  refine ⟨h2, ha', hfr, hal, ?_⟩
  have hcost' : (cloop N i c a f body).cost s0 =
      s0.1 a + 1 + ((Function.update s0.1 a 0) i + 1 +
        ((Function.update (Function.update s0.1 a 0) i 0) c +
          (Function.update (Function.update s0.1 a 0) i 0) N + 1 +
          (Nv + 1 + ∑ j ∈ Finset.range Nv, body'.cost (body'.exec^[j] s1)) + 1) + 1) + 1 := by
    simp only [cloop, cost_seqs_cons, cost_seqs_nil, exec_zero, exec_copy, cost_zero, cost_copy]
    rw [cost_rep]
    have : Function.update (Function.update s0.1 a 0) i 0 N = Nv := by
      rw [Function.update_of_ne, Function.update_of_ne]
      · intro h; exact ha (h ▸ hNfr)
      · intro h; exact hi (h ▸ hNfr)
    simp only [Function.update_self, this]
    rfl
  rw [hcost']
  have e1 : Function.update s0.1 a 0 i ≤ B := (hall.update a 0 (Nat.zero_le _)) i
  have e2 : (Function.update (Function.update s0.1 a 0) i 0) c ≤ B :=
    ((hall.update a 0 (Nat.zero_le _)).update i 0 (Nat.zero_le _)) c
  have e3 : (Function.update (Function.update s0.1 a 0) i 0) N ≤ B :=
    ((hall.update a 0 (Nat.zero_le _)).update i 0 (Nat.zero_le _)) N
  have e4 := hall a
  have : Nv * (Cb + 10) ≤ B * (Cb + 10) := Nat.mul_le_mul_right _ hNB
  nlinarith
def Sp (B : ℕ) (p : IProg) (lo o : ℕ) (P : (ℕ → ℕ) → Prop) (F : (ℕ → ℕ) → ℕ) (C : ℕ) : Prop :=
  ∀ s : IState, AllLe B s.1 → P s.1 →
    (p.exec s).2 = s.2 ∧ (∀ v, v < lo → (p.exec s).1 v = s.1 v) ∧ (p.exec s).1 o = F s.1 ∧
      AllLe B (p.exec s).1 ∧ p.cost s ≤ C
lemma Sp.mono {B : ℕ} {p : IProg} {lo o : ℕ} {P : (ℕ → ℕ) → Prop} {F : (ℕ → ℕ) → ℕ} {C C' : ℕ}
    (h : Sp B p lo o P F C) (hC : C ≤ C') : Sp B p lo o P F C' := by
  intro s hB hP
  obtain ⟨a, b, c, d, e⟩ := h s hB hP
  exact ⟨a, b, c, d, e.trans hC⟩
lemma Sp.congr {B : ℕ} {p : IProg} {lo o : ℕ} {P P' : (ℕ → ℕ) → Prop} {F F' : (ℕ → ℕ) → ℕ}
    {C : ℕ} (h : Sp B p lo o P F C) (hP : ∀ s, AllLe B s → P' s → P s)
    (hF : ∀ s, AllLe B s → P' s → F s = F' s) : Sp B p lo o P' F' C := by
  intro s hB hP'
  obtain ⟨a, b, c, d, e⟩ := h s hB (hP s.1 hB hP')
  exact ⟨a, b, c.trans (hF s.1 hB hP'), d, e⟩
theorem cloop_sp (N i c a f fb lo : ℕ) (body : IProg) (P P' : (ℕ → ℕ) → Prop)
    (G : (ℕ → ℕ) → Prop) [DecidablePred G] (B Cb : ℕ) (hB : 1 ≤ B)
    (hbody : Sp B body fb f P' (fun s => if G s then 1 else 0) Cb)
    (hla : lo ≤ a) (hli : lo ≤ i) (hlc : lo ≤ c) (hN : N < lo)
    (ha : a < fb) (hi : i < fb) (hc : c < fb) (hf : fb ≤ f)
    (hic : i ≠ c) (hia : i ≠ a) (hca : c ≠ a)
    (hG : ∀ s s' : ℕ → ℕ, (∀ v, v < fb → v ≠ a → v ≠ c → s v = s' v) → (G s ↔ G s'))
    (hPre : ∀ s0 s : ℕ → ℕ, AllLe B s0 → P s0 → (∀ v, v < fb → v ≠ a → v ≠ c → v ≠ i → s v = s0 v) →
      s i < s0 N → P' s) :
    Sp B (cloop N i c a f body) lo a P
      (fun s => ((Finset.range (s N)).filter (fun j => G (Function.update s i j))).card)
      ((B + 1) * (Cb + 20)) := by
  intro s0 hall hP
  have key := cloop_spec N i c a f body (fun v => v < fb ∧ v ≠ a ∧ v ≠ c ∧ v ≠ i) G P' B Cb s0 hB
    hall ⟨by omega, by omega, by omega, by omega⟩ (by simp) (by simp) (by simp) (by omega)
    hic hia (by omega) hca (by omega) (by omega)
    (by
      intro s hP' hal
      obtain ⟨e2, efr, ev, eal, ec⟩ := hbody s hal hP'
      refine ⟨e2, ?_, ?_, eal, ec⟩
      · intro v hv
        apply efr
        rcases hv with ⟨h1, -⟩ | h | h | h <;> omega
      · rw [ev])
    (by
      intro s s' h
      apply hG
      intro v hv hva hvc
      by_cases hvi : v = i
      · exact h v (Or.inr hvi)
      · exact h v (Or.inl ⟨hv, hva, hvc, hvi⟩))
    (by
      intro s h hlt
      exact hPre s0.1 s hall hP (fun v h1 h2 h3 h4 => h v ⟨h1, h2, h3, h4⟩) hlt)
  obtain ⟨k2, ka, kfr, kal, kc⟩ := key
  refine ⟨k2, ?_, ka, kal, kc⟩
  intro v hv
  exact kfr v ⟨by omega, by omega, by omega, by omega⟩
def MC (B : ℕ) : ℕ := 400 * (B + 1) ^ 2
lemma le_MC (B : ℕ) : B + 1 ≤ MC B := by
  unfold MC; nlinarith
lemma MC_ge (B : ℕ) : 400 ≤ MC B := by
  unfold MC; have : 1 ≤ (B + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  omega
def MS (B : ℕ) (p : IProg) (x : ℕ) (P : (ℕ → ℕ) → Prop) (F : (ℕ → ℕ) → ℕ) : Prop :=
  ∀ s : IState, AllLe B s.1 → P s.1 →
    (p.exec s).2 = s.2 ∧ (∀ v, v < 100 → v ≠ x → (p.exec s).1 v = s.1 v) ∧
      (p.exec s).1 x = F s.1 ∧ AllLe B (p.exec s).1 ∧ p.cost s ≤ MC B
lemma ms_of_frame {B : ℕ} {p : IProg} {x k : ℕ} {P : (ℕ → ℕ) → Prop} {F : (ℕ → ℕ) → ℕ}
    (hx : x < 100) (hex : ∀ s : IState, p.exec s = (frame s.1 x (F s.1) 100 k, s.2))
    (hFB : ∀ s, AllLe B s → P s → F s ≤ B)
    (hc : ∀ s : IState, AllLe B s.1 → P s.1 → p.cost s ≤ MC B) : MS B p x P F := by
  intro s hB hP
  rw [hex s]
  refine ⟨rfl, ?_, ?_, hB.frame _ _ _ _ (hFB _ hB hP), hc s hB hP⟩
  · intro v hv hvx
    simp only [frame_apply, hvx, if_false]
    rw [if_neg (by omega)]
  · simp [frame_apply]
lemma ms_of_update {B : ℕ} {p : IProg} {x : ℕ} {P : (ℕ → ℕ) → Prop} {F : (ℕ → ℕ) → ℕ}
    (hex : ∀ s : IState, p.exec s = (Function.update s.1 x (F s.1), s.2))
    (hFB : ∀ s, AllLe B s → P s → F s ≤ B)
    (hc : ∀ s : IState, AllLe B s.1 → P s.1 → p.cost s ≤ MC B) : MS B p x P F := by
  intro s hB hP
  rw [hex s]
  refine ⟨rfl, ?_, ?_, hB.update _ _ (hFB _ hB hP), hc s hB hP⟩
  · intro v _ hvx
    simp [Function.update_of_ne hvx]
  · simp
lemma mc_of_lin {B c : ℕ} (h : c ≤ 400 * (B + 1)) : c ≤ MC B := by
  unfold MC; nlinarith
lemma mc_of_sq {B c : ℕ} (h : c ≤ 400 * (B + 1) ^ 2) : c ≤ MC B := h
lemma ms_setc (B x c : ℕ) (hc : c ≤ B) : MS B (mSetc x c) x (fun _ => True) (fun _ => c) :=
  ms_of_update (fun s => mSetc_exec x c s) (fun _ _ _ => hc)
    (fun s hB _ => mc_of_lin ((mSetc_cost x c s B (hB x) hc).trans (by omega)))
lemma ms_zero (B x : ℕ) : MS B (.zero x) x (fun _ => True) (fun _ => 0) :=
  ms_of_update (fun s => rfl) (fun _ _ _ => Nat.zero_le _)
    (fun s hB _ => mc_of_lin (by simp only [cost_zero]; have := hB x; omega))
lemma ms_inc (B x : ℕ) : MS B (.inc x) x (fun s => s x + 1 ≤ B) (fun s => s x + 1) :=
  ms_of_update (fun s => rfl) (fun _ _ h => h)
    (fun s _ _ => mc_of_lin (by simp only [cost_inc]; omega))
lemma ms_copy (B x y : ℕ) : MS B (.copy x y) x (fun _ => True) (fun s => s y) :=
  ms_of_update (fun s => rfl) (fun _ hB _ => hB y)
    (fun s hB _ => mc_of_lin (by simp only [cost_copy]; have := hB x; have := hB y; omega))
lemma ms_and (B x y z : ℕ) (hB1 : 1 ≤ B) :
    MS B (mAnd x y z) x (fun _ => True) (fun s => if s y ≠ 0 ∧ s z ≠ 0 then 1 else 0) :=
  ms_of_update (fun s => mAnd_exec x y z s) (fun _ _ _ => by split_ifs <;> omega)
    (fun s hB _ => mc_of_lin ((mAnd_cost x y z s B (hB x) (hB y) (hB z)).trans (by omega)))
lemma ms_or (B x y z : ℕ) (hB1 : 1 ≤ B) :
    MS B (mOr x y z) x (fun _ => True) (fun s => if s y ≠ 0 ∨ s z ≠ 0 then 1 else 0) :=
  ms_of_update (fun s => mOr_exec x y z s) (fun _ _ _ => by split_ifs <;> omega)
    (fun s hB _ => mc_of_lin ((mOr_cost x y z s B (hB x) (hB y) (hB z)).trans (by omega)))
lemma ms_not (B x y : ℕ) (hB1 : 1 ≤ B) :
    MS B (mNot x y) x (fun _ => True) (fun s => if s y = 0 then 1 else 0) :=
  ms_of_update (fun s => mNot_exec x y s) (fun _ _ _ => by split_ifs <;> omega)
    (fun s hB _ => mc_of_lin ((mNot_cost x y s B (hB x) (hB y)).trans (by omega)))
lemma ms_add (B x y z : ℕ) (hx : x < 100) (hy : y < 100) (hz : z < 100) :
    MS B (mAdd x y z 100) x (fun s => s y + s z ≤ B) (fun s => s y + s z) :=
  ms_of_frame hx (fun s => mAdd_exec x y z 100 hx hy hz s) (fun _ _ h => h)
    (fun s hB h => mc_of_lin ((mAdd_cost x y z 100 hx hy hz s B (hB x) (hB y) (hB z)
      (hB.tb _ _) h).trans (by omega)))
lemma ms_sub (B x y z : ℕ) (hx : x < 100) (hy : y < 100) (hz : z < 100) :
    MS B (mSub x y z 100) x (fun _ => True) (fun s => s y - s z) :=
  ms_of_frame hx (fun s => mSub_exec x y z 100 hx hy hz s)
    (fun _ hB _ => (Nat.sub_le _ _).trans (hB y))
    (fun s hB _ => mc_of_lin ((mSub_cost x y z 100 hx hy hz s B (hB x) (hB y) (hB z)
      (hB.tb _ _)).trans (by omega)))
lemma ms_mul (B x y z : ℕ) (hx : x < 100) (hy : y < 100) (hz : z < 100) :
    MS B (mMul x y z 100) x (fun s => s y * s z ≤ B) (fun s => s y * s z) :=
  ms_of_frame hx (fun s => mMul_exec x y z 100 hx hy hz s) (fun _ _ h => h)
    (fun s hB h => mc_of_sq ((mMul_cost x y z 100 hx hy hz s B (hB x) (hB y) (hB z)
      (hB.tb _ _) h).trans (by nlinarith)))
lemma ms_pow2 (B x y : ℕ) (hx : x < 100) (hy : y < 100) :
    MS B (mPow2 x y 100) x (fun s => 2 ^ s y ≤ B) (fun s => 2 ^ s y) :=
  ms_of_frame hx (fun s => mPow2_exec x y 100 hx hy s) (fun _ _ h => h)
    (fun s hB h => mc_of_lin ((mPow2_cost x y 100 hx hy s B (hB x) (hB.tb _ _) h).trans
      (by omega)))
lemma ms_shr (B x y i : ℕ) (hx : x < 100) (hy : y < 100) (hi : i < 100) :
    MS B (mShr x y i 100) x (fun _ => True) (fun s => s y / 2 ^ s i) :=
  ms_of_frame hx (fun s => mShr_exec x y i 100 hx hy hi s)
    (fun _ hB _ => (Nat.div_le_self _ _).trans (hB y))
    (fun s hB _ => mc_of_sq ((mShr_cost x y i 100 hx hy hi s B (hB x) (hB y) (hB i)
      (hB.tb _ _)).trans (by nlinarith)))
lemma ms_lt (B x y z : ℕ) (hB1 : 1 ≤ B) (hx : x < 100) (hy : y < 100) (hz : z < 100) :
    MS B (mLt x y z 100) x (fun _ => True) (fun s => if s y < s z then 1 else 0) :=
  ms_of_frame hx (fun s => mLt_exec x y z 100 hx hy hz s)
    (fun _ _ _ => by split_ifs <;> omega)
    (fun s hB _ => mc_of_lin ((mLt_cost x y z 100 hx hy hz s B (hB x) (hB y) (hB z)
      (hB.tb _ _)).trans (by omega)))
lemma ms_le (B x y z : ℕ) (hB1 : 1 ≤ B) (hx : x < 100) (hy : y < 100) (hz : z < 100) :
    MS B (mLe x y z 100) x (fun _ => True) (fun s => if s y ≤ s z then 1 else 0) :=
  ms_of_frame hx (fun s => mLe_exec x y z 100 hx hy hz s)
    (fun _ _ _ => by split_ifs <;> omega)
    (fun s hB _ => mc_of_lin ((mLe_cost x y z 100 hx hy hz s B (hB x) (hB y) (hB z)
      (hB.tb _ _)).trans (by omega)))
lemma ms_eq (B x y z : ℕ) (hB1 : 1 ≤ B) (hx : x < 100) (hy : y < 100) (hz : z < 100) :
    MS B (mEq x y z 100) x (fun _ => True) (fun s => if s y = s z then 1 else 0) :=
  ms_of_frame hx (fun s => mEq_exec x y z 100 hx hy hz s)
    (fun _ _ _ => by split_ifs <;> omega)
    (fun s hB _ => mc_of_lin ((mEq_cost x y z 100 hx hy hz s B (hB x) (hB y) (hB z)
      (hB.tb _ _)).trans (by omega)))
lemma ms_div (B x y z : ℕ) (hx : x < 100) (hy : y < 100) (hz : z < 100) :
    MS B (mDiv x y z 100) x (fun _ => True) (fun s => s y / s z) :=
  ms_of_frame hx (fun s => mDiv_exec x y z 100 hx hy hz s)
    (fun _ hB _ => (Nat.div_le_self _ _).trans (hB y))
    (fun s hB _ => mc_of_sq ((mDiv_cost x y z 100 hx hy hz s B (hB x) (hB y) (hB z)
      (hB.tb _ _)).trans (by nlinarith)))
lemma ms_mod (B x y z : ℕ) (hx : x < 100) (hy : y < 100) (hz : z < 100) :
    MS B (mMod x y z 100) x (fun _ => True) (fun s => s y % s z) :=
  ms_of_frame hx (fun s => mMod_exec x y z 100 hx hy hz s)
    (fun _ hB _ => (Nat.mod_le _ _).trans (hB y))
    (fun s hB _ => mc_of_sq ((mMod_cost x y z 100 hx hy hz s B (hB x) (hB y) (hB z)
      (hB.tb _ _)).trans (by nlinarith)))
lemma bit_le_one (a i : ℕ) : bit a i ≤ 1 := by
  unfold bit; have := Nat.mod_lt (a / 2 ^ i) (show 2 > 0 by norm_num); omega
lemma ms_bit (B x a i : ℕ) (hB2 : 2 ≤ B) (hx : x < 100) (ha : a < 100) (hi : i < 100) :
    MS B (mBit x a i 100) x (fun _ => True) (fun s => bit (s a) (s i)) :=
  ms_of_frame hx (fun s => mBit_exec x a i 100 hx ha hi s)
    (fun _ _ _ => (bit_le_one _ _).trans (by omega))
    (fun s hB _ => mc_of_sq ((mBit_cost x a i 100 hx ha hi s B hB2 (hB x) (hB a) (hB i)
      (hB.tb _ _)).trans (by nlinarith)))
structure BS (B : ℕ) (s0 : IState) (lo : ℕ) (L : List (ℕ × ℕ)) (s : IState) : Prop where
  inp : s.2 = s0.2
  fr : ∀ v, v < lo → s.1 v = s0.1 v
  vals : ∀ q ∈ L, s.1 q.1 = q.2
  all : AllLe B s.1
  lt : ∀ q ∈ L, q.1 < 100
def Tr (B : ℕ) (s0 : IState) (lo : ℕ) (p : IProg) (s : IState) (L : List (ℕ × ℕ)) (C : ℕ) :
    Prop := BS B s0 lo L (p.exec s) ∧ p.cost s ≤ C
lemma bs_init (B : ℕ) (s : IState) (lo : ℕ) (h : AllLe B s.1) : BS B s lo [] s :=
  ⟨rfl, fun _ _ => rfl, by simp, h, by simp⟩
lemma BS.get {B : ℕ} {s0 : IState} {lo : ℕ} {L : List (ℕ × ℕ)} {s : IState}
    (h : BS B s0 lo L s) {v a : ℕ} (hv : (v, a) ∈ L) : s.1 v = a := h.vals _ hv
lemma BS.at {B : ℕ} {s0 : IState} {lo : ℕ} {L : List (ℕ × ℕ)} {s : IState}
    (h : BS B s0 lo L s) (v a : ℕ) (hv : (v, a) ∈ L) : s.1 v = a := h.vals _ hv
lemma BS.lower {B : ℕ} {s0 : IState} {lo lo' : ℕ} {L : List (ℕ × ℕ)} {s : IState}
    (h : BS B s0 lo L s) (hl : lo' ≤ lo) : BS B s0 lo' L s :=
  ⟨h.inp, fun v hv => h.fr v (by omega), h.vals, h.all, h.lt⟩
lemma BS.weaken {B : ℕ} {s0 : IState} {lo : ℕ} {L L' : List (ℕ × ℕ)} {s : IState}
    (h : BS B s0 lo L s) (hL : ∀ q ∈ L', q ∈ L) : BS B s0 lo L' s :=
  ⟨h.inp, h.fr, fun q hq => h.vals q (hL q hq), h.all, fun q hq => h.lt q (hL q hq)⟩
lemma Tr.mono {B : ℕ} {s0 : IState} {lo : ℕ} {p : IProg} {s : IState} {L : List (ℕ × ℕ)}
    {C C' : ℕ} (h : Tr B s0 lo p s L C) (hC : C ≤ C') : Tr B s0 lo p s L C' :=
  ⟨h.1, h.2.trans hC⟩
lemma Tr.weaken {B : ℕ} {s0 : IState} {lo : ℕ} {p : IProg} {s : IState} {L L' : List (ℕ × ℕ)}
    {C : ℕ} (h : Tr B s0 lo p s L C) (hL : ∀ q ∈ L', q ∈ L) : Tr B s0 lo p s L' C :=
  ⟨h.1.weaken hL, h.2⟩
lemma tr_ms {B : ℕ} {s0 : IState} {lo : ℕ} {L : List (ℕ × ℕ)} {s : IState} {p : IProg}
    {x : ℕ} {P : (ℕ → ℕ) → Prop} {F : (ℕ → ℕ) → ℕ} (h : MS B p x P F) (hs : BS B s0 lo L s)
    (hx : lo ≤ x) (hx' : x < 100) (hP : P s.1) {val : ℕ} (hF : F s.1 = val) :
    Tr B s0 lo p s ((x, val) :: L.filter (fun q => q.1 ≠ x)) (MC B) := by
  obtain ⟨e2, efr, ev, eal, ec⟩ := h s hs.all hP
  refine ⟨⟨by rw [e2, hs.inp], ?_, ?_, eal, ?_⟩, ec⟩
  · intro v hv
    rw [efr v (by omega) (by omega), hs.fr v hv]
  · intro q hq
    simp only [List.mem_cons, List.mem_filter, decide_eq_true_eq] at hq
    rcases hq with rfl | ⟨hq, hqx⟩
    · simpa using ev.trans hF
    · rw [efr _ (hs.lt q hq) hqx, hs.vals q hq]
  · intro q hq
    simp only [List.mem_cons, List.mem_filter, decide_eq_true_eq] at hq
    rcases hq with rfl | ⟨hq, _⟩
    · exact hx'
    · exact hs.lt q hq
lemma tr_sp {B : ℕ} {s0 : IState} {lo : ℕ} {L : List (ℕ × ℕ)} {s : IState} {p : IProg}
    {lo' o : ℕ} {P : (ℕ → ℕ) → Prop} {F : (ℕ → ℕ) → ℕ} {C : ℕ} (h : Sp B p lo' o P F C)
    (hs : BS B s0 lo L s) (hlo : lo ≤ lo') (ho : lo' ≤ o) (ho' : o < 100) (hP : P s.1)
    {val : ℕ} (hF : F s.1 = val) :
    Tr B s0 lo p s ((o, val) :: L.filter (fun q => q.1 < lo')) C := by
  obtain ⟨e2, efr, ev, eal, ec⟩ := h s hs.all hP
  refine ⟨⟨by rw [e2, hs.inp], ?_, ?_, eal, ?_⟩, ec⟩
  · intro v hv
    rw [efr v (by omega), hs.fr v hv]
  · intro q hq
    simp only [List.mem_cons, List.mem_filter, decide_eq_true_eq] at hq
    rcases hq with rfl | ⟨hq, hqx⟩
    · simpa using ev.trans hF
    · rw [efr _ hqx, hs.vals q hq]
  · intro q hq
    simp only [List.mem_cons, List.mem_filter, decide_eq_true_eq] at hq
    rcases hq with rfl | ⟨hq, _⟩
    · exact ho'
    · exact hs.lt q hq
lemma tr_seq {B : ℕ} {s0 : IState} {lo : ℕ} {p q : IProg} {s : IState} {L1 L2 : List (ℕ × ℕ)}
    {C1 C2 : ℕ} (h1 : Tr B s0 lo p s L1 C1) (h2 : Tr B s0 lo q (p.exec s) L2 C2) :
    Tr B s0 lo (.seq p q) s L2 (C1 + C2 + 1) :=
  ⟨h2.1, by simp only [cost_seq]; have := h1.2; have := h2.2; omega⟩
lemma tr_seqs {B : ℕ} {s0 : IState} {lo : ℕ} {p q : IProg} {qs : List IProg} {s : IState}
    {L1 L2 : List (ℕ × ℕ)} {C1 C2 : ℕ} (h1 : Tr B s0 lo p s L1 C1)
    (h2 : Tr B s0 lo (seqs q qs) (p.exec s) L2 C2) :
    Tr B s0 lo (seqs p (q :: qs)) s L2 (C1 + C2 + 1) := tr_seq h1 h2
lemma tr_nil {B : ℕ} {s0 : IState} {lo : ℕ} {q : IProg} {s : IState} {L : List (ℕ × ℕ)}
    {C : ℕ} (h : Tr B s0 lo q s L C) : Tr B s0 lo (seqs q []) s L C := h
lemma tr_ifT {B : ℕ} {s0 : IState} {lo : ℕ} {L0 L : List (ℕ × ℕ)} {s : IState} {x : ℕ}
    {p q : IProg} {C : ℕ} (hs : BS B s0 lo L0 s) (hx : s.1 x ≠ 0) (h : Tr B s0 lo p s L C) :
    Tr B s0 lo (.ifnz x p q) s L (B + 1 + C) := by
  refine ⟨?_, ?_⟩
  · simpa [exec_ifnz, hx] using h.1
  · simp only [cost_ifnz, hx, ne_eq, not_false_eq_true, if_true]
    have := hs.all x; have := h.2; omega
lemma tr_ifF {B : ℕ} {s0 : IState} {lo : ℕ} {L0 L : List (ℕ × ℕ)} {s : IState} {x : ℕ}
    {p q : IProg} {C : ℕ} (hs : BS B s0 lo L0 s) (hx : s.1 x = 0) (h : Tr B s0 lo q s L C) :
    Tr B s0 lo (.ifnz x p q) s L (B + 1 + C) := by
  refine ⟨?_, ?_⟩
  · simpa [exec_ifnz, hx] using h.1
  · simp only [cost_ifnz, hx, ne_eq, not_true_eq_false, if_false]
    have := h.2; omega
lemma sp_of_tr {B : ℕ} {p : IProg} {lo o : ℕ} {P : (ℕ → ℕ) → Prop} {F : (ℕ → ℕ) → ℕ} {C : ℕ}
    (h : ∀ s : IState, AllLe B s.1 → P s.1 → ∃ L, Tr B s lo p s L C ∧ (o, F s.1) ∈ L) :
    Sp B p lo o P F C := by
  intro s hB hP
  obtain ⟨L, ⟨hs, hc⟩, hm⟩ := h s hB hP
  exact ⟨hs.inp, hs.fr, hs.vals _ hm, hs.all, hc⟩
lemma rep_iter (x : ℕ) (body : IProg) (s : IState) (J : ℕ → IState → Prop) (Cb : ℕ)
    (h0 : J 0 s) (hstep : ∀ m, m < s.1 x → ∀ st, J m st → J (m + 1) (body.exec st) ∧ body.cost st ≤ Cb) :
    J (s.1 x) ((IProg.rep x body).exec s) ∧ (IProg.rep x body).cost s ≤ s.1 x + 1 + s.1 x * Cb := by
  have hiter : ∀ m ≤ s.1 x, J m (body.exec^[m] s) ∧
      ∑ j ∈ Finset.range m, body.cost (body.exec^[j] s) ≤ m * Cb := by
    intro m
    induction m with
    | zero => intro _; exact ⟨h0, by simp⟩
    | succ m ih =>
      intro hm
      obtain ⟨hJm, hcm⟩ := ih (by omega)
      obtain ⟨hJ', hc'⟩ := hstep m (by omega) _ hJm
      refine ⟨by rw [Function.iterate_succ_apply']; exact hJ', ?_⟩
      rw [Finset.sum_range_succ]; nlinarith
  obtain ⟨hJ, hc⟩ := hiter (s.1 x) le_rfl
  refine ⟨hJ, ?_⟩
  rw [cost_rep]; omega
lemma tr_rep {B : ℕ} {s0 : IState} {lo : ℕ} (x : ℕ) (body : IProg) (st : IState)
    (Lf : ℕ → List (ℕ × ℕ)) (Cb : ℕ) (h0 : BS B s0 lo (Lf 0) st)
    (hstep : ∀ m, m < st.1 x → ∀ st', BS B s0 lo (Lf m) st' → Tr B s0 lo body st' (Lf (m + 1)) Cb) :
    Tr B s0 lo (.rep x body) st (Lf (st.1 x)) (st.1 x + 1 + st.1 x * Cb) :=
  rep_iter x body st (fun m st' => BS B s0 lo (Lf m) st') Cb h0
    (fun m hm st' h => ⟨(hstep m hm st' h).1, (hstep m hm st' h).2⟩)
end IPPComplexities.Unconditional.Diag.Alg
namespace IPPComplexities.Unconditional.Diag.Alg
open IPPComplexities.Unconditional.Diag
structure Par (n : ℕ) (s : ℕ → ℕ) : Prop where
  n1 : s 1 = n
  dp : s 3 = dep n
  sl : s 4 = slots n
  sm : s 5 = samples n
  w : s 6 = width n
  cl : s 7 = codeLen n
  ss : s 8 = setSize n
  cap : s 9 = capSize n
  pn : s 10 = 2 ^ n
  mm : s 11 = 2 ^ 2 ^ n
  rc : s 12 = 2 ^ codeLen n
  pc : s 13 = 2 ^ slots n
  fu : s 14 = dep n + 1
  pw : s 15 = 2 ^ width n
  k8 : s 16 = 8
  k0 : s 17 = 0
  k1 : s 18 = 1
  k2 : s 19 = 2
  k3 : s 20 = 3
  k4 : s 21 = 4
  k5 : s 22 = 5
lemma Par.congr {n : ℕ} {s s' : ℕ → ℕ} (h : Par n s) (h' : ∀ v, v < 23 → s' v = s v) :
    Par n s' := by
  constructor <;> rw [h' _ (by norm_num)]
  exacts [h.n1, h.dp, h.sl, h.sm, h.w, h.cl, h.ss, h.cap, h.pn, h.mm, h.rc, h.pc, h.fu, h.pw,
    h.k8, h.k0, h.k1, h.k2, h.k3, h.k4, h.k5]
def BB (n : ℕ) : ℕ := 2 ^ 2 ^ (16 * (n + 1))
def Sm (n : ℕ) : ℕ := 2 ^ (4 * n + 20)
lemma two_le_Sm (n : ℕ) : 2 ≤ Sm n := by
  unfold Sm
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (4 * n + 20) := Nat.pow_le_pow_right (by norm_num) (by omega)
lemma exp_le (n k : ℕ) (hk : k ≤ 8 * n + 40) : k ≤ 2 ^ (16 * (n + 1)) := by
  have h1 : 16 * n < 2 ^ (16 * n) := Nat.lt_two_pow_self
  have e : 2 ^ (16 * (n + 1)) = 65536 * 2 ^ (16 * n) := by ring
  omega
lemma Sm_sq (n : ℕ) : Sm n * Sm n ≤ BB n := by
  unfold Sm BB
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (exp_le n _ (by omega))
lemma Sm_le_BB (n : ℕ) : Sm n ≤ BB n := by
  have := Sm_sq n; have := two_le_Sm n; nlinarith
lemma two_le_BB (n : ℕ) : 2 ≤ BB n := (two_le_Sm n).trans (Sm_le_BB n)
lemma pow_le_BB (n k : ℕ) (hk : k ≤ 2 ^ (16 * (n + 1))) : 2 ^ k ≤ BB n :=
  Nat.pow_le_pow_right (by norm_num) hk
lemma pow_le_Sm (n k : ℕ) (hk : k ≤ 4 * n + 20) : 2 ^ k ≤ Sm n :=
  Nat.pow_le_pow_right (by norm_num) hk
lemma n_lt_pow (n : ℕ) : n < 2 ^ n := Nat.lt_two_pow_self
lemma dep_le (n : ℕ) : dep n ≤ n := by unfold dep; omega
lemma slots_le (n : ℕ) : slots n ≤ 2 ^ (n + 1) := by
  unfold slots; exact Nat.pow_le_pow_right (by norm_num) (by have := dep_le n; omega)
lemma slots_pos (n : ℕ) : 1 ≤ slots n := Nat.one_le_two_pow
lemma samples_le (n : ℕ) : samples n ≤ 2 ^ (n + 10) := by
  unfold samples
  have h1 := slots_le n
  have h2 := n_lt_pow n
  have e1 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have e2 : 2 ^ (n + 10) = 1024 * 2 ^ n := by ring
  omega
lemma width_le (n : ℕ) : width n ≤ 2 ^ (n + 2) := by
  unfold width
  have h2 := n_lt_pow n
  have e1 : 2 ^ (n + 2) = 4 * 2 ^ n := by ring
  have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega
lemma codeLen_le (n : ℕ) : codeLen n ≤ 2 ^ (3 * n + 13) := by
  unfold codeLen
  calc samples n * slots n * width n ≤ 2 ^ (n + 10) * 2 ^ (n + 1) * 2 ^ (n + 2) := by
        gcongr
        · exact samples_le n
        · exact slots_le n
        · exact width_le n
    _ = 2 ^ (3 * n + 13) := by rw [← pow_add, ← pow_add]; ring_nf
lemma le_Sm_of_pow {n a k : ℕ} (h : a ≤ 2 ^ k) (hk : k ≤ 4 * n + 20) : a ≤ Sm n :=
  h.trans (pow_le_Sm n k hk)
lemma samples_le_Sm (n : ℕ) : samples n ≤ Sm n := le_Sm_of_pow (samples_le n) (by omega)
lemma slots_le_Sm (n : ℕ) : slots n ≤ Sm n := le_Sm_of_pow (slots_le n) (by omega)
lemma width_le_Sm (n : ℕ) : width n ≤ Sm n := le_Sm_of_pow (width_le n) (by omega)
lemma codeLen_le_Sm (n : ℕ) : codeLen n ≤ Sm n := le_Sm_of_pow (codeLen_le n) (by omega)
lemma pow_codeLen_le (n : ℕ) : 2 ^ codeLen n ≤ BB n :=
  pow_le_BB n _ ((codeLen_le n).trans (pow_le_pow_right₀ (by norm_num) (by omega)))
lemma pow_slots_le (n : ℕ) : 2 ^ slots n ≤ BB n :=
  pow_le_BB n _ ((slots_le n).trans (pow_le_pow_right₀ (by norm_num) (by omega)))
lemma pow_width_le (n : ℕ) : 2 ^ width n ≤ BB n :=
  pow_le_BB n _ ((width_le n).trans (pow_le_pow_right₀ (by norm_num) (by omega)))
lemma pow_pow_le (n : ℕ) : 2 ^ 2 ^ n ≤ BB n :=
  pow_le_BB n _ (pow_le_pow_right₀ (by norm_num) (by omega))
lemma pow_n_le_Sm (n : ℕ) : 2 ^ n ≤ Sm n := pow_le_Sm n n (by omega)
lemma setSize_le_Sm (n : ℕ) : setSize n ≤ Sm n := pow_le_Sm n _ (by omega)
lemma capSize_le_Sm (n : ℕ) : capSize n ≤ Sm n := pow_le_Sm n _ (by omega)
lemma le_BB {n a : ℕ} (h : a ≤ Sm n) : a ≤ BB n := h.trans (Sm_le_BB n)
lemma mul_le_BB {n a b : ℕ} (ha : a ≤ Sm n) (hb : b ≤ Sm n) : a * b ≤ BB n :=
  (Nat.mul_le_mul ha hb).trans (Sm_sq n)
end IPPComplexities.Unconditional.Diag.Alg
namespace IPPComplexities.Unconditional.Diag.Alg
open IPPComplexities.Unconditional.Diag
def gout (l x P o pos τ : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if l % 8 = 0 then (0, 0, pos, τ)
  else if l % 8 = 1 then (0, 1, pos, τ)
  else if l % 8 = 2 then (1, o, pos + pos + bit x (l / 8), τ)
  else if l % 8 = 3 then (1, o, pos + pos, τ + τ)
  else if l % 8 = 4 then (1, o, pos + pos + 1, τ + τ + 1)
  else if l % 8 = 5 then (1, o, pos + pos + bit P τ, τ + τ + bit P τ)
  else (0, 0, pos, τ)
def gst (lab : ℕ → ℕ) (x P : ℕ) (st : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if st.1 = 0 then st else gout (lab st.2.2.1) x P st.2.1 st.2.2.1 st.2.2.2
lemma gst_dead_iter (lab : ℕ → ℕ) (x P o pos τ k : ℕ) :
    (gst lab x P)^[k] (0, o, pos, τ) = (0, o, pos, τ) :=
  Function.iterate_fixed (by simp [gst]) k
lemma run_eq (lab : ℕ → ℕ) (x P : ℕ) : ∀ f pos τ,
    ((gst lab x P)^[f] (1, 0, pos, τ)).2.1 = if runWith lab x P f pos τ then 1 else 0 := by
  intro f
  induction f with
  | zero => intro pos τ; simp [runWith]
  | succ f ih =>
    intro pos τ
    rw [Function.iterate_succ_apply]
    have hg : gst lab x P (1, 0, pos, τ) = gout (lab pos) x P 0 pos τ := by simp [gst]
    rw [hg]
    simp only [runWith, two_mul]
    by_cases h0 : lab pos % 8 = 0
    · simp [gout, h0, gst_dead_iter]
    by_cases h1 : lab pos % 8 = 1
    · simp [gout, h0, h1, gst_dead_iter]
    by_cases h2 : lab pos % 8 = 2
    · simp [gout, h0, h1, h2, ih]
    by_cases h3 : lab pos % 8 = 3
    · simp [gout, h0, h1, h2, h3, ih]
    by_cases h4 : lab pos % 8 = 4
    · simp [gout, h0, h1, h2, h3, h4, ih]
    by_cases h5 : lab pos % 8 = 5
    · simp [gout, h0, h1, h2, h3, h4, h5, ih]
    · simp [gout, h0, h1, h2, h3, h4, h5, gst_dead_iter]
def GInv (k : ℕ) (st : ℕ × ℕ × ℕ × ℕ) : Prop :=
  st.1 ≤ 1 ∧ st.2.1 ≤ 1 ∧ (st.1 ≠ 0 → st.2.1 = 0) ∧ st.2.2.1 < 2 ^ k ∧ st.2.2.2 < 2 ^ k
lemma ginv_step (lab : ℕ → ℕ) (x P k : ℕ) (st : ℕ × ℕ × ℕ × ℕ) (h : GInv k st) :
    GInv (k + 1) (gst lab x P st) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have e : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have b1 := bit_le_one x (lab st.2.2.1 / 8)
  have b2 := bit_le_one P st.2.2.2
  unfold gst
  split_ifs with h0
  · exact ⟨h1, h2, h3, by omega, by omega⟩
  · have ho := h3 h0
    unfold gout
    split_ifs <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> omega
lemma ginv_iter (lab : ℕ → ℕ) (x P : ℕ) : ∀ m, GInv (m + 1) ((gst lab x P)^[m] (1, 0, 1, 1)) := by
  intro m
  induction m with
  | zero => refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ginv_step lab x P _ _ ih
def BR0 : IProg := seqs (.zero 59) [.zero 58]
def BR1 : IProg := seqs (.zero 59) [mSetc 58 1]
def BR2 : IProg := seqs (mBit 69 45 67 100) [mAdd 60 60 60 100, mAdd 60 60 69 100]
def BR3 : IProg := seqs (mAdd 60 60 60 100) [mAdd 61 61 61 100]
def BR4 : IProg := seqs (mAdd 60 60 60 100) [.inc 60, mAdd 61 61 61 100, .inc 61]
def BR5 : IProg := seqs (mBit 69 52 61 100)
  [mAdd 60 60 60 100, mAdd 60 60 69 100, mAdd 61 61 61 100, mAdd 61 61 69 100]
def CH5 : IProg := seqs (mEq 68 66 22 100) [.ifnz 68 BR5 BR0]
def CH4 : IProg := seqs (mEq 68 66 21 100) [.ifnz 68 BR4 CH5]
def CH3 : IProg := seqs (mEq 68 66 20 100) [.ifnz 68 BR3 CH4]
def CH2 : IProg := seqs (mEq 68 66 19 100) [.ifnz 68 BR2 CH3]
def CH1 : IProg := seqs (mEq 68 66 18 100) [.ifnz 68 BR1 CH2]
def CH0 : IProg := seqs (mEq 68 66 17 100) [.ifnz 68 BR0 CH1]
lemma mem_f {L : List (ℕ × ℕ)} {q : ℕ × ℕ} (x v : ℕ) (h : q ∈ L) (hq : q.1 ≠ x) :
    q ∈ (x, v) :: L.filter (fun q => q.1 ≠ x) :=
  List.mem_cons_of_mem _ (List.mem_filter.2 ⟨h, by simpa using hq⟩)
lemma mem_h (L : List (ℕ × ℕ)) (x v : ℕ) : (x, v) ∈ (x, v) :: L := List.mem_cons_self
section branches
variable {B n : ℕ} {s0 st : IState} {L : List (ℕ × ℕ)} {o pos τ : ℕ}
structure BrH (B n : ℕ) (s0 st : IState) (L : List (ℕ × ℕ)) (o pos τ : ℕ) : Prop where
  bs : BS B s0 58 L st
  par : Par n s0.1
  m58 : (58, o) ∈ L
  m59 : (59, 1) ∈ L
  m60 : (60, pos) ∈ L
  m61 : (61, τ) ∈ L
  hp : pos + pos + 1 ≤ B
  ht : τ + τ + 1 ≤ B
  hB : 2 ≤ B
lemma br0 (h : BrH B n s0 st L o pos τ) :
    Tr B s0 58 BR0 st [(58, 0), (59, 0), (60, pos), (61, τ)] (3 * MC B) := by
  have t1 := tr_ms (ms_zero B 59) h.bs (by norm_num) (by norm_num) trivial rfl
  have t2 := tr_ms (ms_zero B 58) t1.1 (by norm_num) (by norm_num) trivial rfl
  unfold BR0
  refine (tr_seqs t1 (tr_nil t2)).mono (by have := le_MC B; omega) |>.weaken ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> simp [List.mem_filter, h.m60, h.m61]
lemma br1 (h : BrH B n s0 st L o pos τ) :
    Tr B s0 58 BR1 st [(58, 1), (59, 0), (60, pos), (61, τ)] (3 * MC B) := by
  have t1 := tr_ms (ms_zero B 59) h.bs (by norm_num) (by norm_num) trivial rfl
  have t2 := tr_ms (ms_setc B 58 1 (by have := h.hB; omega)) t1.1 (by norm_num) (by norm_num)
    trivial rfl
  unfold BR1
  refine (tr_seqs t1 (tr_nil t2)).mono (by have := le_MC B; omega) |>.weaken ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> simp [List.mem_filter, h.m60, h.m61]
lemma br2 (h : BrH B n s0 st L o pos τ) {ar : ℕ} (h67 : (67, ar) ∈ L) :
    Tr B s0 58 BR2 st [(58, o), (59, 1), (60, pos + pos + bit (s0.1 45) ar), (61, τ)]
      (5 * MC B) := by
  have hb := bit_le_one (s0.1 45) ar
  have hp := h.hp
  have t1 := tr_ms (ms_bit B 69 45 67 h.hB (by norm_num) (by norm_num) (by norm_num)) h.bs
    (by norm_num) (by norm_num) trivial (val := bit (s0.1 45) ar)
    (by rw [h.bs.fr 45 (by norm_num), h.bs.at 67 ar h67])
  have g1 := t1.1.at 60 pos (by simp [List.mem_filter, h.m60])
  have t2 := tr_ms (ms_add B 60 60 60 (by norm_num) (by norm_num) (by norm_num)) t1.1
    (by norm_num) (by norm_num) (by rw [g1]; omega) (val := pos + pos)
    (by rw [g1])
  have g2 := t2.1.at 60 (pos + pos) (by simp [List.mem_filter])
  have g3 := t2.1.at 69 (bit (s0.1 45) ar) (by simp [List.mem_filter])
  have t3 := tr_ms (ms_add B 60 60 69 (by norm_num) (by norm_num) (by norm_num)) t2.1
    (by norm_num) (by norm_num) (by rw [g2, g3]; omega)
    (val := pos + pos + bit (s0.1 45) ar) (by rw [g2, g3])
  unfold BR2
  refine (tr_seqs t1 (tr_seqs t2 (tr_nil t3))).mono (by have := le_MC B; omega) |>.weaken ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> simp [List.mem_filter, h.m58, h.m59, h.m61]
lemma br3 (h : BrH B n s0 st L o pos τ) :
    Tr B s0 58 BR3 st [(58, o), (59, 1), (60, pos + pos), (61, τ + τ)] (3 * MC B) := by
  have hp := h.hp
  have ht := h.ht
  have g1 := h.bs.at 60 pos h.m60
  have t1 := tr_ms (ms_add B 60 60 60 (by norm_num) (by norm_num) (by norm_num)) h.bs
    (by norm_num) (by norm_num) (by rw [g1]; omega) (val := pos + pos)
    (by rw [g1])
  have g2 := t1.1.at 61 τ (by simp [List.mem_filter, h.m61])
  have t2 := tr_ms (ms_add B 61 61 61 (by norm_num) (by norm_num) (by norm_num)) t1.1
    (by norm_num) (by norm_num) (by rw [g2]; omega) (val := τ + τ)
    (by rw [g2])
  unfold BR3
  refine (tr_seqs t1 (tr_nil t2)).mono (by have := le_MC B; omega) |>.weaken ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> simp [List.mem_filter, h.m58, h.m59]
lemma br4 (h : BrH B n s0 st L o pos τ) :
    Tr B s0 58 BR4 st [(58, o), (59, 1), (60, pos + pos + 1), (61, τ + τ + 1)] (7 * MC B) := by
  have hp := h.hp
  have ht := h.ht
  have g1 := h.bs.at 60 pos h.m60
  have t1 := tr_ms (ms_add B 60 60 60 (by norm_num) (by norm_num) (by norm_num)) h.bs
    (by norm_num) (by norm_num) (by rw [g1]; omega) (val := pos + pos)
    (by rw [g1])
  have g2 := t1.1.at 60 (pos + pos) (by simp [List.mem_filter])
  have t2 := tr_ms (ms_inc B 60) t1.1 (by norm_num) (by norm_num)
    (by rw [g2]; omega) (val := pos + pos + 1) (by rw [g2])
  have g3 := t2.1.at 61 τ (by simp [List.mem_filter, h.m61])
  have t3 := tr_ms (ms_add B 61 61 61 (by norm_num) (by norm_num) (by norm_num)) t2.1
    (by norm_num) (by norm_num) (by rw [g3]; omega) (val := τ + τ)
    (by rw [g3])
  have g4 := t3.1.at 61 (τ + τ) (by simp [List.mem_filter])
  have t4 := tr_ms (ms_inc B 61) t3.1 (by norm_num) (by norm_num)
    (by rw [g4]; omega) (val := τ + τ + 1) (by rw [g4])
  unfold BR4
  refine (tr_seqs t1 (tr_seqs t2 (tr_seqs t3 (tr_nil t4)))).mono
    (by have := le_MC B; omega) |>.weaken ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> simp [List.mem_filter, h.m58, h.m59]
lemma br5 (h : BrH B n s0 st L o pos τ) :
    Tr B s0 58 BR5 st [(58, o), (59, 1), (60, pos + pos + bit (s0.1 52) τ),
      (61, τ + τ + bit (s0.1 52) τ)] (9 * MC B) := by
  have hb := bit_le_one (s0.1 52) τ
  have hp := h.hp
  have ht := h.ht
  have t1 := tr_ms (ms_bit B 69 52 61 h.hB (by norm_num) (by norm_num) (by norm_num)) h.bs
    (by norm_num) (by norm_num) trivial (val := bit (s0.1 52) τ)
    (by rw [h.bs.fr 52 (by norm_num), h.bs.at 61 τ h.m61])
  have g1 := t1.1.at 60 pos (by simp [List.mem_filter, h.m60])
  have t2 := tr_ms (ms_add B 60 60 60 (by norm_num) (by norm_num) (by norm_num)) t1.1
    (by norm_num) (by norm_num) (by rw [g1]; omega) (val := pos + pos)
    (by rw [g1])
  have g2 := t2.1.at 60 (pos + pos) (by simp [List.mem_filter])
  have g3 := t2.1.at 69 (bit (s0.1 52) τ) (by simp [List.mem_filter])
  have t3 := tr_ms (ms_add B 60 60 69 (by norm_num) (by norm_num) (by norm_num)) t2.1
    (by norm_num) (by norm_num) (by rw [g2, g3]; omega)
    (val := pos + pos + bit (s0.1 52) τ) (by rw [g2, g3])
  have g4 := t3.1.at 61 τ (by simp [List.mem_filter, h.m61])
  have t4 := tr_ms (ms_add B 61 61 61 (by norm_num) (by norm_num) (by norm_num)) t3.1
    (by norm_num) (by norm_num) (by rw [g4]; omega) (val := τ + τ)
    (by rw [g4])
  have g5 := t4.1.at 61 (τ + τ) (by simp [List.mem_filter])
  have g6 := t4.1.at 69 (bit (s0.1 52) τ) (by simp [List.mem_filter])
  have t5 := tr_ms (ms_add B 61 61 69 (by norm_num) (by norm_num) (by norm_num)) t4.1
    (by norm_num) (by norm_num) (by rw [g5, g6]; omega)
    (val := τ + τ + bit (s0.1 52) τ) (by rw [g5, g6])
  unfold BR5
  refine (tr_seqs t1 (tr_seqs t2 (tr_seqs t3 (tr_seqs t4 (tr_nil t5))))).mono
    (by have := le_MC B; omega) |>.weaken ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> simp [List.mem_filter, h.m58, h.m59]
def glist (r : ℕ × ℕ × ℕ × ℕ) : List (ℕ × ℕ) := [(58, r.2.1), (59, r.1), (60, r.2.2.1), (61, r.2.2.2)]
lemma brh_ms {x : ℕ} {st' : IState} (v : ℕ)
    (h : BrH B n s0 st L o pos τ) (hs : BS B s0 58 ((x, v) :: L.filter (fun q => q.1 ≠ x)) st')
    (hx : 61 < x) : BrH B n s0 st' ((x, v) :: L.filter (fun q => q.1 ≠ x)) o pos τ :=
  ⟨hs, h.par, mem_f x v h.m58 (by simp; omega), mem_f x v h.m59 (by simp; omega),
    mem_f x v h.m60 (by simp; omega), mem_f x v h.m61 (by simp; omega), h.hp, h.ht, h.hB⟩
lemma ch5 (h : BrH B n s0 st L o pos τ) {l : ℕ} (hl : (66, l % 8) ∈ L)
    (h0 : l % 8 ≠ 0) (h1 : l % 8 ≠ 1) (h2 : l % 8 ≠ 2) (h3 : l % 8 ≠ 3) (h4 : l % 8 ≠ 4) :
    Tr B s0 58 CH5 st (glist (gout l (s0.1 45) (s0.1 52) o pos τ)) (12 * MC B) := by
  have t1 := tr_ms (ms_eq B 68 66 22 (by have := h.hB; omega) (by norm_num) (by norm_num)
    (by norm_num)) h.bs (by norm_num) (by norm_num) trivial (val := if l % 8 = 5 then 1 else 0)
    (by rw [h.bs.at 66 _ hl, h.bs.fr 22 (by norm_num), h.par.k5])
  have h' := brh_ms _ h t1.1 (by norm_num)
  have f1 := t1.1.at 68 _ (mem_h _ _ _)
  unfold CH5
  by_cases hty : l % 8 = 5
  · have hg : gout l (s0.1 45) (s0.1 52) o pos τ =
        (1, o, pos + pos + bit (s0.1 52) τ, τ + τ + bit (s0.1 52) τ) := by
      simp [gout, h0, h1, h2, h3, h4, hty]
    rw [hg]
    exact (tr_seqs t1 (tr_nil (tr_ifT t1.1 (by rw [f1]; simp [hty]) (br5 h')))).mono
      (by have := le_MC B; omega)
  · have hg : gout l (s0.1 45) (s0.1 52) o pos τ = (0, 0, pos, τ) := by
      simp [gout, h0, h1, h2, h3, h4, hty]
    rw [hg]
    exact (tr_seqs t1 (tr_nil (tr_ifF t1.1 (by rw [f1]; simp [hty]) (br0 h')))).mono
      (by have := le_MC B; omega)
lemma ch4 (h : BrH B n s0 st L o pos τ) {l : ℕ} (hl : (66, l % 8) ∈ L)
    (h0 : l % 8 ≠ 0) (h1 : l % 8 ≠ 1) (h2 : l % 8 ≠ 2) (h3 : l % 8 ≠ 3) :
    Tr B s0 58 CH4 st (glist (gout l (s0.1 45) (s0.1 52) o pos τ)) (15 * MC B) := by
  have t1 := tr_ms (ms_eq B 68 66 21 (by have := h.hB; omega) (by norm_num) (by norm_num)
    (by norm_num)) h.bs (by norm_num) (by norm_num) trivial (val := if l % 8 = 4 then 1 else 0)
    (by rw [h.bs.at 66 _ hl, h.bs.fr 21 (by norm_num), h.par.k4])
  have h' := brh_ms _ h t1.1 (by norm_num)
  have f1 := t1.1.at 68 _ (mem_h _ _ _)
  unfold CH4
  by_cases hty : l % 8 = 4
  · have hg : gout l (s0.1 45) (s0.1 52) o pos τ = (1, o, pos + pos + 1, τ + τ + 1) := by
      simp [gout, h0, h1, h2, h3, hty]
    rw [hg]
    exact (tr_seqs t1 (tr_nil (tr_ifT t1.1 (by rw [f1]; simp [hty]) (br4 h')))).mono
      (by have := le_MC B; omega)
  · exact (tr_seqs t1 (tr_nil (tr_ifF t1.1 (by rw [f1]; simp [hty])
      (ch5 h' (mem_f 68 _ hl (by norm_num)) h0 h1 h2 h3 hty)))).mono
      (by have := le_MC B; omega)
lemma ch3 (h : BrH B n s0 st L o pos τ) {l : ℕ} (hl : (66, l % 8) ∈ L)
    (h0 : l % 8 ≠ 0) (h1 : l % 8 ≠ 1) (h2 : l % 8 ≠ 2) :
    Tr B s0 58 CH3 st (glist (gout l (s0.1 45) (s0.1 52) o pos τ)) (18 * MC B) := by
  have t1 := tr_ms (ms_eq B 68 66 20 (by have := h.hB; omega) (by norm_num) (by norm_num)
    (by norm_num)) h.bs (by norm_num) (by norm_num) trivial (val := if l % 8 = 3 then 1 else 0)
    (by rw [h.bs.at 66 _ hl, h.bs.fr 20 (by norm_num), h.par.k3])
  have h' := brh_ms _ h t1.1 (by norm_num)
  have f1 := t1.1.at 68 _ (mem_h _ _ _)
  unfold CH3
  by_cases hty : l % 8 = 3
  · have hg : gout l (s0.1 45) (s0.1 52) o pos τ = (1, o, pos + pos, τ + τ) := by
      simp [gout, h0, h1, h2, hty]
    rw [hg]
    exact (tr_seqs t1 (tr_nil (tr_ifT t1.1 (by rw [f1]; simp [hty]) (br3 h')))).mono
      (by have := le_MC B; omega)
  · exact (tr_seqs t1 (tr_nil (tr_ifF t1.1 (by rw [f1]; simp [hty])
      (ch4 h' (mem_f 68 _ hl (by norm_num)) h0 h1 h2 hty)))).mono
      (by have := le_MC B; omega)
lemma ch2 (h : BrH B n s0 st L o pos τ) {l : ℕ} (hl : (66, l % 8) ∈ L) (ha : (67, l / 8) ∈ L)
    (h0 : l % 8 ≠ 0) (h1 : l % 8 ≠ 1) :
    Tr B s0 58 CH2 st (glist (gout l (s0.1 45) (s0.1 52) o pos τ)) (21 * MC B) := by
  have t1 := tr_ms (ms_eq B 68 66 19 (by have := h.hB; omega) (by norm_num) (by norm_num)
    (by norm_num)) h.bs (by norm_num) (by norm_num) trivial (val := if l % 8 = 2 then 1 else 0)
    (by rw [h.bs.at 66 _ hl, h.bs.fr 19 (by norm_num), h.par.k2])
  have h' := brh_ms _ h t1.1 (by norm_num)
  have f1 := t1.1.at 68 _ (mem_h _ _ _)
  unfold CH2
  by_cases hty : l % 8 = 2
  · have hg : gout l (s0.1 45) (s0.1 52) o pos τ =
        (1, o, pos + pos + bit (s0.1 45) (l / 8), τ) := by
      simp [gout, h0, h1, hty]
    rw [hg]
    exact (tr_seqs t1 (tr_nil (tr_ifT t1.1 (by rw [f1]; simp [hty])
      (br2 h' (mem_f 68 _ ha (by norm_num)))))).mono (by have := le_MC B; omega)
  · exact (tr_seqs t1 (tr_nil (tr_ifF t1.1 (by rw [f1]; simp [hty])
      (ch3 h' (mem_f 68 _ hl (by norm_num)) h0 h1 hty)))).mono
      (by have := le_MC B; omega)
lemma ch1 (h : BrH B n s0 st L o pos τ) {l : ℕ} (hl : (66, l % 8) ∈ L) (ha : (67, l / 8) ∈ L)
    (h0 : l % 8 ≠ 0) :
    Tr B s0 58 CH1 st (glist (gout l (s0.1 45) (s0.1 52) o pos τ)) (24 * MC B) := by
  have t1 := tr_ms (ms_eq B 68 66 18 (by have := h.hB; omega) (by norm_num) (by norm_num)
    (by norm_num)) h.bs (by norm_num) (by norm_num) trivial (val := if l % 8 = 1 then 1 else 0)
    (by rw [h.bs.at 66 _ hl, h.bs.fr 18 (by norm_num), h.par.k1])
  have h' := brh_ms _ h t1.1 (by norm_num)
  have f1 := t1.1.at 68 _ (mem_h _ _ _)
  unfold CH1
  by_cases hty : l % 8 = 1
  · have hg : gout l (s0.1 45) (s0.1 52) o pos τ = (0, 1, pos, τ) := by
      simp [gout, h0, hty]
    rw [hg]
    exact (tr_seqs t1 (tr_nil (tr_ifT t1.1 (by rw [f1]; simp [hty]) (br1 h')))).mono
      (by have := le_MC B; omega)
  · exact (tr_seqs t1 (tr_nil (tr_ifF t1.1 (by rw [f1]; simp [hty])
      (ch2 h' (mem_f 68 _ hl (by norm_num)) (mem_f 68 _ ha (by norm_num)) h0 hty)))).mono
      (by have := le_MC B; omega)
lemma ch0 (h : BrH B n s0 st L o pos τ) {l : ℕ} (hl : (66, l % 8) ∈ L) (ha : (67, l / 8) ∈ L) :
    Tr B s0 58 CH0 st (glist (gout l (s0.1 45) (s0.1 52) o pos τ)) (27 * MC B) := by
  have t1 := tr_ms (ms_eq B 68 66 17 (by have := h.hB; omega) (by norm_num) (by norm_num)
    (by norm_num)) h.bs (by norm_num) (by norm_num) trivial (val := if l % 8 = 0 then 1 else 0)
    (by rw [h.bs.at 66 _ hl, h.bs.fr 17 (by norm_num), h.par.k0])
  have h' := brh_ms _ h t1.1 (by norm_num)
  have f1 := t1.1.at 68 _ (mem_h _ _ _)
  unfold CH0
  by_cases hty : l % 8 = 0
  · have hg : gout l (s0.1 45) (s0.1 52) o pos τ = (0, 0, pos, τ) := by
      simp [gout, hty]
    rw [hg]
    exact (tr_seqs t1 (tr_nil (tr_ifT t1.1 (by rw [f1]; simp [hty]) (br0 h')))).mono
      (by have := le_MC B; omega)
  · exact (tr_seqs t1 (tr_nil (tr_ifF t1.1 (by rw [f1]; simp [hty])
      (ch1 h' (mem_f 68 _ hl (by norm_num)) (mem_f 68 _ ha (by norm_num)) hty)))).mono
      (by have := le_MC B; omega)
end branches
def STEP : IProg := seqs (mMul 63 56 4 100) [mAdd 63 63 60 100, mMul 63 6 63 100,
  mShr 64 41 63 100, mMod 65 64 15 100, mMod 66 65 16 100, mDiv 67 65 16 100, CH0]
lemma step_tr {B n : ℕ} {s0 st : IState} {L : List (ℕ × ℕ)} {o pos τ : ℕ}
    (h : BrH B n s0 st L o pos τ) (hJ1 : s0.1 56 * slots n ≤ B)
    (hJ2 : s0.1 56 * slots n + pos ≤ B) (hJ3 : width n * (s0.1 56 * slots n + pos) ≤ B) :
    Tr B s0 58 STEP st
      (glist (gout (label n (s0.1 41) (s0.1 56) pos) (s0.1 45) (s0.1 52) o pos τ)) (35 * MC B) := by
  have t1 := tr_ms (ms_mul B 63 56 4 (by norm_num) (by norm_num) (by norm_num)) h.bs
    (by norm_num) (by norm_num)
    (by rw [h.bs.fr 56 (by norm_num), h.bs.fr 4 (by norm_num), h.par.sl]; exact hJ1)
    (val := s0.1 56 * slots n)
    (by rw [h.bs.fr 56 (by norm_num), h.bs.fr 4 (by norm_num), h.par.sl])
  have h1 := brh_ms _ h t1.1 (by norm_num)
  have g1 := t1.1.at 63 _ (mem_h _ _ _)
  have t2 := tr_ms (ms_add B 63 63 60 (by norm_num) (by norm_num) (by norm_num)) t1.1
    (by norm_num) (by norm_num) (by rw [g1, h1.bs.at 60 pos h1.m60]; exact hJ2)
    (val := s0.1 56 * slots n + pos) (by rw [g1, h1.bs.at 60 pos h1.m60])
  have h2 := brh_ms _ h1 t2.1 (by norm_num)
  have g2 := t2.1.at 63 _ (mem_h _ _ _)
  have t3 := tr_ms (ms_mul B 63 6 63 (by norm_num) (by norm_num) (by norm_num)) t2.1
    (by norm_num) (by norm_num) (by rw [g2, t2.1.fr 6 (by norm_num), h.par.w]; exact hJ3)
    (val := width n * (s0.1 56 * slots n + pos)) (by rw [g2, t2.1.fr 6 (by norm_num), h.par.w])
  have h3 := brh_ms _ h2 t3.1 (by norm_num)
  have g3 := t3.1.at 63 _ (mem_h _ _ _)
  have t4 := tr_ms (ms_shr B 64 41 63 (by norm_num) (by norm_num) (by norm_num)) t3.1
    (by norm_num) (by norm_num) trivial
    (val := s0.1 41 / 2 ^ (width n * (s0.1 56 * slots n + pos)))
    (by rw [g3, t3.1.fr 41 (by norm_num)])
  have h4 := brh_ms _ h3 t4.1 (by norm_num)
  have g4 := t4.1.at 64 _ (mem_h _ _ _)
  have t5 := tr_ms (ms_mod B 65 64 15 (by norm_num) (by norm_num) (by norm_num)) t4.1
    (by norm_num) (by norm_num) trivial
    (val := label n (s0.1 41) (s0.1 56) pos)
    (by rw [g4, t4.1.fr 15 (by norm_num), h.par.pw]; rfl)
  have h5 := brh_ms _ h4 t5.1 (by norm_num)
  have g5 := t5.1.at 65 _ (mem_h _ _ _)
  have t6 := tr_ms (ms_mod B 66 65 16 (by norm_num) (by norm_num) (by norm_num)) t5.1
    (by norm_num) (by norm_num) trivial
    (val := label n (s0.1 41) (s0.1 56) pos % 8)
    (by rw [g5, t5.1.fr 16 (by norm_num), h.par.k8])
  have h6 := brh_ms _ h5 t6.1 (by norm_num)
  have g6 := t6.1.at 65 _ (mem_f 66 _ (mem_h _ _ _) (by norm_num))
  have t7 := tr_ms (ms_div B 67 65 16 (by norm_num) (by norm_num) (by norm_num)) t6.1
    (by norm_num) (by norm_num) trivial
    (val := label n (s0.1 41) (s0.1 56) pos / 8)
    (by rw [g6, t6.1.fr 16 (by norm_num), h.par.k8])
  have h7 := brh_ms _ h6 t7.1 (by norm_num)
  have t8 := ch0 h7 (mem_f 67 _ (mem_h _ _ _) (by norm_num)) (mem_h _ _ _)
  unfold STEP
  exact (tr_seqs t1 (tr_seqs t2 (tr_seqs t3 (tr_seqs t4 (tr_seqs t5 (tr_seqs t6
    (tr_seqs t7 (tr_nil t8)))))))).mono (by have := MC_ge B; omega)
def RCBODY : IProg := .ifnz 59 STEP (.zero 99)
def RC : IProg := seqs (.zero 58) [mSetc 59 1, mSetc 60 1, mSetc 61 1, .copy 62 14, .rep 62 RCBODY]
def CRC (n : ℕ) : ℕ := 50 * (BB n + 1) * MC (BB n)
lemma pos_bound {n m pos : ℕ} (hm : m < dep n + 1) (hp : pos < 2 ^ (m + 1)) :
    pos + pos + 1 ≤ 2 ^ (n + 2) := by
  have h1 : 2 ^ (m + 1) ≤ 2 ^ (n + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by have := dep_le n; omega)
  have e : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
  omega
theorem rc_sp (n : ℕ) : Sp (BB n) RC 58 58 (fun s => Par n s ∧ s 56 < samples n)
    (fun s => if runCode n (s 41) (s 56) (s 45) (s 52) then 1 else 0) (CRC n) := by
  apply sp_of_tr
  rintro s hB ⟨hpar, hJ⟩
  set B := BB n with hBdef
  have hB2 : 2 ≤ B := two_le_BB n
  have t1 := tr_ms (ms_zero B 58) (bs_init B s 58 hB) (by norm_num) (by norm_num) trivial rfl
  have t2 := tr_ms (ms_setc B 59 1 (by omega)) t1.1 (by norm_num) (by norm_num) trivial rfl
  have t3 := tr_ms (ms_setc B 60 1 (by omega)) t2.1 (by norm_num) (by norm_num) trivial rfl
  have t4 := tr_ms (ms_setc B 61 1 (by omega)) t3.1 (by norm_num) (by norm_num) trivial rfl
  have t5 := tr_ms (ms_copy B 62 14) t4.1 (by norm_num) (by norm_num) trivial
    (val := dep n + 1) (by rw [t4.1.fr 14 (by norm_num), hpar.fu])
  set G := gst (label n (s.1 41) (s.1 56)) (s.1 45) (s.1 52) with hG
  have e62 : (seqs (.zero 58) [mSetc 59 1, mSetc 60 1, mSetc 61 1, .copy 62 14]).exec s =
      (.copy 62 14 : IProg).exec ((mSetc 61 1).exec ((mSetc 60 1).exec ((mSetc 59 1).exec
        ((IProg.zero 58).exec s)))) := rfl
  have h0 : BS B s 58 (glist (G^[0] (1, 0, 1, 1))) ((IProg.copy 62 14).exec ((mSetc 61 1).exec
      ((mSetc 60 1).exec ((mSetc 59 1).exec ((IProg.zero 58).exec s))))) := by
    refine t5.1.weaken ?_
    intro q hq
    simp only [glist, Function.iterate_zero, id, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> simp [List.mem_filter]
  have v62 := t5.1.at 62 _ (mem_h _ _ _)
  have t6 := tr_rep (B := B) 62 RCBODY _ (fun m => glist (G^[m] (1, 0, 1, 1)))
    (B + 1 + 35 * MC B) h0 (by
      intro m hm st hst
      rw [v62] at hm
      obtain ⟨i1, i2, i3, i4, i5⟩ := ginv_iter (label n (s.1 41) (s.1 56)) (s.1 45) (s.1 52) m
      rw [Function.iterate_succ_apply']
      set q := G^[m] (1, 0, 1, 1) with hq
      obtain ⟨al, o, pos, τ⟩ := q
      simp only at i1 i2 i3 i4 i5
      have hpB : pos + pos + 1 ≤ B :=
        (pos_bound hm i4).trans (le_BB (pow_le_Sm n _ (by omega)))
      have htB : τ + τ + 1 ≤ B :=
        (pos_bound hm i5).trans (le_BB (pow_le_Sm n _ (by omega)))
      by_cases hal : al = 0
      · subst hal
        have hg : G (0, o, pos, τ) = (0, o, pos, τ) := by simp [hG, gst]
        rw [hg]
        have z := tr_ms (ms_zero B 99) hst (by norm_num) (by norm_num) trivial rfl
        refine (tr_ifF hst (hst.at 59 0 (by simp [glist])) z).mono
          (by have := le_MC B; omega) |>.weaken ?_
        intro q hq
        simp only [glist, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> simp [List.mem_filter, glist]
      · have hal1 : al = 1 := by omega
        have ho : o = 0 := i3 hal
        subst hal1 ho
        have hg : G (1, 0, pos, τ) =
            gout (label n (s.1 41) (s.1 56) pos) (s.1 45) (s.1 52) 0 pos τ := by
          simp [hG, gst]
        rw [hg]
        have hbr : BrH B n s st (glist (1, 0, pos, τ)) 0 pos τ :=
          ⟨hst, hpar, by simp [glist], by simp [glist], by simp [glist], by simp [glist],
            hpB, htB, hB2⟩
        have hJS : s.1 56 * slots n ≤ 2 ^ (2 * n + 11) := by
          calc s.1 56 * slots n ≤ 2 ^ (n + 10) * 2 ^ (n + 1) :=
                Nat.mul_le_mul (hJ.le.trans (samples_le n)) (slots_le n)
            _ = 2 ^ (2 * n + 11) := by rw [← pow_add]; ring_nf
        have hpos : pos ≤ 2 ^ (2 * n + 11) := by
          have := pos_bound hm i4
          have : 2 ^ (n + 2) ≤ 2 ^ (2 * n + 11) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have hsum : s.1 56 * slots n + pos ≤ 2 ^ (2 * n + 12) := by
          have e : 2 ^ (2 * n + 12) = 2 * 2 ^ (2 * n + 11) := by ring
          omega
        have hW : width n * (s.1 56 * slots n + pos) ≤ 2 ^ (3 * n + 14) := by
          calc width n * (s.1 56 * slots n + pos) ≤ 2 ^ (n + 2) * 2 ^ (2 * n + 12) :=
                Nat.mul_le_mul (width_le n) hsum
            _ = 2 ^ (3 * n + 14) := by rw [← pow_add]; ring_nf
        have st' := step_tr hbr
          (le_BB ((le_Sm_of_pow hJS (by omega))))
          (le_BB ((le_Sm_of_pow hsum (by omega))))
          (le_BB ((le_Sm_of_pow hW (by omega))))
        exact (tr_ifT hst (by rw [hst.at 59 1 (by simp [glist])]; norm_num) st').mono le_rfl)
  rw [v62] at t6
  refine ⟨_, tr_seqs t1 (tr_seqs t2 (tr_seqs t3 (tr_seqs t4 (tr_seqs t5 (tr_nil t6))))) |>.mono
    ?_, ?_⟩
  · have h1 := le_MC B
    have h2 : dep n + 1 ≤ B := le_BB (le_Sm_of_pow (k := n + 2) (by
      have := n_lt_pow n; have := dep_le n
      have e : 2 ^ (n + 2) = 4 * 2 ^ n := by ring
      omega) (by omega))
    unfold CRC
    have h3 : (dep n + 1) * (B + 1 + 35 * MC B) ≤ B * (36 * MC B) :=
      Nat.mul_le_mul h2 (by omega)
    nlinarith
  · simp only [glist, List.mem_cons]
    left
    rw [hG, run_eq]
    rfl
end IPPComplexities.Unconditional.Diag.Alg
namespace IPPComplexities.Unconditional.Diag.Alg
open IPPComplexities.Unconditional.Diag
lemma sp_of_ms {B : ℕ} {p : IProg} {x : ℕ} {P : (ℕ → ℕ) → Prop} {F : (ℕ → ℕ) → ℕ}
    (h : MS B p x P F) (hx : x < 100) : Sp B p x x P F (MC B) := by
  intro s hB hP
  obtain ⟨a, b, c, d, e⟩ := h s hB hP
  exact ⟨a, fun v hv => b v (by omega) (by omega), c, d, e⟩
def U (n e : ℕ) : ℕ := (BB n + 1) ^ e * MC (BB n)
lemma U_succ (n e : ℕ) : U n (e + 1) = (BB n + 1) * U n e := by unfold U; ring
lemma U_mono (n e : ℕ) : U n e ≤ U n (e + 1) := by
  rw [U_succ]; exact Nat.le_mul_of_pos_left _ (by omega)
lemma MC_le_U (n e : ℕ) : MC (BB n) ≤ U n e := by
  unfold U; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
lemma B1_le_U (n e : ℕ) : BB n + 1 ≤ U n (e + 1) := by
  rw [U_succ]
  have := MC_le_U n e; have := MC_ge (BB n)
  exact Nat.le_mul_of_pos_right _ (by omega)
lemma loop_cost (n K e : ℕ) : (BB n + 1) * (K * U n e + 20) ≤ (K + 20) * U n (e + 1) := by
  rw [U_succ]
  have h1 : 1 ≤ U n e := (MC_ge _).trans' (by norm_num) |>.trans (MC_le_U n e)
  nlinarith
lemma one_le_BB (n : ℕ) : 1 ≤ BB n := (two_le_BB n).trans' (by norm_num)
def HD : IProg := seqs (cloop 5 56 57 55 58 RC) [mAdd 55 55 55 100, mLe 54 5 55 100]
lemma acceptCount_le (n r x P : ℕ) : acceptCount n r x P ≤ samples n := by
  unfold acceptCount
  exact (Finset.card_filter_le _ _).trans (by simp)
theorem hd_sp (n : ℕ) : Sp (BB n) HD 54 54 (Par n)
    (fun s => if samples n ≤ 2 * acceptCount n (s 41) (s 45) (s 52) then 1 else 0)
    (73 * U n 2) := by
  apply sp_of_tr
  intro s hB hpar
  have c1 := cloop_sp 5 56 57 55 58 58 55 RC (Par n) (fun s => Par n s ∧ s 56 < samples n)
    (fun s => runCode n (s 41) (s 56) (s 45) (s 52) = true) (BB n) (CRC n) (one_le_BB n)
    (rc_sp n) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      intro s s' h
      rw [h 41 (by norm_num) (by norm_num) (by norm_num), h 56 (by norm_num) (by norm_num)
        (by norm_num), h 45 (by norm_num) (by norm_num) (by norm_num),
        h 52 (by norm_num) (by norm_num) (by norm_num)])
    (by
      intro s0 s _ hp h hlt
      refine ⟨hp.congr (fun v hv => h v (by omega) (by omega) (by omega) (by omega)), ?_⟩
      rw [hp.sm] at hlt; exact hlt)
  have t1 := tr_sp c1 (bs_init _ s 54 hB) (by norm_num) le_rfl (by norm_num) hpar
    (val := acceptCount n (s.1 41) (s.1 45) (s.1 52))
    (by simp [Function.update_apply, hpar.sm, acceptCount])
  have g1 := t1.1.at 55 _ (mem_h _ _ _)
  have hacc := acceptCount_le n (s.1 41) (s.1 45) (s.1 52)
  have t2 := tr_ms (ms_add (BB n) 55 55 55 (by norm_num) (by norm_num) (by norm_num)) t1.1
    (by norm_num) (by norm_num)
    (by rw [g1]; refine le_BB (le_Sm_of_pow (k := n + 11) ?_ (by omega))
        have := samples_le n; have e : 2 ^ (n + 11) = 2 * 2 ^ (n + 10) := by ring
        omega)
    (val := 2 * acceptCount n (s.1 41) (s.1 45) (s.1 52)) (by rw [g1]; ring)
  have g2 := t2.1.at 55 _ (mem_h _ _ _)
  have t3 := tr_ms (ms_le (BB n) 54 5 55 (one_le_BB n) (by norm_num) (by norm_num) (by norm_num))
    t2.1 (by norm_num) (by norm_num) trivial
    (val := if samples n ≤ 2 * acceptCount n (s.1 41) (s.1 45) (s.1 52) then 1 else 0)
    (by rw [g2, t2.1.fr 5 (by norm_num), hpar.sm])
  refine ⟨_, (tr_seqs t1 (tr_seqs t2 (tr_nil t3))).mono ?_, mem_h _ _ _⟩
  have h1 := loop_cost n 50 1
  norm_num at h1
  have := MC_le_U n 2
  have := MC_ge (BB n)
  have e1 : CRC n = 50 * U n 1 := by unfold CRC U; ring
  rw [e1]
  omega
lemma U_chain (n : ℕ) : 400 ≤ MC (BB n) ∧ MC (BB n) ≤ U n 1 ∧ U n 1 ≤ U n 2 ∧ U n 2 ≤ U n 3 ∧
    U n 3 ≤ U n 4 ∧ U n 4 ≤ U n 5 ∧ U n 5 ≤ U n 6 ∧ U n 6 ≤ U n 7 ∧ U n 7 ≤ U n 8 :=
  ⟨MC_ge _, MC_le_U n 1, U_mono n 1, U_mono n 2, U_mono n 3, U_mono n 4, U_mono n 5, U_mono n 6,
    U_mono n 7⟩
lemma count_ne_zero_iff (N : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((Finset.range N).filter p).card ≠ 0 ↔ ∃ j < N, p j := by
  rw [Ne, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp
lemma count_eq_zero_iff (N : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((Finset.range N).filter p).card = 0 ↔ ∀ j < N, ¬ p j := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp
lemma bit_ne_zero_iff (a i : ℕ) : bit a i ≠ 0 ↔ bit a i = 1 := by
  have := bit_le_one a i; omega
open Classical
def IND : IProg := seqs (cloop 13 52 53 51 54 HD) [mNot 50 51, mNot 50 50]
theorem ind_sp (n : ℕ) : Sp (BB n) IND 50 50 (Par n)
    (fun s => if inD n (s 41) (s 45) then 1 else 0) (96 * U n 3) := by
  apply sp_of_tr
  intro s hB hpar
  have c1 := cloop_sp 13 52 53 51 54 54 51 HD (Par n) (Par n)
    (fun s => samples n ≤ 2 * acceptCount n (s 41) (s 45) (s 52)) (BB n) (73 * U n 2)
    (one_le_BB n) (hd_sp n) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      intro s s' h
      rw [h 41 (by norm_num) (by norm_num) (by norm_num), h 45 (by norm_num) (by norm_num)
        (by norm_num), h 52 (by norm_num) (by norm_num) (by norm_num)])
    (by
      intro s0 s _ hp h _
      exact hp.congr (fun v hv => h v (by omega) (by omega) (by omega) (by omega)))
  have t1 := tr_sp c1 (bs_init _ s 50 hB) (by norm_num) le_rfl (by norm_num) hpar
    (val := ((Finset.range (2 ^ slots n)).filter
      (fun P => samples n ≤ 2 * acceptCount n (s.1 41) (s.1 45) P)).card)
    (by simp [Function.update_apply, hpar.pc])
  have t2 := tr_ms (ms_not (BB n) 50 51 (one_le_BB n)) t1.1 (by norm_num) (by norm_num) trivial
    rfl
  have g2 := t2.1.at 50 _ (mem_h _ _ _)
  have g1 := t2.1.at 51 _ (mem_f 50 _ (mem_h _ _ _) (by norm_num))
  have t3 := tr_ms (ms_not (BB n) 50 50 (one_le_BB n)) t2.1 (by norm_num) (by norm_num) trivial
    (val := if inD n (s.1 41) (s.1 45) then 1 else 0)
    (by
      rw [g2, t1.1.at 51 _ (mem_h _ _ _)]
      have := count_ne_zero_iff (2 ^ slots n)
        (fun P => samples n ≤ 2 * acceptCount n (s.1 41) (s.1 45) P)
      by_cases hi : inD n (s.1 41) (s.1 45)
      · have h2 := this.2 hi
        simp [hi, h2]
      · have h2 : ¬ _ := fun h => hi (this.1 h)
        simp [hi]
        simpa using h2)
  refine ⟨_, (tr_seqs t1 (tr_seqs t2 (tr_nil t3))).mono ?_, mem_h _ _ _⟩
  have h1 := loop_cost n 73 2
  norm_num at h1
  have := U_chain n
  omega
def SUB : IProg := seqs (mBit 47 35 45 100) [IND, mNot 50 50, mAnd 47 47 50]
theorem sub_sp (n : ℕ) : Sp (BB n) SUB 47 47 (Par n)
    (fun s => if bit (s 35) (s 45) = 1 ∧ ¬ inD n (s 41) (s 45) then 1 else 0) (100 * U n 3) := by
  apply sp_of_tr
  intro s hB hpar
  have hB2 := two_le_BB n
  have t1 := tr_ms (ms_bit (BB n) 47 35 45 hB2 (by norm_num) (by norm_num) (by norm_num))
    (bs_init _ s 47 hB) (by norm_num) (by norm_num) trivial rfl
  have t2 := tr_sp (ind_sp n) t1.1 (by norm_num) le_rfl (by norm_num)
    (hpar.congr (fun v hv => t1.1.fr v (by omega)))
    (val := if inD n (s.1 41) (s.1 45) then 1 else 0)
    (by rw [t1.1.fr 41 (by norm_num), t1.1.fr 45 (by norm_num)])
  have t3 := tr_ms (ms_not (BB n) 50 50 (one_le_BB n)) t2.1 (by norm_num) (by norm_num) trivial
    (val := if inD n (s.1 41) (s.1 45) then 0 else 1)
    (by rw [t2.1.at 50 _ (mem_h _ _ _)]; split_ifs <;> simp_all)
  have t4 := tr_ms (ms_and (BB n) 47 47 50 (one_le_BB n)) t3.1 (by norm_num) (by norm_num) trivial
    (val := if bit (s.1 35) (s.1 45) = 1 ∧ ¬ inD n (s.1 41) (s.1 45) then 1 else 0)
    (by
      rw [t3.1.at 50 _ (mem_h _ _ _),
        t3.1.at 47 _ (mem_f 50 _ (List.mem_cons_of_mem _ (List.mem_filter.2 ⟨mem_h _ _ _,
          by simp⟩)) (by norm_num))]
      have := bit_le_one (s.1 35) (s.1 45)
      by_cases hi : inD n (s.1 41) (s.1 45) <;> simp [hi, bit_ne_zero_iff])
  refine ⟨_, (tr_seqs t1 (tr_seqs t2 (tr_seqs t3 (tr_nil t4)))).mono ?_, mem_h _ _ _⟩
  have := U_chain n
  omega
def BADR : IProg := seqs (cloop 10 45 46 44 47 SUB)
  [cloop 10 45 46 48 50 IND, mLe 48 48 9 100, mNot 44 44, mAnd 43 44 48]
lemma dCard_eq (n r : ℕ) :
    ((Finset.range (2 ^ n)).filter (fun x => inD n r x)).card = dCard n r := by
  unfold dCard; congr
theorem badr_sp (n : ℕ) : Sp (BB n) BADR 43 43 (Par n)
    (fun s => if dCard n (s 41) ≤ capSize n ∧ (∀ x < 2 ^ n, bit (s 35) x = 1 → inD n (s 41) x)
      then 1 else 0) (240 * U n 4) := by
  apply sp_of_tr
  intro s hB hpar
  have c1 := cloop_sp 10 45 46 44 47 47 44 SUB (Par n) (Par n)
    (fun s => bit (s 35) (s 45) = 1 ∧ ¬ inD n (s 41) (s 45)) (BB n) (100 * U n 3)
    (one_le_BB n) (sub_sp n) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      intro s s' h
      rw [h 41 (by norm_num) (by norm_num) (by norm_num), h 45 (by norm_num) (by norm_num)
        (by norm_num), h 35 (by norm_num) (by norm_num) (by norm_num)])
    (by
      intro s0 s _ hp h _
      exact hp.congr (fun v hv => h v (by omega) (by omega) (by omega) (by omega)))
  have c2 := cloop_sp 10 45 46 48 50 50 45 IND (Par n) (Par n)
    (fun s => inD n (s 41) (s 45)) (BB n) (96 * U n 3)
    (one_le_BB n) (ind_sp n) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      intro s s' h
      rw [h 41 (by norm_num) (by norm_num) (by norm_num), h 45 (by norm_num) (by norm_num)
        (by norm_num)])
    (by
      intro s0 s _ hp h _
      exact hp.congr (fun v hv => h v (by omega) (by omega) (by omega) (by omega)))
  set c := ((Finset.range (2 ^ n)).filter
      (fun x => bit (s.1 35) x = 1 ∧ ¬ inD n (s.1 41) x)).card with hc
  have t1 := tr_sp c1 (bs_init _ s 43 hB) (by norm_num) le_rfl (by norm_num) hpar (val := c)
    (by simp [Function.update_apply, hpar.pn, hc])
  have t2 := tr_sp c2 t1.1 (by norm_num) (by norm_num) (by norm_num)
    (hpar.congr (fun v hv => t1.1.fr v (by omega))) (val := dCard n (s.1 41))
    (by
      rw [← dCard_eq]
      simp [Function.update_apply, t1.1.fr 10 (by norm_num), t1.1.fr 41 (by norm_num), hpar.pn])
  have t3 := tr_ms (ms_le (BB n) 48 48 9 (one_le_BB n) (by norm_num) (by norm_num) (by norm_num))
    t2.1 (by norm_num) (by norm_num) trivial
    (val := if dCard n (s.1 41) ≤ capSize n then 1 else 0)
    (by rw [t2.1.at 48 _ (mem_h _ _ _), t2.1.fr 9 (by norm_num), hpar.cap])
  have g44 : ((cloop 10 45 46 44 47 SUB).exec s).1 44 = c := t1.1.at 44 _ (mem_h _ _ _)
  have t4 := tr_ms (ms_not (BB n) 44 44 (one_le_BB n)) t3.1 (by norm_num) (by norm_num) trivial
    (val := if c = 0 then 1 else 0)
    (by rw [t3.1.at 44 c (by simp [List.mem_filter])])
  have t5 := tr_ms (ms_and (BB n) 43 44 48 (one_le_BB n)) t4.1 (by norm_num) (by norm_num) trivial
    (val := if dCard n (s.1 41) ≤ capSize n ∧
      (∀ x < 2 ^ n, bit (s.1 35) x = 1 → inD n (s.1 41) x) then 1 else 0)
    (by
      rw [t4.1.at 44 _ (mem_h _ _ _), t4.1.at 48 _ (mem_f 44 _ (mem_h _ _ _) (by norm_num))]
      have hiff : c = 0 ↔ ∀ x < 2 ^ n, bit (s.1 35) x = 1 → inD n (s.1 41) x := by
        rw [hc, count_eq_zero_iff]
        apply forall₂_congr; intro x _; tauto
      by_cases h1 : c = 0 <;> by_cases h2 : dCard n (s.1 41) ≤ capSize n <;>
        simp [h1, h2, ← hiff])
  refine ⟨_, (tr_seqs t1 (tr_seqs t2 (tr_seqs t3 (tr_seqs t4 (tr_nil t5))))).mono ?_, mem_h _ _ _⟩
  have h1 := loop_cost n 100 3
  have h2 := loop_cost n 96 3
  norm_num at h1 h2
  have := U_chain n
  omega
def GOOD : IProg := seqs (cloop 12 41 42 40 43 BADR) [mNot 39 40]
theorem good_sp (n : ℕ) : Sp (BB n) GOOD 39 39 (Par n)
    (fun s => if Good n (s 35) then 1 else 0) (262 * U n 5) := by
  apply sp_of_tr
  intro s hB hpar
  have c1 := cloop_sp 12 41 42 40 43 43 40 BADR (Par n) (Par n)
    (fun s => dCard n (s 41) ≤ capSize n ∧ (∀ x < 2 ^ n, bit (s 35) x = 1 → inD n (s 41) x))
    (BB n) (240 * U n 4)
    (one_le_BB n) (badr_sp n) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      intro s s' h
      rw [h 41 (by norm_num) (by norm_num) (by norm_num), h 35 (by norm_num) (by norm_num)
        (by norm_num)])
    (by
      intro s0 s _ hp h _
      exact hp.congr (fun v hv => h v (by omega) (by omega) (by omega) (by omega)))
  set c := ((Finset.range (2 ^ codeLen n)).filter (fun r => dCard n r ≤ capSize n ∧
      (∀ x < 2 ^ n, bit (s.1 35) x = 1 → inD n r x))).card with hc
  have t1 := tr_sp c1 (bs_init _ s 39 hB) (by norm_num) le_rfl (by norm_num) hpar (val := c)
    (by simp [Function.update_apply, hpar.rc, hc])
  have t2 := tr_ms (ms_not (BB n) 39 40 (one_le_BB n)) t1.1 (by norm_num) (by norm_num) trivial
    (val := if Good n (s.1 35) then 1 else 0)
    (by
      rw [t1.1.at 40 _ (mem_h _ _ _)]
      have hiff : c = 0 ↔ Good n (s.1 35) := by
        rw [hc, count_eq_zero_iff]; rfl
      by_cases h1 : c = 0 <;> simp [h1, ← hiff])
  refine ⟨_, (tr_seqs t1 (tr_nil t2)).mono ?_, mem_h _ _ _⟩
  have h1 := loop_cost n 240 4
  norm_num at h1
  have := U_chain n
  omega
def TEST : IProg := seqs (cloop 10 39 40 38 41 (mBit 41 35 39 100)) [mEq 38 38 8 100, GOOD, mAnd 37 38 39]
theorem test_sp (n : ℕ) : Sp (BB n) TEST 37 37 (Par n)
    (fun s => if Test n (s 35) then 1 else 0) (290 * U n 5) := by
  apply sp_of_tr
  intro s hB hpar
  have hb : Sp (BB n) (mBit 41 35 39 100) 41 41 (fun _ => True)
      (fun s => if bit (s 35) (s 39) = 1 then 1 else 0) (MC (BB n)) :=
    (sp_of_ms (ms_bit (BB n) 41 35 39 (two_le_BB n) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num)).congr (fun _ _ _ => trivial) (fun s _ _ => by
        have := bit_le_one (s 35) (s 39)
        by_cases h : bit (s 35) (s 39) = 1 <;> simp [h] <;> omega)
  have c1 := cloop_sp 10 39 40 38 41 41 38 (mBit 41 35 39 100) (Par n) (fun _ => True)
    (fun s => bit (s 35) (s 39) = 1) (BB n) (MC (BB n))
    (one_le_BB n) hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      intro s s' h
      rw [h 35 (by norm_num) (by norm_num) (by norm_num), h 39 (by norm_num) (by norm_num)
        (by norm_num)])
    (fun _ _ _ _ _ _ => trivial)
  have t1 := tr_sp c1 (bs_init _ s 37 hB) (by norm_num) le_rfl (by norm_num) hpar
    (val := popcount n (s.1 35))
    (by simp [Function.update_apply, hpar.pn, popcount])
  have t2 := tr_ms (ms_eq (BB n) 38 38 8 (one_le_BB n) (by norm_num) (by norm_num) (by norm_num))
    t1.1 (by norm_num) (by norm_num) trivial
    (val := if popcount n (s.1 35) = setSize n then 1 else 0)
    (by rw [t1.1.at 38 _ (mem_h _ _ _), t1.1.fr 8 (by norm_num), hpar.ss])
  have t3 := tr_sp (good_sp n) t2.1 (by norm_num) le_rfl (by norm_num)
    (hpar.congr (fun v hv => t2.1.fr v (by omega)))
    (val := if Good n (s.1 35) then 1 else 0) (by rw [t2.1.fr 35 (by norm_num)])
  have t4 := tr_ms (ms_and (BB n) 37 38 39 (one_le_BB n)) t3.1 (by norm_num) (by norm_num) trivial
    (val := if Test n (s.1 35) then 1 else 0)
    (by
      rw [t3.1.at 39 _ (mem_h _ _ _), t3.1.at 38 _ (List.mem_cons_of_mem _
        (List.mem_filter.2 ⟨mem_h _ _ _, by simp⟩))]
      unfold Test
      by_cases h1 : popcount n (s.1 35) = setSize n <;> by_cases h2 : Good n (s.1 35) <;>
        simp [h1, h2])
  refine ⟨_, (tr_seqs t1 (tr_seqs t2 (tr_seqs t3 (tr_nil t4)))).mono ?_, mem_h _ _ _⟩
  have h1 : (BB n + 1) * (MC (BB n) + 20) ≤ 21 * U n 1 := by
    have := loop_cost n 1 0
    have e : U n 0 = MC (BB n) := by unfold U; ring
    rw [e] at this; simpa using this
  have := U_chain n
  omega
def BODYA : IProg := seqs (cloop 31 35 36 34 37 TEST)
  [.copy 35 31, TEST, mBit 38 31 2 100, mNot 34 34, mAnd 33 34 37, mAnd 33 33 38]
def SelP (n xi S : ℕ) : Prop := (∀ S' < S, ¬ Test n S') ∧ Test n S ∧ bit S xi = 1
theorem bodya_sp (n : ℕ) : Sp (BB n) BODYA 33 33 (Par n)
    (fun s => if SelP n (s 2) (s 31) then 1 else 0) (610 * U n 6) := by
  apply sp_of_tr
  intro s hB hpar
  have c1 := cloop_sp 31 35 36 34 37 37 34 TEST (Par n) (Par n)
    (fun s => Test n (s 35)) (BB n) (290 * U n 5)
    (one_le_BB n) (test_sp n) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      intro s s' h
      rw [h 35 (by norm_num) (by norm_num) (by norm_num)])
    (by
      intro s0 s _ hp h _
      exact hp.congr (fun v hv => h v (by omega) (by omega) (by omega) (by omega)))
  set c := ((Finset.range (s.1 31)).filter (fun S => Test n S)).card with hc
  have t1 := tr_sp c1 (bs_init _ s 33 hB) (by norm_num) le_rfl (by norm_num) hpar (val := c)
    (by simp [Function.update_apply, hc])
  have t2 := tr_ms (ms_copy (BB n) 35 31) t1.1 (by norm_num) (by norm_num) trivial
    (val := s.1 31) (by rw [t1.1.fr 31 (by norm_num)])
  have t3 := tr_sp (test_sp n) t2.1 (by norm_num) le_rfl (by norm_num)
    (hpar.congr (fun v hv => t2.1.fr v (by omega)))
    (val := if Test n (s.1 31) then 1 else 0) (by rw [t2.1.at 35 _ (mem_h _ _ _)])
  have t4 := tr_ms (ms_bit (BB n) 38 31 2 (two_le_BB n) (by norm_num) (by norm_num) (by norm_num))
    t3.1 (by norm_num) (by norm_num) trivial (val := bit (s.1 31) (s.1 2))
    (by rw [t3.1.fr 31 (by norm_num), t3.1.fr 2 (by norm_num)])
  have g34 : ((cloop 31 35 36 34 37 TEST).exec s).1 34 = c := t1.1.at 34 _ (mem_h _ _ _)
  have t5 := tr_ms (ms_not (BB n) 34 34 (one_le_BB n)) t4.1 (by norm_num) (by norm_num) trivial
    (val := if c = 0 then 1 else 0)
    (by rw [t4.1.at 34 c (by simp [List.mem_filter])])
  have t6 := tr_ms (ms_and (BB n) 33 34 37 (one_le_BB n)) t5.1 (by norm_num) (by norm_num) trivial
    (val := if c = 0 ∧ Test n (s.1 31) then 1 else 0)
    (by
      rw [t5.1.at 34 _ (mem_h _ _ _), t5.1.at 37 _ (mem_f 34 _ (mem_f 38 _ (mem_h _ _ _)
        (by norm_num)) (by norm_num))]
      by_cases h1 : c = 0 <;> by_cases h2 : Test n (s.1 31) <;> simp [h1, h2])
  have t7 := tr_ms (ms_and (BB n) 33 33 38 (one_le_BB n)) t6.1 (by norm_num) (by norm_num) trivial
    (val := if SelP n (s.1 2) (s.1 31) then 1 else 0)
    (by
      rw [t6.1.at 33 _ (mem_h _ _ _), t6.1.at 38 _ (mem_f 33 _ (mem_f 34 _ (mem_h _ _ _)
        (by norm_num)) (by norm_num))]
      have hiff : c = 0 ↔ ∀ S' < s.1 31, ¬ Test n S' := by rw [hc, count_eq_zero_iff]
      unfold SelP
      have := bit_le_one (s.1 31) (s.1 2)
      by_cases h1 : c = 0 <;> by_cases h2 : Test n (s.1 31) <;>
        by_cases h3 : bit (s.1 31) (s.1 2) = 1 <;> simp [h1, h2, h3, ← hiff] <;> omega)
  refine ⟨_, (tr_seqs t1 (tr_seqs t2 (tr_seqs t3 (tr_seqs t4 (tr_seqs t5 (tr_seqs t6
    (tr_nil t7))))))).mono ?_, mem_h _ _ _⟩
  have h1 := loop_cost n 290 5
  norm_num at h1
  have := U_chain n
  omega
def OUTER : IProg := cloop 11 31 32 30 33 BODYA
theorem outer_sp (n : ℕ) : Sp (BB n) OUTER 30 30 (Par n)
    (fun s => ((Finset.range (2 ^ 2 ^ n)).filter (fun S => SelP n (s 2) S)).card)
    (630 * U n 7) := by
  have c1 := cloop_sp 11 31 32 30 33 33 30 BODYA (Par n) (Par n)
    (fun s => SelP n (s 2) (s 31)) (BB n) (610 * U n 6)
    (one_le_BB n) (bodya_sp n) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      intro s s' h
      rw [h 31 (by norm_num) (by norm_num) (by norm_num), h 2 (by norm_num) (by norm_num)
        (by norm_num)])
    (by
      intro s0 s _ hp h _
      exact hp.congr (fun v hv => h v (by omega) (by omega) (by omega) (by omega)))
  refine (c1.congr (fun _ _ h => h) ?_).mono ?_
  · intro s _ hp
    simp [Function.update_apply, hp.mm]
  · have h1 := loop_cost n 610 6
    norm_num at h1
    exact h1
end IPPComplexities.Unconditional.Diag.Alg
namespace IPPComplexities.Unconditional.Diag.Alg
open IPPComplexities.Unconditional.Diag
def INITA : IProg := seqs (mSetc 23 16) [mDiv 3 1 23 100, .copy 14 3, .inc 14, mPow2 4 14 100, mAdd 25 1 4 100, .inc 25, mSetc 24 256, mMul 5 24 25 100]
def INITB : IProg := seqs (.copy 6 1) [.inc 6, .inc 6, .inc 6, mMul 26 5 4 100, mMul 7 26 6 100]
def INITC : IProg := seqs (mSetc 27 4) [mDiv 28 1 27 100, mPow2 8 28 100, mSetc 29 2, mDiv 26 1 29 100, mAdd 26 28 26 100, mPow2 9 26 100]
def INITD : IProg := seqs (mPow2 10 1 100) [mPow2 11 10 100, mPow2 12 7 100, mPow2 13 4 100, mPow2 15 6 100, mSetc 16 8, mSetc 17 0, mSetc 18 1, mSetc 19 2, mSetc 20 3, mSetc 21 4, mSetc 22 5]
def INIT : IProg := seqs INITA [INITB, INITC, INITD]
lemma big_le_BB (n : ℕ) : 2 ^ 20 ≤ BB n := le_BB (pow_le_Sm n 20 (by omega))
theorem initA_tr (n : ℕ) (st0 st : IState) (h1 : st0.1 1 = n)
    (hs : BS (BB n) st0 3 [] st) :
    Tr (BB n) st0 3 INITA st [(3, dep n), (14, dep n + 1), (4, slots n), (5, samples n)] (40 * MC (BB n)) := by
  set B := BB n with hBdef
  have hbig := big_le_BB n
  have hn : n ≤ 2 ^ n := (n_lt_pow n).le
  have hsl := slots_le n
  have e1 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have e2 : 2 ^ (n + 2) = 4 * 2 ^ n := by ring
  have hsm4 : 2 ^ (n + 2) ≤ Sm n := pow_le_Sm n _ (by omega)
  have hSB := Sm_le_BB n
  have u1 := tr_ms (ms_setc B 23 16 (by omega)) hs (by norm_num)
    (by norm_num) trivial rfl
  have u2 := tr_ms (ms_div B 3 1 23 (by norm_num) (by norm_num) (by norm_num)) u1.1 le_rfl
    (by norm_num) trivial (val := dep n)
    (by rw [u1.1.fr 1 (by norm_num), h1, u1.1.at 23 16 (by simp)]; rfl)
  have u3 := tr_ms (ms_copy B 14 3) u2.1 (by norm_num) (by norm_num) trivial (val := dep n)
    (by rw [u2.1.at 3 (dep n) (by simp [List.mem_filter])])
  have u4 := tr_ms (ms_inc B 14) u3.1 (by norm_num) (by norm_num)
    (by rw [u3.1.at 14 (dep n) (by simp [List.mem_filter])]; have := dep_le n; omega)
    (val := dep n + 1) (by rw [u3.1.at 14 (dep n) (by simp [List.mem_filter])])
  have u5 := tr_ms (ms_pow2 B 4 14 (by norm_num) (by norm_num)) u4.1 (by norm_num) (by norm_num)
    (by rw [u4.1.at 14 (dep n + 1) (by simp [List.mem_filter])]
        exact le_BB (slots_le_Sm n))
    (val := slots n) (by rw [u4.1.at 14 (dep n + 1) (by simp [List.mem_filter])]; rfl)
  have u6 := tr_ms (ms_add B 25 1 4 (by norm_num) (by norm_num) (by norm_num)) u5.1 (by norm_num)
    (by norm_num)
    (by rw [u5.1.fr 1 (by norm_num), h1, u5.1.at 4 (slots n) (by simp [List.mem_filter])]
        omega)
    (val := n + slots n)
    (by rw [u5.1.fr 1 (by norm_num), h1, u5.1.at 4 (slots n) (by simp [List.mem_filter])])
  have u7 := tr_ms (ms_inc B 25) u6.1 (by norm_num) (by norm_num)
    (by rw [u6.1.at 25 (n + slots n) (by simp [List.mem_filter])]; omega)
    (val := n + slots n + 1) (by rw [u6.1.at 25 (n + slots n) (by simp [List.mem_filter])])
  have u8 := tr_ms (ms_setc B 24 256 (by omega)) u7.1 (by norm_num) (by norm_num) trivial rfl
  have u9 := tr_ms (ms_mul B 5 24 25 (by norm_num) (by norm_num) (by norm_num)) u8.1 (by norm_num)
    (by norm_num)
    (by rw [u8.1.at 24 256 (by simp [List.mem_filter]),
          u8.1.at 25 (n + slots n + 1) (by simp [List.mem_filter])]
        exact le_BB (samples_le_Sm n))
    (val := samples n)
    (by rw [u8.1.at 24 256 (by simp [List.mem_filter]),
          u8.1.at 25 (n + slots n + 1) (by simp [List.mem_filter])]; rfl)
  refine ((tr_seqs u1 (tr_seqs u2 (tr_seqs u3 (tr_seqs u4 (tr_seqs u5 (tr_seqs u6 (tr_seqs u7 (tr_seqs u8 (tr_nil u9))))))))).mono (by have := MC_ge B; omega)).weaken ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> simp [List.mem_filter]
theorem initB_tr (n : ℕ) (st0 st : IState) (h1 : st0.1 1 = n)
    (hs : BS (BB n) st0 3 [(3, dep n), (14, dep n + 1), (4, slots n), (5, samples n)] st) :
    Tr (BB n) st0 3 INITB st [(3, dep n), (14, dep n + 1), (4, slots n), (5, samples n), (6, width n), (7, codeLen n)] (40 * MC (BB n)) := by
  set B := BB n with hBdef
  have hbig := big_le_BB n
  have hn : n ≤ 2 ^ n := (n_lt_pow n).le
  have hsl := slots_le n
  have e1 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have e2 : 2 ^ (n + 2) = 4 * 2 ^ n := by ring
  have hsm4 : 2 ^ (n + 2) ≤ Sm n := pow_le_Sm n _ (by omega)
  have hSB := Sm_le_BB n
  have u1 := tr_ms (ms_copy B 6 1) hs (by norm_num) (by norm_num) trivial (val := n)
    (by rw [hs.fr 1 (by norm_num), h1])
  have u2 := tr_ms (ms_inc B 6) u1.1 (by norm_num) (by norm_num)
    (by rw [u1.1.at 6 n (by simp [List.mem_filter])]; omega)
    (val := n + 1) (by rw [u1.1.at 6 n (by simp [List.mem_filter])])
  have u3 := tr_ms (ms_inc B 6) u2.1 (by norm_num) (by norm_num)
    (by rw [u2.1.at 6 (n + 1) (by simp [List.mem_filter])]; omega)
    (val := n + 2) (by rw [u2.1.at 6 (n + 1) (by simp [List.mem_filter])])
  have u4 := tr_ms (ms_inc B 6) u3.1 (by norm_num) (by norm_num)
    (by rw [u3.1.at 6 (n + 2) (by simp [List.mem_filter])]; omega)
    (val := width n) (by rw [u3.1.at 6 (n + 2) (by simp [List.mem_filter])]; rfl)
  have u5 := tr_ms (ms_mul B 26 5 4 (by norm_num) (by norm_num) (by norm_num)) u4.1
    (by norm_num) (by norm_num)
    (by rw [u4.1.at 5 (samples n) (by simp [List.mem_filter]),
          u4.1.at 4 (slots n) (by simp [List.mem_filter])]
        exact mul_le_BB (samples_le_Sm n) (slots_le_Sm n))
    (val := samples n * slots n)
    (by rw [u4.1.at 5 (samples n) (by simp [List.mem_filter]),
          u4.1.at 4 (slots n) (by simp [List.mem_filter])])
  have u6 := tr_ms (ms_mul B 7 26 6 (by norm_num) (by norm_num) (by norm_num)) u5.1
    (by norm_num) (by norm_num)
    (by rw [u5.1.at 26 (samples n * slots n) (by simp [List.mem_filter]),
          u5.1.at 6 (width n) (by simp [List.mem_filter])]
        exact le_BB (codeLen_le_Sm n))
    (val := codeLen n)
    (by rw [u5.1.at 26 (samples n * slots n) (by simp [List.mem_filter]),
          u5.1.at 6 (width n) (by simp [List.mem_filter])]; rfl)
  refine ((tr_seqs u1 (tr_seqs u2 (tr_seqs u3 (tr_seqs u4 (tr_seqs u5 (tr_nil u6)))))).mono (by have := MC_ge B; omega)).weaken ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [List.mem_filter]
theorem initC_tr (n : ℕ) (st0 st : IState) (h1 : st0.1 1 = n)
    (hs : BS (BB n) st0 3 [(3, dep n), (14, dep n + 1), (4, slots n), (5, samples n), (6, width n), (7, codeLen n)] st) :
    Tr (BB n) st0 3 INITC st [(3, dep n), (14, dep n + 1), (4, slots n), (5, samples n), (6, width n), (7, codeLen n), (8, setSize n), (9, capSize n)] (40 * MC (BB n)) := by
  set B := BB n with hBdef
  have hbig := big_le_BB n
  have hn : n ≤ 2 ^ n := (n_lt_pow n).le
  have hsl := slots_le n
  have e1 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have e2 : 2 ^ (n + 2) = 4 * 2 ^ n := by ring
  have hsm4 : 2 ^ (n + 2) ≤ Sm n := pow_le_Sm n _ (by omega)
  have hSB := Sm_le_BB n
  have u1 := tr_ms (ms_setc B 27 4 (by omega)) hs (by norm_num) (by norm_num) trivial rfl
  have u2 := tr_ms (ms_div B 28 1 27 (by norm_num) (by norm_num) (by norm_num)) u1.1
    (by norm_num) (by norm_num) trivial (val := n / 4)
    (by rw [u1.1.fr 1 (by norm_num), h1, u1.1.at 27 4 (by simp [List.mem_filter])])
  have u3 := tr_ms (ms_pow2 B 8 28 (by norm_num) (by norm_num)) u2.1 (by norm_num) (by norm_num)
    (by rw [u2.1.at 28 (n / 4) (by simp [List.mem_filter])]; exact le_BB (setSize_le_Sm n))
    (val := setSize n) (by rw [u2.1.at 28 (n / 4) (by simp [List.mem_filter])]; rfl)
  have u4 := tr_ms (ms_setc B 29 2 (by omega)) u3.1 (by norm_num) (by norm_num) trivial rfl
  have u5 := tr_ms (ms_div B 26 1 29 (by norm_num) (by norm_num) (by norm_num)) u4.1
    (by norm_num) (by norm_num) trivial (val := n / 2)
    (by rw [u4.1.fr 1 (by norm_num), h1, u4.1.at 29 2 (by simp [List.mem_filter])])
  have u6 := tr_ms (ms_add B 26 28 26 (by norm_num) (by norm_num) (by norm_num)) u5.1
    (by norm_num) (by norm_num)
    (by rw [u5.1.at 28 (n / 4) (by simp [List.mem_filter]),
          u5.1.at 26 (n / 2) (by simp [List.mem_filter])]; omega)
    (val := n / 4 + n / 2)
    (by rw [u5.1.at 28 (n / 4) (by simp [List.mem_filter]),
          u5.1.at 26 (n / 2) (by simp [List.mem_filter])])
  have u7 := tr_ms (ms_pow2 B 9 26 (by norm_num) (by norm_num)) u6.1 (by norm_num) (by norm_num)
    (by rw [u6.1.at 26 (n / 4 + n / 2) (by simp [List.mem_filter])]
        exact le_BB (capSize_le_Sm n))
    (val := capSize n) (by rw [u6.1.at 26 (n / 4 + n / 2) (by simp [List.mem_filter])]; rfl)
  refine ((tr_seqs u1 (tr_seqs u2 (tr_seqs u3 (tr_seqs u4 (tr_seqs u5 (tr_seqs u6 (tr_nil u7))))))).mono (by have := MC_ge B; omega)).weaken ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [List.mem_filter]
theorem initD_tr (n : ℕ) (st0 st : IState) (h1 : st0.1 1 = n)
    (hs : BS (BB n) st0 3 [(3, dep n), (14, dep n + 1), (4, slots n), (5, samples n), (6, width n), (7, codeLen n), (8, setSize n), (9, capSize n)] st) :
    Tr (BB n) st0 3 INITD st [(3, dep n), (14, dep n + 1), (4, slots n), (5, samples n), (6, width n), (7, codeLen n), (8, setSize n), (9, capSize n), (10, 2 ^ n), (11, 2 ^ 2 ^ n), (12, 2 ^ codeLen n), (13, 2 ^ slots n), (15, 2 ^ width n), (16, 8), (17, 0), (18, 1), (19, 2), (20, 3), (21, 4), (22, 5)] (40 * MC (BB n)) := by
  set B := BB n with hBdef
  have hbig := big_le_BB n
  have hn : n ≤ 2 ^ n := (n_lt_pow n).le
  have hsl := slots_le n
  have e1 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have e2 : 2 ^ (n + 2) = 4 * 2 ^ n := by ring
  have hsm4 : 2 ^ (n + 2) ≤ Sm n := pow_le_Sm n _ (by omega)
  have hSB := Sm_le_BB n
  have u1 := tr_ms (ms_pow2 B 10 1 (by norm_num) (by norm_num)) hs (by norm_num) (by norm_num)
    (by rw [hs.fr 1 (by norm_num), h1]; exact le_BB (pow_n_le_Sm n))
    (val := 2 ^ n) (by rw [hs.fr 1 (by norm_num), h1])
  have u2 := tr_ms (ms_pow2 B 11 10 (by norm_num) (by norm_num)) u1.1 (by norm_num)
    (by norm_num)
    (by rw [u1.1.at 10 (2 ^ n) (by simp [List.mem_filter])]; exact pow_pow_le n)
    (val := 2 ^ 2 ^ n) (by rw [u1.1.at 10 (2 ^ n) (by simp [List.mem_filter])])
  have u3 := tr_ms (ms_pow2 B 12 7 (by norm_num) (by norm_num)) u2.1 (by norm_num)
    (by norm_num)
    (by rw [u2.1.at 7 (codeLen n) (by simp [List.mem_filter])]; exact pow_codeLen_le n)
    (val := 2 ^ codeLen n) (by rw [u2.1.at 7 (codeLen n) (by simp [List.mem_filter])])
  have u4 := tr_ms (ms_pow2 B 13 4 (by norm_num) (by norm_num)) u3.1 (by norm_num)
    (by norm_num)
    (by rw [u3.1.at 4 (slots n) (by simp [List.mem_filter])]; exact pow_slots_le n)
    (val := 2 ^ slots n) (by rw [u3.1.at 4 (slots n) (by simp [List.mem_filter])])
  have u5 := tr_ms (ms_pow2 B 15 6 (by norm_num) (by norm_num)) u4.1 (by norm_num)
    (by norm_num)
    (by rw [u4.1.at 6 (width n) (by simp [List.mem_filter])]; exact pow_width_le n)
    (val := 2 ^ width n) (by rw [u4.1.at 6 (width n) (by simp [List.mem_filter])])
  have u6 := tr_ms (ms_setc B 16 8 (by omega)) u5.1 (by norm_num) (by norm_num) trivial rfl
  have u7 := tr_ms (ms_setc B 17 0 (by omega)) u6.1 (by norm_num) (by norm_num) trivial rfl
  have u8 := tr_ms (ms_setc B 18 1 (by omega)) u7.1 (by norm_num) (by norm_num) trivial rfl
  have u9 := tr_ms (ms_setc B 19 2 (by omega)) u8.1 (by norm_num) (by norm_num) trivial rfl
  have u10 := tr_ms (ms_setc B 20 3 (by omega)) u9.1 (by norm_num) (by norm_num) trivial rfl
  have u11 := tr_ms (ms_setc B 21 4 (by omega)) u10.1 (by norm_num) (by norm_num) trivial rfl
  have u12 := tr_ms (ms_setc B 22 5 (by omega)) u11.1 (by norm_num) (by norm_num) trivial rfl
  refine ((tr_seqs u1 (tr_seqs u2 (tr_seqs u3 (tr_seqs u4 (tr_seqs u5 (tr_seqs u6 (tr_seqs u7 (tr_seqs u8 (tr_seqs u9 (tr_seqs u10 (tr_seqs u11 (tr_nil u12)))))))))))).mono (by have := MC_ge B; omega)).weaken ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [List.mem_filter]
theorem init_tr (n : ℕ) (st : IState) (h1 : st.1 1 = n) (hall : AllLe (BB n) st.1) :
    ∃ L, Tr (BB n) st 3 INIT st L (200 * MC (BB n)) ∧ Par n (INIT.exec st).1 := by
  unfold INIT
  have a := initA_tr n st st h1 (bs_init _ st 3 hall)
  have b := initB_tr n st _ h1 a.1
  have c := initC_tr n st _ h1 b.1
  have d := initD_tr n st _ h1 c.1
  have T := tr_seqs a (tr_seqs b (tr_seqs c (tr_nil d)))
  refine ⟨_, T.mono (by have := MC_ge (BB n); omega), ?_⟩
  have hs := T.1
  constructor
  · rw [hs.fr 1 (by norm_num), h1]
  all_goals exact hs.at _ _ (by simp)
lemma Tr.lower {B : ℕ} {s0 : IState} {lo lo' : ℕ} {p : IProg} {s : IState} {L : List (ℕ × ℕ)}
    {C : ℕ} (h : Tr B s0 lo p s L C) (hl : lo' ≤ lo) : Tr B s0 lo' p s L C :=
  ⟨h.1.lower hl, h.2⟩
def MAIN : IProg := seqs (.read 1 2) [INIT, OUTER, .copy 0 30]
lemma idx_lt : ∀ w : List Bool, idx w < 2 ^ w.length
  | [] => by simp [idx]
  | b :: w => by
    have := idx_lt w
    simp only [idx, List.length_cons, pow_succ]
    split_ifs <;> omega
open Classical in
lemma alg_iff (w : List Bool) :
    (∃ S < 2 ^ 2 ^ w.length, SelP w.length (idx w) S) ↔ alg w = true := by
  unfold alg
  cases hs : search w.length with
  | none =>
    simp only [Bool.false_eq_true, iff_false, not_exists, not_and]
    unfold search at hs
    rw [List.find?_range_eq_none] at hs
    rintro S hS ⟨_, hT, _⟩
    have := hs S hS
    simp_all
  | some S =>
    simp only [decide_eq_true_eq]
    unfold search at hs
    rw [List.find?_range_eq_some] at hs
    obtain ⟨hT, hmem, hmin⟩ := hs
    constructor
    · rintro ⟨S', hS', hmin', hT', hb⟩
      have : S' = S := by
        rcases lt_trichotomy S' S with h | h | h
        · exfalso; have := hmin S' h; simp_all
        · exact h
        · exfalso; exact hmin' S h (by simpa using hT)
      subst this; exact hb
    · intro hb
      exact ⟨S, List.mem_range.1 hmem, fun S' h => by have := hmin S' h; simpa using this,
        by simpa using hT, hb⟩
lemma read_cost_le (n : ℕ) : (n + 1) * 2 ^ (n + 1) ≤ BB n := by
  have h1 : n + 1 ≤ 2 ^ (n + 1) := (Nat.lt_two_pow_self).le
  have h2 : (n + 1) * 2 ^ (n + 1) ≤ 2 ^ (2 * n + 2) := by
    calc (n + 1) * 2 ^ (n + 1) ≤ 2 ^ (n + 1) * 2 ^ (n + 1) := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (2 * n + 2) := by rw [← pow_add]; ring_nf
  exact h2.trans (le_BB (pow_le_Sm n _ (by omega)))
open Classical in
theorem main_spec (w : List Bool) :
    (MAIN.exec ((fun _ => 0), w)).1 0 =
      ((Finset.range (2 ^ 2 ^ w.length)).filter (fun S => SelP w.length (idx w) S)).card ∧
    MAIN.cost ((fun _ => 0), w) ≤ 900 * U w.length 7 := by
  set n := w.length with hn
  set B := BB n with hBdef
  set s0 : IState := ((fun _ => 0), w) with hs0
  set st1 : IState := (IProg.read 1 2).exec s0 with hst1
  have h1 : st1.1 1 = n := by simp [hst1, hs0, IProg.exec, Function.update_apply, hn]
  have h2 : st1.1 2 = idx w := by simp [hst1, hs0, IProg.exec, Function.update_apply]
  have h0 : ∀ v, v ≠ 1 → v ≠ 2 → st1.1 v = 0 := by
    intro v a b; simp [hst1, hs0, IProg.exec, Function.update_apply, a, b]
  have hall : AllLe B st1.1 := by
    intro v
    have := idx_lt w
    rw [← hn] at this
    have := pow_n_le_Sm n
    have := n_lt_pow n
    have := Sm_le_BB n
    by_cases a : v = 1
    · subst a; rw [h1]; omega
    by_cases b : v = 2
    · subst b; rw [h2]; omega
    rw [h0 v a b]; omega
  obtain ⟨L, hI, hpar⟩ := init_tr n st1 h1 hall
  have hO := tr_sp (outer_sp n) hI.1 (by norm_num) le_rfl (by norm_num) hpar
    (val := ((Finset.range (2 ^ 2 ^ n)).filter (fun S => SelP n (idx w) S)).card)
    (by rw [hI.1.fr 2 (by norm_num), h2])
  have hC := tr_ms (ms_copy B 0 30) (hO.1.lower (lo' := 0) (by norm_num)) le_rfl (by norm_num)
    trivial (val := ((Finset.range (2 ^ 2 ^ n)).filter (fun S => SelP n (idx w) S)).card)
    (by rw [hO.1.at 30 _ (mem_h _ _ _)])
  have T := tr_seqs (hI.lower (lo' := 0) (by norm_num))
    (tr_seqs (hO.lower (lo' := 0) (by norm_num)) (tr_nil hC))
  have he : MAIN.exec s0 = (seqs INIT [OUTER, .copy 0 30]).exec st1 := by
    rw [MAIN, exec_seqs_cons]
  have hc : MAIN.cost s0 = (IProg.read 1 2).cost s0 +
      (seqs INIT [OUTER, .copy 0 30]).cost st1 + 1 := by
    rw [MAIN, cost_seqs_cons]
  refine ⟨by rw [he]; exact T.1.at 0 _ (mem_h _ _ _), ?_⟩
  have hr : (IProg.read 1 2).cost s0 = (n + 1) * 2 ^ (n + 1) := by
    simp [IProg.cost, hs0, hn]
  rw [hc, hr]
  have := T.2
  have := read_cost_le n
  have := le_MC B
  have : MC B = MC (BB n) := rfl
  have := U_chain n
  omega
lemma final_bound (n : ℕ) : 900 * U n 7 ≤ 2 ^ 2 ^ (32 * (n + 1)) := by
  set E := 2 ^ (16 * (n + 1)) with hE
  have hE16 : 2 ^ 16 ≤ E := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hB : BB n = 2 ^ E := rfl
  have hEE : 2 ^ (32 * (n + 1)) = E * E := by rw [hE, ← pow_add]; ring_nf
  unfold U MC
  rw [hB, hEE]
  have h1 : 2 ^ E + 1 ≤ 2 ^ (E + 1) := by
    rw [pow_succ]; have := Nat.one_le_two_pow (n := E); omega
  calc 900 * ((2 ^ E + 1) ^ 7 * (400 * (2 ^ E + 1) ^ 2)) = 360000 * (2 ^ E + 1) ^ 9 := by ring
    _ ≤ 2 ^ 19 * (2 ^ (E + 1)) ^ 9 := by gcongr; norm_num
    _ = 2 ^ (9 * E + 28) := by rw [← pow_mul, ← pow_add]; ring_nf
    _ ≤ 2 ^ (E * E) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
end IPPComplexities.Unconditional.Diag.Alg
namespace IPPComplexities.Unconditional.Diag
theorem _root_.solution : ∃ (p : IProg) (a : ℕ), ∀ w : List Bool,
    ((p.exec ((fun _ => 0), w)).1 0 ≠ 0 ↔ alg w = true) ∧
      p.cost ((fun _ => 0), w) ≤ 2 ^ 2 ^ (a * (w.length + 1)) := by
  classical
  refine ⟨Alg.MAIN, 32, fun w => ?_⟩
  obtain ⟨h1, h2⟩ := Alg.main_spec w
  refine ⟨?_, h2.trans (Alg.final_bound _)⟩
  rw [h1, Alg.count_ne_zero_iff]
  exact Alg.alg_iff w
end IPPComplexities.Unconditional.Diag
