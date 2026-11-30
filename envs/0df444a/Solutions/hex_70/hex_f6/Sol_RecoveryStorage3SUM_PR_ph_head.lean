-- Prove2me | solution 1 for RecoveryStorage3SUM.PR.ph_head
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:46:14.343235+00:00
-- url     : https://prove2.me/submissions/246d7085-9132-435e-a673-cb7465a1fb46

import Mathlib
import Definitions.hex_06.hex_02.Def_RecoveryStorage3SUM_PR

set_option autoImplicit false

namespace RS3_PR1

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR

variable {w : ℕ} {E : Env}

abbrev nv (w : ℕ) (a : ℕ) : BitVec w := iv w (a : ℤ)

theorem nv_toInt {a : ℕ} (h : (a : ℤ) < 2 ^ (w - 1)) : (nv w a).toInt = a :=
  toInt_iv_nat (by positivity) h

theorem nv_toNat {a : ℕ} (h : (a : ℤ) < 2 ^ (w - 1)) : (nv w a).toNat = a := by
  have hw : (2 : ℤ) ^ (w - 1) ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) (Nat.sub_le w 1)
  rw [toNat_iv (by positivity) (by linarith)]; simp

theorem nv_nonneg {a : ℕ} (ha : (a : ℤ) < 2 ^ (w - 1)) : 0 ≤ (nv w a).toInt := by
  rw [nv_toInt ha]; positivity

theorem natv {A : St w} {x : Fin NV} {a : ℕ} (h : A.v x = nv w a) (ha : (a : ℤ) < 2 ^ (w - 1)) :
    A.nat x = a := by
  unfold St.nat; rw [h, nv_toInt ha]; simp

theorem r_setc (x : Fin NV) (k : ℤ) (A : St w) (c : ℕ) :
    Runs E (.setc x k) A c (cC k) (fun B d => B = A.setv x (BitVec.ofInt w k) ∧ d = c) :=
  Runs.prim (HExec.setc x k A c)

theorem r_mov (x y : Fin NV) (A : St w) (c : ℕ) :
    Runs E (.mov x y) A c 2 (fun B d => B = A.setv x (A.v y) ∧ d = c) :=
  Runs.prim (HExec.mov x y A c)

theorem r_add (x y z : Fin NV) (A : St w) (c : ℕ) :
    Runs E (.add x y z) A c 1 (fun B d => B = A.setv x (A.v y + A.v z) ∧ d = c) :=
  Runs.prim (HExec.add x y z A c)

theorem r_sub (x y z : Fin NV) (A : St w) (c : ℕ) :
    Runs E (.sub x y z) A c 1 (fun B d => B = A.setv x (A.v y - A.v z) ∧ d = c) :=
  Runs.prim (HExec.sub x y z A c)

theorem r_mul (x y z : Fin NV) (A : St w) (c : ℕ) :
    Runs E (.mul x y z) A c 1 (fun B d => B = A.setv x (A.v y * A.v z) ∧ d = c) :=
  Runs.prim (HExec.mul x y z A c)

theorem r_aget (x : Fin NV) (t : Fin NA) (i : Fin NV) (A : St w) (c : ℕ) {k : ℕ}
    (hi : A.v i = nv w k) (hk : (k : ℤ) < 2 ^ (w - 1)) (hW : Win w k) :
    Runs E (.aget x t i) A c 30 (fun B d => B = A.setv x (A.a t k) ∧ d = c) := by
  have h0 : 0 ≤ (A.v i).toInt := by rw [hi]; exact nv_nonneg hk
  have hn : A.nat i = k := natv hi hk
  have := HExec.aget (E := E) x t i A c h0 (by rw [hn]; exact hW)
  rw [hn] at this
  exact (Runs.prim this).mono (cA_le t) (fun _ _ h => h)

theorem r_aset (t : Fin NA) (i y : Fin NV) (A : St w) (c : ℕ) {k : ℕ}
    (hi : A.v i = nv w k) (hk : (k : ℤ) < 2 ^ (w - 1)) (hW : Win w k) :
    Runs E (.aset t i y) A c 30 (fun B d => B = A.seta t k (A.v y) ∧ d = c) := by
  have h0 : 0 ≤ (A.v i).toInt := by rw [hi]; exact nv_nonneg hk
  have hn : A.nat i = k := natv hi hk
  have := HExec.aset (E := E) t i y A c h0 (by rw [hn]; exact hW)
  rw [hn] at this
  exact (Runs.prim this).mono (cA_le t) (fun _ _ h => h)

theorem r_eget (x p : Fin NV) (A : St w) (c : ℕ) {k : ℕ}
    (hi : A.v p = nv w k) (hk : (k : ℤ) < 2 ^ (w - 1)) :
    Runs E (.eget x p) A c 1 (fun B d => B = A.setv x (A.e k) ∧ d = c) := by
  have h0 : 0 ≤ (A.v p).toInt := by rw [hi]; exact nv_nonneg hk
  have hn : A.nat p = k := natv hi hk
  have := HExec.eget (E := E) x p A c h0
  rw [hn] at this
  exact Runs.prim this

theorem r_eset (p y : Fin NV) (A : St w) (c : ℕ) {k : ℕ}
    (hi : A.v p = nv w k) (hk : (k : ℤ) < 2 ^ (w - 1)) :
    Runs E (.eset p y) A c 1 (fun B d => B = A.sete k (A.v y) ∧ d = c) := by
  have h0 : 0 ≤ (A.v p).toInt := by rw [hi]; exact nv_nonneg hk
  have hn : A.nat p = k := natv hi hk
  have := HExec.eset (E := E) p y A c h0
  rw [hn] at this
  exact Runs.prim this

theorem Runs.bind' {s1 s2 : HS} {A A1 : St w} {c c1 k1 k2 k : ℕ} {P : St w → ℕ → Prop}
    (h1 : Runs E s1 A c k1 (fun B d => B = A1 ∧ d = c1)) (h2 : Runs E s2 A1 c1 k2 P)
    (hk : k1 + k2 ≤ k) : Runs E (.seq s1 s2) A c k P :=
  (Runs.seq h1 (fun _ _ h => h.1 ▸ h.2 ▸ h2)).mono hk (fun _ _ h => h)

theorem Runs.last {s : HS} {A A1 : St w} {c c1 k : ℕ} {P : St w → ℕ → Prop}
    (h1 : Runs E s A c k (fun B d => B = A1 ∧ d = c1)) (hP : P A1 c1) : Runs E s A c k P :=
  h1.mono le_rfl (fun _ _ h => h.1 ▸ h.2 ▸ hP)

theorem w_lt {w : ℕ} (h : 16 ≤ w) : (w : ℤ) < 2 ^ (w - 1) := by
  have h1 := Nat.lt_two_pow_self (n := w - 2)
  have h2 : 2 ^ (w - 1) = 2 * 2 ^ (w - 2) := by
    rw [← pow_succ']; congr 1; omega
  exact_mod_cast (show w < 2 ^ (w - 1) by omega)

theorem vi_eq {A : St w} {x : Fin NV} {z : ℤ} (h : (A.v x).toInt = z) : A.v x = iv w z := by
  rw [← h, iv_toInt]

end RS3_PR1

namespace RS3_PR1
open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.PR

def outArr (t : Fin NA) (i n cv one x p base : Fin NV) : HS :=
  forLoop i n cv one (.seq (.aget x t i) (.seq (.add p base i) (.eset p x)))

theorem outArr_free (t : Fin NA) (i n cv one x p base : Fin NV) :
    (outArr t i n cv one x p base).EvalFree := by
  simp [outArr, forLoop, HS.EvalFree]

theorem outArr_runs {w : ℕ} {E : Env} (t : Fin NA) (i n cv one x p base : Fin NV)
    (hd : [i, n, cv, one, x, p, base].Nodup)
    (N B0 : ℕ) (hN : ((B0 + N : ℕ) : ℤ) < 2 ^ (w - 1)) (hW : Win w N) (A : St w) (c : ℕ)
    (hn : (A.v n).toInt = N) (hb : A.v base = nv w B0) :
    Runs E (outArr t i n cv one x p base) A c (N * 39 + 12) (fun A' c' =>
      c' = c ∧ A'.a = A.a ∧ (∀ z, z ≠ i → z ≠ cv → z ≠ one → z ≠ x → z ≠ p → A'.v z = A.v z) ∧
      (∀ m, A'.e m = if B0 ≤ m ∧ m < B0 + N then A.a t (m - B0) else A.e m)) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd
  obtain ⟨⟨hin, hicv, hione, hix, hip, hib⟩, ⟨hncv, hnone, hnx, hnp, hnb⟩, ⟨hcvone, hcvx, hcvp, hcvb⟩,
    ⟨honex, honep, honeb⟩, ⟨hxp, hxb⟩, hpb, -⟩ := hd
  let Inv : ℕ → St w → ℕ → Prop := fun k B d =>
    d = c ∧ B.a = A.a ∧ (∀ z, z ≠ i → z ≠ cv → z ≠ one → z ≠ x → z ≠ p → B.v z = A.v z) ∧
      (∀ m, B.e m = if B0 ≤ m ∧ m < B0 + k then A.a t (m - B0) else A.e m)
  have hN' : (N : ℤ) < 2 ^ (w - 1) := lt_of_le_of_lt (by push_cast; omega) hN
  have H := forLoop_runs (E := E) i n cv one hin hicv hione hncv hnone hcvone
    (.seq (.aget x t i) (.seq (.add p base i) (.eset p x))) N 32 hN' Inv ?_ ?_ A c
    ⟨rfl, rfl, fun _ _ _ _ _ _ => rfl, fun m => by simp⟩ hn
  · refine H.mono (by omega) ?_
    rintro B d ⟨hI, -⟩; exact hI
  · rintro k B d y u hy ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, fun z a b e f g => ?_, h4⟩
    simp only [St.setv_v]
    rw [if_neg (by rintro rfl; rcases hy with rfl | rfl | rfl <;> contradiction)]
    exact h3 z a b e f g
  · intro k hk B d ⟨h1, h2, h3, h4⟩ hi _ _
    have hki : B.v i = nv w k := vi_eq hi
    have hk' : (k : ℤ) < 2 ^ (w - 1) := by omega
    have hWk : Win w k := hW.mono hk.le
    have hB2p : ((B.setv x (B.a t k)).setv p ((B.setv x (B.a t k)).v base +
        (B.setv x (B.a t k)).v i)).v p = nv w (B0 + k) := by
      simp only [St.setv_v, if_true, if_neg (Ne.symm hxb), if_neg hix, hki]
      rw [h3 base (Ne.symm hib) (Ne.symm hcvb) (Ne.symm honeb) (Ne.symm hxb) (Ne.symm hpb), hb]
      simp only [nv, ← iv_add]; push_cast; rfl
    have hBk : (B0 + k : ℕ) < (2 : ℤ) ^ (w - 1) := lt_of_le_of_lt (by push_cast; omega) hN
    refine Runs.bind' (r_aget x t i B d hki hk' hWk) (Runs.bind' (r_add p base i _ d)
      (Runs.last (r_eset p x _ d hB2p hBk) ?_) le_rfl) (by omega)
    refine ⟨⟨h1, h2, fun z a b e f g => ?_, fun m => ?_⟩, ?_, ?_, ?_⟩
    · simp only [St.sete_v, St.setv_v, if_neg g, if_neg f]; exact h3 z a b e f g
    · simp only [St.sete_e, St.setv_e, St.setv_v, if_neg hxp, if_true, h4]
      by_cases hm : m = B0 + k
      · rw [if_pos hm, if_pos (by omega), h2, hm]; congr 1; omega
      · rw [if_neg hm]
        by_cases hm2 : B0 ≤ m ∧ m < B0 + k
        · rw [if_pos hm2, if_pos (by omega)]
        · rw [if_neg hm2, if_neg (by omega)]
    · simp only [St.sete_v, St.setv_v, if_neg hip, if_neg hix]
    · simp only [St.sete_v, St.setv_v, if_neg hnp, if_neg hnx]
    · simp only [St.sete_v, St.setv_v, if_neg honep, if_neg honex]

end RS3_PR1

namespace RS3_PR1
open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.PR

theorem headW_getD (pre l1 l2 : List ℤ) (j : ℕ) : (pre ++ l1 ++ l2).getD (pre.length + j) 0 =
    if j < l1.length then l1.getD j 0 else l2.getD (j - l1.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append]
  split_ifs <;> rfl

def headPre : HS :=
  .seq (.setc 16 1) (.seq (.setc 17 2) (.seq (.eset 16 17) (.seq (.eset 17 vN)
  (.seq (.setc 17 3) (.seq (.eset 17 vJ) (.seq (.setc 17 4) (.seq (.eset 17 vK)
  (.seq (.setc 17 5) (.seq (.eset 17 vL) (.seq (.setc 17 6) (.seq (.eset 17 vT)
  (.seq (.setc 17 7) (.seq (.eset 17 vS) (.setc 25 8))))))))))))))

def headHS : HS :=
  .seq headPre (.seq (outArr aBSO 20 vN 21 22 23 24 25)
  (.seq (.add 26 25 vN) (.seq (outArr aRV 20 vS 21 22 23 24 26) (.add vWP 26 vS))))

theorem headHS_free : headHS.EvalFree := by
  simp [headHS, headPre, outArr, forLoop, HS.EvalFree]

theorem headPre_runs {w : ℕ} {E : Env} (hw : 16 ≤ w) (A : St w) (c : ℕ) (hd : List ℤ)
    (hhd : hd = [2, (A.v vN).toInt, (A.v vJ).toInt, (A.v vK).toInt, (A.v vL).toInt,
      (A.v vT).toInt, (A.v vS).toInt]) :
    Runs E headPre A c 100 (fun B d => d = c ∧ B.a = A.a ∧
      (∀ z : Fin NV, z ≠ 16 → z ≠ 17 → z ≠ 25 → B.v z = A.v z) ∧ B.v 25 = nv w 8 ∧
      (∀ j, j < 7 → B.e (1 + j) = iv w (hd.getD j 0)) ∧
      (∀ m, (m = 0 ∨ 8 ≤ m) → B.e m = A.e m)) := by
  have h8 : ∀ k : ℕ, k ≤ 8 → (k : ℤ) < 2 ^ (w - 1) := fun k hk => by
    have := w_lt hw; omega
  unfold headPre
  refine Runs.bind' (r_setc _ _ _ _) (Runs.bind' (r_setc _ _ _ _)
    (Runs.bind' (r_eset 16 17 _ _ (k := 1) (by simp) (h8 1 (by omega)))
    (Runs.bind' (r_eset 17 vN _ _ (k := 2) (by simp) (h8 2 (by omega)))
    (Runs.bind' (r_setc _ _ _ _) (Runs.bind' (r_eset 17 vJ _ _ (k := 3) (by simp) (h8 3 (by omega)))
    (Runs.bind' (r_setc _ _ _ _) (Runs.bind' (r_eset 17 vK _ _ (k := 4) (by simp) (h8 4 (by omega)))
    (Runs.bind' (r_setc _ _ _ _) (Runs.bind' (r_eset 17 vL _ _ (k := 5) (by simp) (h8 5 (by omega)))
    (Runs.bind' (r_setc _ _ _ _) (Runs.bind' (r_eset 17 vT _ _ (k := 6) (by simp) (h8 6 (by omega)))
    (Runs.bind' (r_setc _ _ _ _) (Runs.bind' (r_eset 17 vS _ _ (k := 7) (by simp) (h8 7 (by omega)))
    (Runs.last (r_setc _ _ _ _) ?_)
    le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl)
    le_rfl) ?_
  · refine ⟨rfl, rfl, fun z h1 h2 h3 => by simp [h1, h2, h3], by simp, fun j hj => ?_,
      fun m hm => ?_⟩
    · subst hhd
      interval_cases j <;> simp [vN, vJ, vK, vL, vT, vS]
    · simp only [St.setv_e, St.sete_e]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · have : cC 2 ≤ 10 ∧ cC 3 ≤ 10 ∧ cC 4 ≤ 10 ∧ cC 5 ≤ 10 ∧ cC 6 ≤ 10 ∧ cC 7 ≤ 10 ∧ cC 8 ≤ 10 := by
      decide
    simp only [cC_1]; omega

theorem headHS_runs {w : ℕ} {E : Env} (hw : 16 ≤ w) (A : St w) (c n s : ℕ) (l1 l2 : List ℤ)
    (hl1 : l1.length = n) (hl2 : l2.length = s) (hsn : s ≤ n) (hW : Win w n)
    (hn : A.v vN = nv w n) (hs : A.v vS = nv w s) (h1 : ALo A aBSO 0 l1) (h2 : ALo A aRV 0 l2)
    (hd : List ℤ) (hhd : hd = [2, (A.v vN).toInt, (A.v vJ).toInt, (A.v vK).toInt, (A.v vL).toInt,
      (A.v vT).toInt, (A.v vS).toInt]) :
    Runs E headHS A c (200 * (n + 1)) (fun A' c' => c' = c ∧ A'.a = A.a ∧
      (∀ z : Fin NV, z.val < 16 → z ≠ vWP → A'.v z = A.v z) ∧ EL A' 1 (hd ++ l1 ++ l2) ∧
      A'.v vWP = nv w (8 + n + s) ∧ ∀ m, (m = 0 ∨ 8 + n + s ≤ m) → A'.e m = A.e m) := by
  have hW' : (100 + 32 * n + 32 : ℤ) ≤ 2 ^ (w - 1) := by unfold Win at hW; exact_mod_cast hW
  have hdl : hd.length = 7 := by rw [hhd]; rfl
  unfold headHS
  refine Runs.seq' (k2 := (n * 39 + 12) + (1 + ((s * 39 + 12) + 1))) (headPre_runs hw A c hd hhd)
    ?_ (by omega)
  rintro A1 d1 ⟨hd1, ha1, hv1, h25, he1, he1'⟩
  have hA1n : A1.v vN = nv w n := by rw [hv1 vN (by decide) (by decide) (by decide), hn]
  have hA1s : A1.v vS = nv w s := by rw [hv1 vS (by decide) (by decide) (by decide), hs]
  have L1 := outArr_runs (E := E) aBSO 20 vN 21 22 23 24 25 (by decide) n 8 (by push_cast; omega) hW
    A1 d1 (by rw [hA1n]; exact nv_toInt (by omega)) h25
  refine Runs.seq' (k2 := 1 + ((s * 39 + 12) + 1)) L1 ?_ le_rfl
  rintro A2 d2 ⟨hd2, ha2, hv2, he2⟩
  have hA2n : A2.v vN = nv w n := by
    rw [hv2 vN (by decide) (by decide) (by decide) (by decide) (by decide), hA1n]
  have hA2s : A2.v vS = nv w s := by
    rw [hv2 vS (by decide) (by decide) (by decide) (by decide) (by decide), hA1s]
  have hA2_25 : A2.v 25 = nv w 8 := by
    rw [hv2 25 (by decide) (by decide) (by decide) (by decide) (by decide), h25]
  set A3 := A2.setv 26 (A2.v 25 + A2.v vN) with hA3
  have hA3s : (A3.v vS).toInt = s := by
    simp only [hA3, St.setv_v, vS, Fin.isValue, Fin.reduceEq, if_false]
    rw [show (5 : Fin NV) = vS from rfl, hA2s]; exact nv_toInt (by omega)
  have hA3_26 : A3.v 26 = nv w (8 + n) := by
    simp only [hA3, St.setv_v, if_true, hA2n, hA2_25, nv, ← iv_add]; push_cast; rfl
  have L2 := outArr_runs (E := E) aRV 20 vS 21 22 23 24 26 (by decide) s (8 + n)
    (by push_cast; omega) (hW.mono hsn) A3 d2 hA3s hA3_26
  refine Runs.bind' (r_add 26 25 vN A2 d2) (Runs.seq' (k2 := 1) L2 ?_ le_rfl) le_rfl
  rintro A4 d4 ⟨hd4, ha4, hv4, he4⟩
  refine Runs.last (r_add vWP 26 vS A4 d4) ?_
  have hA4s : A4.v vS = nv w s := by
    rw [hv4 vS (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp only [hA3, St.setv_v, vS, Fin.isValue, Fin.reduceEq, if_false]
    exact hA2s
  have hA4_26 : A4.v 26 = nv w (8 + n) := by
    rw [hv4 26 (by decide) (by decide) (by decide) (by decide) (by decide), hA3_26]
  have ha3 : A3.a = A.a := by rw [hA3, St.setv_a, ha2, ha1]
  have he4' : ∀ m, (A4.setv vWP (A4.v 26 + A4.v vS)).e m =
      if 8 + n ≤ m ∧ m < 8 + n + s then A.a aRV (m - (8 + n)) else
      if 8 ≤ m ∧ m < 8 + n then A.a aBSO (m - 8) else A1.e m := by
    intro m
    rw [St.setv_e, he4, ha3, hA3, St.setv_e, he2, ha1]
  refine ⟨by omega, by rw [St.setv_a, ha4, ha3], fun z hz hz' => ?_, fun j hj => ?_, ?_,
    fun m hm => ?_⟩
  · have hz16 : z ≠ 16 := by rintro rfl; exact absurd hz (by decide)
    have hz17 : z ≠ 17 := by rintro rfl; exact absurd hz (by decide)
    have hz20 : z ≠ 20 := by rintro rfl; exact absurd hz (by decide)
    have hz21 : z ≠ 21 := by rintro rfl; exact absurd hz (by decide)
    have hz22 : z ≠ 22 := by rintro rfl; exact absurd hz (by decide)
    have hz23 : z ≠ 23 := by rintro rfl; exact absurd hz (by decide)
    have hz24 : z ≠ 24 := by rintro rfl; exact absurd hz (by decide)
    have hz25 : z ≠ 25 := by rintro rfl; exact absurd hz (by decide)
    have hz26 : z ≠ 26 := by rintro rfl; exact absurd hz (by decide)
    simp only [St.setv_v, if_neg hz']
    rw [hv4 z hz20 hz21 hz22 hz23 hz24, hA3, St.setv_v, if_neg hz26,
      hv2 z hz20 hz21 hz22 hz23 hz24, hv1 z hz16 hz17 hz25]
  · rw [he4']
    have hlen : (hd ++ l1 ++ l2).length = 7 + n + s := by simp [hdl, hl1, hl2]; omega
    rw [hlen] at hj
    by_cases hj7 : j < 7
    · rw [if_neg (by omega), if_neg (by omega), he1 j hj7, List.append_assoc,
        List.getD_append _ _ _ _ (by omega)]
    · obtain ⟨i, rfl⟩ : ∃ i, j = 7 + i := ⟨j - 7, by omega⟩
      rw [← hdl, headW_getD, hdl, hl1]
      by_cases hin : i < n
      · rw [if_neg (by omega), if_pos (by omega), if_pos hin, ← h1 i (by omega)]
        simp only [zero_add, BitVec.ofInt_toInt]; congr 1; omega
      · rw [if_pos (by omega), if_neg hin, ← h2 (i - n) (by omega)]
        simp only [zero_add, BitVec.ofInt_toInt]; congr 1; omega
  · simp only [St.setv_v, if_true, hA4_26, hA4s, nv, ← iv_add]; push_cast; rfl
  · rw [he4', if_neg (by omega), if_neg (by omega), he1' m (by omega)]

end RS3_PR1

namespace RS3_PR1
open RecoveryStorage3SUM.PR

theorem le_bigI (cfg : VCfg) (n : ℕ) : n + 2 ≤ bigI cfg n := by
  unfold bigI
  have h1 : 1 ≤ (cfg.cJ + cfg.cK + cfg.cA + 12) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have h2 : n + 2 ≤ (n + 2) ^ 10 := Nat.le_self_pow (by norm_num) _
  nlinarith

end RS3_PR1

namespace RS3_PR1
open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.PR
open RecoveryStorage3SUM.Sampler
open RecoveryStorage3SUM.Variant (fySteps sampleR swapL)

theorem run_map' {α β : Type} (f : α → β) (s : Sampler α) (ω : MatroidSensOracle.Coins) (c : ℕ) :
    ((s.map f).run ω c).1 = f (s.run ω c).1 := by
  induction s generalizing c with
  | ret a => rfl
  | draw m k ih => exact ih _ _

theorem fySteps_len (k : ℕ) : ∀ (l : List ℤ) (t : ℕ) (ω : MatroidSensOracle.Coins) (c : ℕ),
    ((fySteps k l t).run ω c).1.length = l.length := by
  induction k with
  | zero => intro l t ω c; rfl
  | succ k ih =>
    intro l t ω c
    show ((fySteps k _ (t + 1)).run ω (c + 1)).1.length = _
    rw [ih]; simp [swapL]

theorem Rl_length (X : PCtx) : X.Rl.length = X.cfg.s X.n := by
  unfold PCtx.Rl sampleR
  rw [run_map', List.length_take, fySteps_len]
  have : X.n = X.as.length := rfl
  unfold RecoveryStorage3SUM.Variant.Cfg.s
  omega

theorem S_att_congr (X : PCtx) {A A' : St X.w} (ha : A'.a = A.a)
    (hv : ∀ z : Fin NV, z.val < 16 → z ≠ vWP → A'.v z = A.v z) (h : X.S_att A) : X.S_att A' := by
  have e : ∀ z : Fin NV, z.val < 16 → z ≠ vWP → ∀ q, VI A' z q = VI A z q := fun z hz hz' q => by
    unfold VI; rw [hv z hz hz']
  unfold PCtx.S_att PCtx.S_pr PCtx.S_mk PCtx.S_R PCtx.S_par PCtx.S_in PCtx.MKok PCtx.RunsStored
    ALo at h ⊢
  rw [ha, e vN (by decide) (by decide), e vWH (by decide) (by decide), e vBR (by decide) (by decide),
    e vLG (by decide) (by decide), e vTAU (by decide) (by decide), e vL (by decide) (by decide),
    e vS (by decide) (by decide), e vRP (by decide) (by decide), e vK (by decide) (by decide),
    e vJ (by decide) (by decide), e vNA (by decide) (by decide), e vT (by decide) (by decide),
    e vTH (by decide) (by decide), e vNP (by decide) (by decide), e vFAIL (by decide) (by decide)]
  exact h

end RS3_PR1

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RS3_RR RecoveryStorage3SUM.PR

theorem solution (S : PSt) : ∃ ph : HS, ph.EvalFree ∧ ∃ κ : ℕ, ∀ X : PCtx, X.S = S → X.Good →
    X.cfg.n0 < X.n → ∀ (A : St X.w) c, X.S_att A → X.ExtInit A →
    Runs X.E ph A c (κ * X.sh0) (fun A' c' => X.S_att A' ∧ EL A' 1 X.headW ∧
      VI A' vWP (1 + X.headW.length : ℕ) ∧ EZ A' (2 ^ (X.w - 2)) ∧ c' = c) := by
  refine ⟨RS3_PR1.headHS, RS3_PR1.headHS_free, 200, fun X _ hG _ A c hS hE => ?_⟩
  have hSatt := hS
  obtain ⟨⟨⟨⟨⟨⟨hN, -, -, -, -⟩, -, -, hL, hs, -, hK, hJ, -, hT, -⟩, hRV⟩, hBSO, -⟩, -⟩, -⟩ := hS
  have hw : 16 ≤ X.w := hG.2.1.1
  have hnn : X.n = X.as.length := rfl
  have hbl : X.bs.length = X.as.length := hG.1.bs_length
  have hbig := RS3_PR1.le_bigI X.cfg X.n
  have hW : Win X.w X.n := hG.2.1.2.2.1.mono (by omega)
  have hW' : (100 + 32 * (X.n + 2) + 32 : ℤ) ≤ 2 ^ (X.w - 1) := by
    have := hG.2.1.2.2.1; unfold Win at this
    have h2 : 100 + 32 * (X.n + 2) + 32 ≤ 2 ^ (X.w - 1) := by nlinarith
    exact_mod_cast h2
  have hRl := RS3_PR1.Rl_length X
  have hsn : X.Rl.length ≤ X.n := by
    rw [hRl]; unfold RecoveryStorage3SUM.Variant.Cfg.s; omega
  have hbso : X.bso.length = X.n := by
    rw [Finset.length_sort, List.toFinset_card_of_nodup hG.1.bs_nodup, hG.1.bs_length]
  have hs' : VI A vS (X.Rl.length : ℕ) := by rw [hRl]; exact hs
  have H := RS3_PR1.headHS_runs (E := X.E) hw A c X.n X.Rl.length X.bso X.Rl hbso rfl hsn hW
    (RS3_PR1.vi_eq hN) (RS3_PR1.vi_eq hs') hBSO hRV _ rfl
  refine Runs.mono H (by unfold PCtx.sh0; omega) ?_
  rintro A' c' ⟨hc, ha, hv, hEL, hWP, he⟩
  have hhW : X.headW.length = 7 + X.n + X.Rl.length := by
    simp [PCtx.headW, hbso]; omega
  refine ⟨RS3_PR1.S_att_congr X ha hv hSatt, ?_, ?_, fun m hm => ?_, hc⟩
  · unfold PCtx.headW
    unfold VI at hN hs' hJ hK hL hT
    rw [hN, hs', hJ, hK, hL, hT] at hEL
    exact hEL
  · unfold VI; rw [hWP, hhW, RS3_PR1.nv_toInt (w := X.w) (by push_cast; omega)]
    push_cast; ring
  · have h2 : (2 : ℤ) ^ (X.w - 1) = 2 * 2 ^ (X.w - 2) := by
      rw [← pow_succ']; congr 1; omega
    have hm2 : 8 + X.n + X.n ≤ m := by
      have : ((8 + X.n + X.n : ℕ) : ℤ) ≤ (m : ℤ) := by
        have : ((2 ^ (X.w - 2) : ℕ) : ℤ) ≤ m := by exact_mod_cast hm
        push_cast at this ⊢; omega
      exact_mod_cast this
    have hm' : 8 + X.n + X.Rl.length ≤ m := by omega
    rw [he m (Or.inr hm'), hE m, loadWords_nat]
    rw [List.getD_eq_default _ _ (by simp [prepInput]; rw [hbl, ← hnn]; omega)]
    simp
