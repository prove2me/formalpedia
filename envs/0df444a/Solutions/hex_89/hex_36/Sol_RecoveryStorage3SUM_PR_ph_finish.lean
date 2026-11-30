-- Prove2me | solution 1 for RecoveryStorage3SUM.PR.ph_finish
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:48:14.515271+00:00
-- url     : https://prove2.me/submissions/ea3c2a96-617a-4f84-86ec-0eb06d854902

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

def finHS : HS :=
  .seq (.setc 16 1) (.seq (.sub 17 vWP 16) (.seq (.mul 17 17 vWH) (.seq (.setc 18 0) (.eset 18 17))))

theorem finHS_free : finHS.EvalFree := by simp [finHS, HS.EvalFree]

theorem finHS_runs {w : ℕ} {E : Env} (hw : 16 ≤ w) (ws : List ℤ) (A : St w) (c : ℕ)
    (hWH : (A.v vWH).toInt = w) (hWP : (A.v vWP).toInt = ((1 + ws.length : ℕ) : ℤ))
    (hEL : EL A 1 ws) (hfit : (ws.length + 2) * w < 2 ^ (w - 2)) :
    Runs E finHS A c 9 (fun A' c' => OutOK A' ws ∧ c' = c) := by
  have h0 : (0 : ℤ) < 2 ^ (w - 1) := by positivity
  have hv1 : A.v 1 = nv w w := vi_eq hWH
  have hv14 : A.v 14 = nv w (1 + ws.length) := vi_eq hWP
  have hlt : ws.length * w < 2 ^ (w - 1) := by
    have : 2 ^ (w - 2) ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  unfold finHS
  refine Runs.bind' (r_setc _ _ _ _) (Runs.bind' (r_sub _ _ _ _ _) (Runs.bind' (r_mul _ _ _ _ _)
    (Runs.bind' (r_setc _ _ _ _) (Runs.last (r_eset 18 17 _ _ (k := 0) (by simp) h0) ?_) le_rfl)
    le_rfl) le_rfl) (by simp [cC_0, cC_1])
  have hval : (A.v 14 - BitVec.ofInt w 1) * A.v 1 = nv w (ws.length * w) := by
    rw [hv14, hv1, ← iv_sub, ← iv_mul]; congr 1; push_cast; ring
  refine ⟨⟨?_, ?_⟩, rfl⟩
  · simp only [St.sete_e, if_true, St.sete_v, St.setv_v, vWH, vWP, Fin.isValue, Fin.reduceEq,
      if_false]
    rw [hval]; exact nv_toNat (by exact_mod_cast hlt)
  · intro i hi
    simp only [St.sete_e, St.setv_e, if_neg (show 1 + i ≠ 0 by omega)]
    exact hEL i hi

end RS3_PR1

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RS3_RR RecoveryStorage3SUM.PR

theorem solution (S : PSt) : ∃ ph : HS, ph.EvalFree ∧ ∃ κ : ℕ, ∀ X : PCtx, X.S = S → X.Good →
    ∀ (ws : List ℤ) (A : St X.w) c, VI A vWH X.w → VI A vWP (1 + ws.length : ℕ) → EL A 1 ws →
    (ws.length + 2) * X.w < 2 ^ (X.w - 2) →
    Runs X.E ph A c κ (fun A' c' => OutOK A' ws ∧ c' = c) := by
  refine ⟨RS3_PR1.finHS, RS3_PR1.finHS_free, 9, fun X _ hG ws A c hWH hWP hEL hfit => ?_⟩
  exact RS3_PR1.finHS_runs hG.2.1.1 ws A c hWH hWP hEL hfit
