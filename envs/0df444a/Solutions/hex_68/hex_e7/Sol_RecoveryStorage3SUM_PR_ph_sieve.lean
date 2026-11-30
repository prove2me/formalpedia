-- Prove2me | solution 1 for RecoveryStorage3SUM.PR.ph_sieve
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:46:14.458283+00:00
-- url     : https://prove2.me/submissions/665ae8e6-41fd-4575-87f2-26ee3fe3e0a0

import Mathlib
import Definitions.hex_06.hex_02.Def_RecoveryStorage3SUM_PR

set_option autoImplicit false

namespace RS3_PR4

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RS3_RR RecoveryStorage3SUM.PR
open RecoveryStorage3SUM.Variant (lg theta fySteps sampleR labelOf vecS primesIn primeS
  attemptS retry seqOpt blocksS fnOrder gMap fnPr prepSampler Stored WFStored)

variable {w : ℕ} {E : Env}

/-! ## Natural-number words -/

abbrev nv (w : ℕ) (a : ℕ) : BitVec w := iv w (a : ℤ)

theorem nv_add (a b : ℕ) : nv w a + nv w b = nv w (a + b) := by
  rw [← iv_add]; rfl

theorem nv_mul (a b : ℕ) : nv w a * nv w b = nv w (a * b) := by
  rw [← iv_mul]; rfl

theorem nv_sub (a b : ℕ) (h : b ≤ a) : nv w a - nv w b = nv w (a - b) := by
  rw [← iv_sub]; congr 1; push_cast [Nat.cast_sub h]; ring

theorem nv_toInt {a : ℕ} (h : (a : ℤ) < 2 ^ (w - 1)) : (nv w a).toInt = a :=
  toInt_iv_nat (by positivity) h

theorem nv_toNat {a : ℕ} (h : (a : ℤ) < 2 ^ (w - 1)) : (nv w a).toNat = a := by
  have hw : (2 : ℤ) ^ (w - 1) ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) (Nat.sub_le w 1)
  rw [toNat_iv (by positivity) (by linarith)]; simp

theorem nv_udiv {a b : ℕ} (ha : (a : ℤ) < 2 ^ (w - 1)) (hb : (b : ℤ) < 2 ^ (w - 1)) :
    nv w a / nv w b = nv w (a / b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, nv_toNat ha, nv_toNat hb, nv_toNat]
  have : ((a / b : ℕ) : ℤ) ≤ a := by exact_mod_cast Nat.div_le_self a b
  linarith

theorem nv_umod {a b : ℕ} (ha : (a : ℤ) < 2 ^ (w - 1)) (hb : (b : ℤ) < 2 ^ (w - 1)) :
    nv w a % nv w b = nv w (a % b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, nv_toNat ha, nv_toNat hb, nv_toNat]
  have : ((a % b : ℕ) : ℤ) ≤ a := by exact_mod_cast Nat.mod_le a b
  linarith

theorem nv_lt_iff {a b : ℕ} (ha : (a : ℤ) < 2 ^ (w - 1)) (hb : (b : ℤ) < 2 ^ (w - 1)) :
    (nv w a - nv w b).toInt < 0 ↔ a < b := by
  rw [sub_toInt_lt (by rw [nv_toInt ha]; positivity) (by rw [nv_toInt hb]; positivity),
    nv_toInt ha, nv_toInt hb]
  exact_mod_cast Iff.rfl

theorem nv_nonneg {a : ℕ} (ha : (a : ℤ) < 2 ^ (w - 1)) : 0 ≤ (nv w a).toInt := by
  rw [nv_toInt ha]; positivity

theorem nv_not_neg {a : ℕ} (ha : (a : ℤ) < 2 ^ (w - 1)) : ¬ (nv w a).toInt < 0 := by
  rw [nv_toInt ha]; omega

theorem nv_ofNat (a : ℕ) : BitVec.ofNat w a = nv w a := by
  simp [nv, iv, BitVec.ofInt_natCast]

theorem natv {A : St w} {x : Fin NV} {a : ℕ} (h : A.v x = nv w a) (ha : (a : ℤ) < 2 ^ (w - 1)) :
    A.nat x = a := by
  unfold St.nat; rw [h, nv_toInt ha]; simp

/-! ## Bind for exact-post runs -/

theorem Runs.bind {s1 s2 : HS} {A A1 : St w} {c c1 k1 k2 : ℕ} {P : St w → ℕ → Prop}
    (h1 : Runs E s1 A c k1 (fun B d => B = A1 ∧ d = c1)) (h2 : Runs E s2 A1 c1 k2 P) :
    Runs E (.seq s1 s2) A c (k1 + k2) P :=
  Runs.seq h1 (fun _ _ h => h.1 ▸ h.2 ▸ h2)

theorem Runs.bind' {s1 s2 : HS} {A A1 : St w} {c c1 k1 k2 k : ℕ} {P : St w → ℕ → Prop}
    (h1 : Runs E s1 A c k1 (fun B d => B = A1 ∧ d = c1)) (h2 : Runs E s2 A1 c1 k2 P)
    (hk : k1 + k2 ≤ k) : Runs E (.seq s1 s2) A c k P :=
  (Runs.bind h1 h2).mono hk (fun _ _ h => h)

theorem Runs.last {s : HS} {A A1 : St w} {c c1 k : ℕ} {P : St w → ℕ → Prop}
    (h1 : Runs E s A c k (fun B d => B = A1 ∧ d = c1)) (hP : P A1 c1) : Runs E s A c k P :=
  h1.mono le_rfl (fun _ _ h => h.1 ▸ h.2 ▸ hP)

/-! ## Primitive runs with exact posts -/

theorem r_setc (x : Fin NV) (k : ℤ) (A : St w) (c : ℕ) :
    Runs E (.setc x k) A c (cC k) (fun B d => B = A.setv x (BitVec.ofInt w k) ∧ d = c) :=
  Runs.prim (HExec.setc x k A c)

theorem r_setn (x : Fin NV) (k : ℕ) (A : St w) (c : ℕ) :
    Runs E (.setc x k) A c (2 * Nat.log 2 k + 7) (fun B d => B = A.setv x (nv w k) ∧ d = c) :=
  (Runs.prim (HExec.setc x k A c)).mono (by have := cC_le (k : ℤ); simpa using this)
    (fun _ _ h => h)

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

theorem r_udiv (x y z : Fin NV) (A : St w) (c : ℕ) :
    Runs E (.udiv x y z) A c 1 (fun B d => B = A.setv x (A.v y / A.v z) ∧ d = c) :=
  Runs.prim (HExec.udiv x y z A c)

theorem r_umod (x y z : Fin NV) (A : St w) (c : ℕ) :
    Runs E (.umod x y z) A c 1 (fun B d => B = A.setv x (A.v y % A.v z) ∧ d = c) :=
  Runs.prim (HExec.umod x y z A c)

theorem r_orc (x y : Fin NV) (A : St w) (c : ℕ) :
    Runs E (.orc x y) A c 1 (fun B d => B = A.setv x (oval E (A.v y)) ∧ d = c) :=
  Runs.prim (HExec.orc x y A c)

theorem r_coin (x y : Fin NV) (A : St w) (c : ℕ) :
    Runs E (.coin x y) A c 1 (fun B d => B = A.setv x (cval E c (A.v y)) ∧ d = c + 1) :=
  Runs.prim (HExec.coin x y A c)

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

/-! ## Frames -/

/-- Variables outside `S` agree. -/
def VFr (A B : St w) (S : List (Fin NV)) : Prop := ∀ x, x ∉ S → B.v x = A.v x

/-- Arrays outside `S` agree. -/
def AFr (A B : St w) (S : List (Fin NA)) : Prop := ∀ t, t ∉ S → B.a t = A.a t

theorem VFr.refl (A : St w) (S : List (Fin NV)) : VFr A A S := fun _ _ => rfl
theorem AFr.refl (A : St w) (S : List (Fin NA)) : AFr A A S := fun _ _ => rfl

theorem VFr.setv {A B : St w} {S : List (Fin NV)} (h : VFr A B S) (x : Fin NV) (hx : x ∈ S)
    (u : BitVec w) : VFr A (B.setv x u) S := by
  intro y hy
  simp only [St.setv_v]
  rw [if_neg (by rintro rfl; exact hy hx)]
  exact h y hy

theorem VFr.seta {A B : St w} {S : List (Fin NV)} (h : VFr A B S) (t : Fin NA) (k : ℕ)
    (u : BitVec w) : VFr A (B.seta t k u) S := h

theorem VFr.sete {A B : St w} {S : List (Fin NV)} (h : VFr A B S) (k : ℕ)
    (u : BitVec w) : VFr A (B.sete k u) S := h

theorem AFr.setv {A B : St w} {S : List (Fin NA)} (h : AFr A B S) (x : Fin NV)
    (u : BitVec w) : AFr A (B.setv x u) S := h

theorem AFr.sete {A B : St w} {S : List (Fin NA)} (h : AFr A B S) (k : ℕ)
    (u : BitVec w) : AFr A (B.sete k u) S := h

theorem AFr.seta {A B : St w} {S : List (Fin NA)} (h : AFr A B S) (t : Fin NA) (ht : t ∈ S)
    (k : ℕ) (u : BitVec w) : AFr A (B.seta t k u) S := by
  intro s hs
  funext l
  simp only [St.seta_a]
  rw [if_neg (by rintro ⟨rfl, -⟩; exact hs ht)]
  exact congrFun (h s hs) l

theorem VFr.trans {A B C : St w} {S : List (Fin NV)} (h1 : VFr A B S) (h2 : VFr B C S) :
    VFr A C S := fun x hx => (h2 x hx).trans (h1 x hx)

theorem AFr.trans {A B C : St w} {S : List (Fin NA)} (h1 : AFr A B S) (h2 : AFr B C S) :
    AFr A C S := fun x hx => (h2 x hx).trans (h1 x hx)

theorem VFr.mono {A B : St w} {S S' : List (Fin NV)} (h : VFr A B S) (hS : S ⊆ S') :
    VFr A B S' := fun x hx => h x (fun h' => hx (hS h'))

theorem AFr.mono {A B : St w} {S S' : List (Fin NA)} (h : AFr A B S) (hS : S ⊆ S') :
    AFr A B S' := fun x hx => h x (fun h' => hx (hS h'))

theorem v_of_toInt {B : St w} {x : Fin NV} {k : ℕ} (h : (B.v x).toInt = k) : B.v x = nv w k := by
  rw [← iv_toInt (B.v x), h]

theorem win_lt {k : ℕ} (h : Win w k) : (k : ℤ) < 2 ^ (w - 1) := by
  unfold Win at h
  have : ((100 + 32 * k + 32 : ℕ) : ℤ) ≤ ((2 ^ (w - 1) : ℕ) : ℤ) := by exact_mod_cast h
  push_cast at this; omega

theorem win_lt' {k : ℕ} (h : Win w k) : (k : ℤ) + 1 < 2 ^ (w - 1) := by
  unfold Win at h
  have : ((100 + 32 * k + 32 : ℕ) : ℤ) ≤ ((2 ^ (w - 1) : ℕ) : ℤ) := by exact_mod_cast h
  push_cast at this; omega

theorem nv_zero_eq : BitVec.ofInt w 0 = nv w 0 := by simp [nv, iv]

theorem nv_one_eq : (1 : BitVec w) = nv w 1 := by rw [nv, Nat.cast_one, iv_one]

/-! ## For-loop with a variable per-iteration cost -/

theorem forLoopV_runs (i n cv one : Fin NV) (hin : i ≠ n) (hicv : i ≠ cv) (hione : i ≠ one)
    (hncv : n ≠ cv) (hnone : n ≠ one) (hcvone : cv ≠ one)
    (body : HS) (N : ℕ) (cost : ℕ → ℕ) (hN : (N : ℤ) < 2 ^ (w - 1))
    (Inv : ℕ → St w → ℕ → Prop)
    (hframe : ∀ k A c (x : Fin NV) (u : BitVec w), (x = i ∨ x = cv ∨ x = one) → Inv k A c →
      Inv k (A.setv x u) c)
    (hstep : ∀ k, k < N → ∀ A c, Inv k A c → (A.v i).toInt = k → A.v one = 1 →
      (A.v n).toInt = N →
      Runs E body A c (cost k) (fun A' c' => Inv (k + 1) A' c' ∧ A'.v i = A.v i ∧ A'.v n = A.v n ∧
        A'.v one = A.v one)) :
    ∀ A c, Inv 0 A c → (A.v n).toInt = N →
      Runs E (forLoop i n cv one body) A c ((∑ k ∈ Finset.range N, (cost k + 7)) + 12)
        (fun A' c' => Inv N A' c' ∧ (A'.v n).toInt = N) := by
  intro A c h0 hn0
  have hN0 : (0 : ℤ) ≤ N := by positivity
  let Inv' : ℕ → St w → ℕ → Prop := fun k B d =>
    Inv k B d ∧ (B.v i).toInt = k ∧ B.v one = 1 ∧ (B.v n).toInt = N ∧ (B.v cv).toInt = k - N
  have hloop := hloop_count (E := E) cv (.seq body (.seq (.add i i one) (.sub cv i n))) N
    (fun k => cost k + 2) Inv' (fun k B d _ h => h.2.2.2.2) (by
      intro k hk B d ⟨hI, hi, hone, hn, _⟩
      refine Runs.seq (hstep k hk B d hI hi hone hn) ?_
      rintro B1 d1 ⟨hI1, hi1, hn1, hone1⟩
      refine Runs.step' (HExec.add i i one B1 d1) ((Runs.prim (HExec.sub cv i n _ d1)).mono le_rfl ?_)
        le_rfl
      rintro B2 d2 ⟨rfl, rfl⟩
      have hvi : ((B1.v i) + B1.v one).toInt = (k : ℤ) + 1 := by
        rw [hone1, hone, hi1]
        exact toInt_add_one hi (by omega)
      refine ⟨hframe _ _ _ _ _ (Or.inr (Or.inl rfl)) (hframe _ _ _ _ _ (Or.inl rfl) hI1), ?_, ?_,
        ?_, ?_⟩
      · simp only [St.setv_v, if_neg hicv, if_true]; push_cast; exact hvi
      · simp only [St.setv_v, if_neg hcvone.symm, if_neg hione.symm]; rw [hone1, hone]
      · simp only [St.setv_v, if_neg hncv, if_neg hin.symm]; rw [hn1, hn]
      · simp only [St.setv_v, if_true, if_neg hin.symm]
        rw [toInt_sub_same_sign (by rw [hn1, hn, hvi]; constructor <;> intro h <;> omega), hn1, hn,
          hvi]
        push_cast; ring)
  refine Runs.step (HExec.setc one 1 A c) (Runs.step (HExec.setc i 0 _ c)
    (Runs.step (HExec.sub cv i n _ c) ((hloop _ c ?_).mono le_rfl ?_))) |>.mono ?_ (fun _ _ h => h)
  · refine ⟨hframe _ _ _ _ _ (Or.inr (Or.inl rfl)) (hframe _ _ _ _ _ (Or.inl rfl)
      (hframe _ _ _ _ _ (Or.inr (Or.inr rfl)) h0)), ?_, ?_, ?_, ?_⟩
    · simp only [St.setv_v, if_neg hicv, if_true]; simp
    · simp only [St.setv_v, if_neg hcvone.symm, if_neg hione.symm, if_true]; exact iv_one w
    · simp only [St.setv_v, if_neg hncv, if_neg hin.symm, if_neg hnone]; exact hn0
    · simp only [St.setv_v, if_true, if_neg hin.symm, if_neg hnone, if_neg hione]
      rw [toInt_sub_same_sign (by simp; omega)]; simp [hn0]
  · rintro B d ⟨hI, -, -, hn, -⟩; exact ⟨hI, hn⟩
  · rw [cC_1, cC_0]
    have : ∑ k ∈ Finset.range N, (cost k + 2 + 5) = ∑ k ∈ Finset.range N, (cost k + 7) := by
      apply Finset.sum_congr rfl; intro k _; omega
    omega

/-! ## Harmonic sums -/

theorem harm_pow (M : ℕ) : ∀ K : ℕ, ∑ i ∈ Finset.range (2 ^ K), M / (i + 1) ≤ M * (K + 1) := by
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
    rw [pow_succ, mul_two, Finset.sum_range_add]
    have h2 : ∑ j ∈ Finset.range (2 ^ K), M / (2 ^ K + j + 1) ≤ M := by
      calc ∑ j ∈ Finset.range (2 ^ K), M / (2 ^ K + j + 1)
          ≤ ∑ j ∈ Finset.range (2 ^ K), M / 2 ^ K := by
            apply Finset.sum_le_sum; intro j _
            exact Nat.div_le_div_left (by omega) (by positivity)
        _ = 2 ^ K * (M / 2 ^ K) := by simp
        _ ≤ M := Nat.mul_div_le M (2 ^ K)
    have : M * (K + 1 + 1) = M * (K + 1) + M := by ring
    omega

theorem harm_le (M : ℕ) :
    ∑ k ∈ Finset.range M, M / (k + 2) ≤ M * (Nat.log 2 M + 2) := by
  have h1 : ∑ k ∈ Finset.range M, M / (k + 2) ≤ ∑ i ∈ Finset.range (M + 1), M / (i + 1) := by
    rw [Finset.sum_range_succ']
    simp
  have hK : M + 1 ≤ 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by norm_num) M
  have h2 : ∑ i ∈ Finset.range (M + 1), M / (i + 1) ≤
      ∑ i ∈ Finset.range (2 ^ (Nat.log 2 M + 1)), M / (i + 1) :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hK)
  have h3 := harm_pow M (Nat.log 2 M + 1)
  simp only [show Nat.log 2 M + 1 + 1 = Nat.log 2 M + 2 by ring] at h3
  omega

/-! ## Bits -/

def bit (p : Prop) [Decidable p] : ℕ := if p then 1 else 0

theorem bit_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : bit p = bit q := by
  unfold bit; by_cases hp : p
  · rw [if_pos hp, if_pos (h.mp hp)]
  · rw [if_neg hp, if_neg (fun hq => hp (h.mpr hq))]

theorem bit_le (p : Prop) [Decidable p] : bit p ≤ 1 := by unfold bit; split_ifs <;> omega

/-! ## Sieve -/

def sieveInner : HS := .loop 45 (.seq (.aset 12 43 27) (.seq (.add 43 43 42) (.sub 45 43 44)))

def sieveBody : HS := .seq (.setc 41 2) (.seq (.add 42 24 41) (.seq (.add 43 42 42)
  (.seq (.add 44 30 27) (.seq (.sub 45 43 44) sieveInner))))

/-- Mark (with `1` in array `0`) every proper multiple `q · d` (`q, d ≥ 2`) up to `M = 2N`. -/
def sieve : HS := .seq (.add 30 6 6) (forLoop 24 30 26 27 sieveBody)

def sieveS : List (Fin NV) := [30, 24, 26, 27, 41, 42, 43, 44, 45]

theorem dvd_window {ii r y : ℕ} (hii : 0 < ii) (hd : ii ∣ y) (hne : y ≠ r * ii) :
    y < (r + 1) * ii ↔ y < r * ii := by
  obtain ⟨a, rfl⟩ := hd
  constructor
  · intro h
    have h1 : a < r + 1 := by
      by_contra hc
      have : ii * (r + 1) ≤ ii * a := Nat.mul_le_mul_left ii (by omega)
      rw [mul_comm (r + 1)] at h; omega
    have h2 : a ≠ r := by rintro rfl; exact hne (mul_comm _ _)
    have : ii * a < ii * r := (Nat.mul_lt_mul_left hii).2 (by omega)
    rw [mul_comm r]; exact this
  · intro h; have : r * ii ≤ (r + 1) * ii := Nat.mul_le_mul_right _ (by omega); omega

theorem sieveInner_runs (B : St w) (c M ii Bd : ℕ) (hii : 2 ≤ ii) (hiiM : ii ≤ M + 1)
    (hMB : 2 * M + 2 ≤ Bd) (hW : Win w Bd) (old : ℕ → Prop) [DecidablePred old]
    (h42 : B.v 42 = nv w ii) (h44 : B.v 44 = nv w (M + 1)) (h43 : B.v 43 = nv w (2 * ii))
    (h45 : B.v 45 = B.v 43 - B.v 44) (h27 : B.v 27 = nv w 1)
    (hcell : ∀ y ≤ M, B.a 12 y = nv w (bit (old y))) :
    Runs E sieveInner B c ((M / ii) * 37 + 5) (fun B' d => d = c ∧ B'.e = B.e ∧
      VFr B B' [43, 45] ∧ AFr B B' [12] ∧
      ∀ y ≤ M, B'.a 12 y = nv w (bit (old y ∨ (ii ∣ y ∧ ii < y)))) := by
  have hlt : ∀ k ≤ Bd, (k : ℤ) < 2 ^ (w - 1) := fun k hk => win_lt (hW.mono hk)
  let Inv : St w → ℕ → Prop := fun B' d => d = c ∧ B'.e = B.e ∧ VFr B B' [43, 45] ∧
    AFr B B' [12] ∧ ∃ r, 2 ≤ r ∧ r * ii ≤ 2 * M + 2 ∧ B'.v 43 = nv w (r * ii) ∧
      B'.v 45 = B'.v 43 - B'.v 44 ∧
      ∀ y ≤ M, B'.a 12 y = nv w (bit (old y ∨ (ii ∣ y ∧ ii < y ∧ y < r * ii)))
  let μ : St w → ℕ := fun B' => (M + ii - (B'.v 43).toNat) / ii
  have H := hloop_while (E := E) 45 (.seq (.aset 12 43 27) (.seq (.add 43 43 42) (.sub 45 43 44)))
    Inv μ 32 ?_ B c ⟨rfl, rfl, VFr.refl _ _, AFr.refl _ _, 2, le_rfl, by omega, by rw [h43],
      h45, fun y hy => by
        rw [hcell y hy]; congr 1; apply bit_congr; constructor
        · intro h; exact Or.inl h
        · rintro (h | ⟨⟨a, rfl⟩, h1, h2⟩)
          · exact h
          · exfalso
            rcases a with _ | _ | a
            · simp at h1
            · simp at h1
            · nlinarith⟩
  · refine H.mono ?_ (fun B' d h => ?_)
    · have : μ B = (M + ii - 2 * ii) / ii := by
        simp only [μ, h43]; rw [nv_toNat (hlt _ (by omega))]
      have h2 : (M + ii - 2 * ii) / ii ≤ M / ii := Nat.div_le_div_right (by omega)
      rw [this]; nlinarith
    · obtain ⟨⟨h1, h2, h3, h4, r, hr, hrB, hr43, hr45, hc⟩, hex⟩ := h
      refine ⟨h1, h2, h3, h4, fun y hy => ?_⟩
      have h44' : B'.v 44 = nv w (M + 1) := by rw [h3 44 (by decide), h44]
      rw [hr45, hr43, h44', nv_lt_iff (hlt _ (by omega)) (hlt _ (by omega))] at hex
      rw [hc y hy]; congr 1; apply bit_congr; constructor
      · rintro (h | ⟨a, b, -⟩); exact Or.inl h; exact Or.inr ⟨a, b⟩
      · rintro (h | ⟨a, b⟩); exact Or.inl h; exact Or.inr ⟨a, b, by omega⟩
  · rintro B' d ⟨h1, h2, h3, h4, r, hr, hrB, hr43, hr45, hc⟩ hcond
    have h44' : B'.v 44 = nv w (M + 1) := by rw [h3 44 (by decide), h44]
    have h42' : B'.v 42 = nv w ii := by rw [h3 42 (by decide), h42]
    have h27' : B'.v 27 = nv w 1 := by rw [h3 27 (by decide), h27]
    rw [hr45, hr43, h44', nv_lt_iff (hlt _ (by omega)) (hlt _ (by omega))] at hcond
    have hrW : Win w (r * ii) := hW.mono (by omega)
    have hr1 : (r + 1) * ii = r * ii + ii := by ring
    refine Runs.bind' (r_aset 12 43 27 B' d (k := r * ii) hr43 (win_lt hrW) hrW)
      (Runs.bind' (r_add 43 43 42 _ d) (Runs.last (r_sub 45 43 44 _ d) ?_) le_rfl) le_rfl
    have hadd : nv w (r * ii) + nv w ii = nv w ((r + 1) * ii) := by rw [nv_add]; congr 1; ring
    refine ⟨⟨h1, h2, ((h3.seta _ _ _).setv 43 (by decide) _).setv 45 (by decide) _,
      ((h4.seta 12 (by decide) _ _).setv _ _).setv _ _, r + 1, by omega, ?_, ?_, ?_, ?_⟩, ?_⟩
    · have : (r + 1) * ii = r * ii + ii := by ring
      omega
    · simp only [St.setv_v, Fin.isValue, Fin.reduceEq, if_false, if_true, St.seta_v]
      rw [hr43, h42', hadd]
    · simp [St.setv_v, Fin.isValue]
    · intro y hy
      simp only [St.setv_a, St.seta_a, if_true, true_and]
      by_cases hyr : y = r * ii
      · rw [if_pos hyr, h27']; congr 1
        unfold bit; rw [if_pos]; right
        refine ⟨⟨r, by rw [hyr, mul_comm]⟩, by rw [hyr]; nlinarith, by rw [hyr]; nlinarith⟩
      · rw [if_neg hyr, hc y hy]; congr 1; apply bit_congr
        constructor
        · rintro (h | ⟨a, b, e⟩); exact Or.inl h
          exact Or.inr ⟨a, b, by nlinarith⟩
        · rintro (h | ⟨a, b, e⟩); exact Or.inl h
          exact Or.inr ⟨a, b, (dvd_window (by omega) a hyr).mp e⟩
    · have e1 : (B'.seta 12 (r * ii) (B'.v 27)).v 43 = nv w (r * ii) := hr43
      simp only [μ, St.setv_v, Fin.isValue, Fin.reduceEq, if_false, if_true, St.seta_v]
      rw [hr43, h42', hadd, nv_toNat (hlt _ (by omega)), nv_toNat (hlt _ (by omega))]
      have e2 : M + ii - (r + 1) * ii + ii = M + ii - r * ii := by
        have : (r + 1) * ii = r * ii + ii := by ring
        omega
      rw [← e2, Nat.add_div_right _ (by omega)]
      omega

def marked (k y : ℕ) : Prop := ∃ d ∈ Finset.Ico 2 (k + 2), d ∣ y ∧ d < y

instance (k y : ℕ) : Decidable (marked k y) := by unfold marked; infer_instance

theorem marked_succ (k y : ℕ) : marked (k + 1) y ↔ marked k y ∨ ((k + 2) ∣ y ∧ k + 2 < y) := by
  unfold marked
  simp only [Finset.mem_Ico]
  constructor
  · rintro ⟨d, ⟨h1, h2⟩, h3⟩
    by_cases hd : d = k + 2
    · subst hd; exact Or.inr h3
    · exact Or.inl ⟨d, ⟨h1, by omega⟩, h3⟩
  · rintro (⟨d, ⟨h1, h2⟩, h3⟩ | h)
    · exact ⟨d, ⟨h1, by omega⟩, h3⟩
    · exact ⟨k + 2, ⟨by omega, by omega⟩, h⟩

theorem marked_iff (M y : ℕ) (h2 : 2 ≤ y) (hy : y ≤ M) : marked M y ↔ ¬ y.Prime := by
  unfold marked
  simp only [Finset.mem_Ico]
  constructor
  · rintro ⟨d, ⟨h1, -⟩, hd, hdy⟩ hp
    rcases hp.eq_one_or_self_of_dvd d hd with h | h <;> omega
  · intro hp
    have hlt := (Nat.not_prime_iff_minFac_lt h2).1 hp
    have hmp := Nat.minFac_prime (show y ≠ 1 by omega)
    exact ⟨y.minFac, ⟨hmp.two_le, by omega⟩, Nat.minFac_dvd y, hlt⟩

theorem sieve_runs (A : St w) (c N Bd : ℕ) (hNB : 4 * N + 2 ≤ Bd) (hW : Win w Bd)
    (h0 : A.v 6 = nv w N) (hz : ∀ y ≤ 2 * N, A.a 12 y = nv w 0) :
    Runs E sieve A c (37 * (2 * N) * (Nat.log 2 (2 * N) + 2) + 25 * (2 * N) + 13)
      (fun B d => d = c ∧ B.e = A.e ∧ VFr A B sieveS ∧ AFr A B [12] ∧ B.v 30 = nv w (2 * N) ∧
        ∀ y ≤ 2 * N, B.a 12 y = nv w (bit (marked (2 * N) y))) := by
  have hlt : ∀ k ≤ Bd, (k : ℤ) < 2 ^ (w - 1) := fun k hk => win_lt (hW.mono hk)
  set M := 2 * N with hM
  let Inv : ℕ → St w → ℕ → Prop := fun k B d => d = c ∧ B.e = A.e ∧ VFr A B sieveS ∧
    AFr A B [12] ∧ B.v 30 = nv w M ∧ ∀ y ≤ M, B.a 12 y = nv w (bit (marked k y))
  have A1 : (A.setv 30 (A.v 6 + A.v 6)).v 30 = nv w M := by
    simp only [St.setv_v, if_true, h0, nv_add, hM, two_mul]
  have H := forLoopV_runs (E := E) 24 30 26 27 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) sieveBody M (fun k => M / (k + 2) * 37 + 18) (hlt M (by omega)) Inv
    ?_ ?_ (A.setv 30 (A.v 6 + A.v 6)) c
    ⟨rfl, rfl, (VFr.refl _ _).setv 30 (by decide) _, AFr.refl _ _, A1, fun y hy => by
      simp only [St.setv_a]; (rw [hz y hy]) <;> simp [bit, marked]⟩
    (by rw [A1, nv_toInt (hlt M (by omega))])
  · refine Runs.bind' (r_add 30 6 6 A c) (H.mono le_rfl (fun B d h => h.1)) ?_
    have h1 := harm_le M
    have h2 : ∀ n, ∑ k ∈ Finset.range n, (M / (k + 2) * 37 + 18 + 7) =
        37 * ∑ k ∈ Finset.range n, M / (k + 2) + 25 * n := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring
    rw [h2]; nlinarith
  · rintro k B d x u hx ⟨h1, h2, h3, h4, h5, h6⟩
    have hx' : x ≠ 30 := by rcases hx with rfl | rfl | rfl <;> decide
    refine ⟨h1, h2, h3.setv x (by rcases hx with rfl | rfl | rfl <;> decide) u, h4, ?_, h6⟩
    simp only [St.setv_v]; rw [if_neg (Ne.symm hx')]; exact h5
  · intro k hk B d ⟨h1, h2, h3, h4, h5, h6⟩ hi hone hn
    have hBi : B.v 24 = nv w k := v_of_toInt hi
    have hone' : B.v 27 = nv w 1 := by rw [hone, nv_one_eq]
    have hsv : ∀ (C : St w) (x : Fin NV) (u : BitVec w) (y : Fin NV), (C.setv x u).v y =
        if y = x then u else C.v y := fun C x u y => by simp
    refine Runs.bind' (r_setn 41 2 B d) (Runs.bind' (r_add 42 24 41 _ d) (Runs.bind'
      (r_add 43 42 42 _ d) (Runs.bind' (r_add 44 30 27 _ d) (Runs.bind' (r_sub 45 43 44 _ d)
      ((sieveInner_runs (E := E) _ d M (k + 2) Bd (by omega) (by omega) (by omega) hW (marked k)
        ?g42 ?g44 ?g43 ?g45 ?g27 ?gc).mono le_rfl ?post) le_rfl) le_rfl) le_rfl) le_rfl) ?cost
    case g42 =>
      simp only [hsv, Fin.isValue, Fin.reduceEq, if_true, if_false, hBi, nv_add]
    case g44 =>
      simp only [hsv, Fin.isValue, Fin.reduceEq, if_true, if_false, h5, hone', nv_add]
    case g43 =>
      simp only [hsv, Fin.isValue, Fin.reduceEq, if_true, if_false, hBi, nv_add]
      congr 1; ring
    case g45 => simp only [hsv, Fin.isValue, Fin.reduceEq, if_true, if_false]
    case g27 => simp only [hsv, Fin.isValue, Fin.reduceEq, if_true, if_false, hone']
    case gc => simpa using h6
    case cost => norm_num [Nat.log]; omega
    case post =>
      rintro B' d' ⟨e1, e2, e3, e4, e5⟩
      refine ⟨⟨e1.trans h1, e2.trans h2, ?_, ?_, ?_, fun y hy => ?_⟩, ?_, ?_, ?_⟩
      · intro x hx
        have : x ≠ 41 ∧ x ≠ 42 ∧ x ≠ 43 ∧ x ≠ 44 ∧ x ≠ 45 := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact hx (by decide))
        rw [e3 x (fun h => by simp at h; omega)]
        simp only [hsv]
        rw [if_neg this.2.2.2.2, if_neg this.2.2.2.1, if_neg this.2.2.1, if_neg this.2.1,
          if_neg this.1]
        exact h3 x hx
      · intro t ht; rw [e4 t ht]; exact h4 t ht
      · rw [e3 30 (by decide)]; simpa using h5
      · rw [e5 y hy]; congr 1; apply bit_congr; rw [marked_succ]
      · rw [e3 24 (by decide)]; simp
      · rw [e3 30 (by decide)]; simp
      · rw [e3 27 (by decide)]; simp

/-! ## Clear and scan -/

def clr : HS := forLoop 24 31 26 27 (.seq (.setc 41 0) (.aset 12 24 41))

theorem clr_runs (A : St w) (c V : ℕ) (hV : A.v 31 = nv w V) (hW : Win w V) :
    Runs E clr A c (V * 39 + 12) (fun B d => d = c ∧ B.e = A.e ∧ VFr A B [24, 26, 27, 41] ∧
      AFr A B [12] ∧ ∀ v < V, B.a 12 v = nv w 0) := by
  have hVlt := win_lt hW
  let Inv : ℕ → St w → ℕ → Prop := fun k B d => d = c ∧ B.e = A.e ∧ VFr A B [24, 26, 27, 41] ∧
    AFr A B [12] ∧ ∀ v < k, B.a 12 v = nv w 0
  have H := forLoop_runs (E := E) 24 31 26 27 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (.seq (.setc 41 0) (.aset 12 24 41)) V 32 hVlt Inv ?_ ?_ A c
    ⟨rfl, rfl, VFr.refl _ _, AFr.refl _ _, fun v hv => absurd hv (Nat.not_lt_zero _)⟩
    (by rw [hV, nv_toInt hVlt])
  · exact H.mono (by omega) (fun B d h => h.1)
  · rintro k B d x u hx ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3.setv x (by rcases hx with rfl | rfl | rfl <;> decide) u, h4, h5⟩
  · intro k hk B d ⟨h1, h2, h3, h4, h5⟩ hi hone hn
    have hBi : B.v 24 = nv w k := v_of_toInt hi
    have hkW : Win w k := hW.mono hk.le
    refine Runs.bind' (r_setc 41 0 B d) (Runs.last (r_aset 12 24 41 _ d (k := k)
      (by simp [hBi]) (win_lt hkW) hkW) ?_) (by rw [cC_0])
    refine ⟨⟨h1, h2, (h3.setv 41 (by decide) _).seta _ _ _,
      (h4.setv _ _).seta 12 (by simp) _ _, fun v hv => ?_⟩, by simp, by simp, by simp⟩
    simp only [St.seta_a, St.setv_a, St.setv_v, if_true, true_and]
    by_cases hvk : v = k
    · rw [if_pos hvk, nv_zero_eq]
    · rw [if_neg hvk]; exact h5 v (by omega)

def scanBody : HS := .seq (.add 47 6 24) (.seq (.aget 48 12 47) (.seq (.sub 49 48 27)
  (.ite 49 (.seq (.aset 6 46 47) (.add 46 46 27)) .skip)))

def scan : HS := .seq (.setc 46 0) (forLoop 24 6 26 27 scanBody)

def pl (R k : ℕ) : List ℕ := (List.range' R k).filter fun p => decide (Nat.Prime p)

theorem pl_succ (R k : ℕ) : pl R (k + 1) = pl R k ++ (if (R + k).Prime then [R + k] else []) := by
  unfold pl
  rw [List.range'_concat, List.filter_append]
  congr 1
  simp only [Nat.one_mul, List.filter_cons, List.filter_nil]
  split_ifs <;> simp_all

theorem pl_length_le (R k : ℕ) : (pl R k).length ≤ k := by
  unfold pl
  exact (List.length_filter_le _ _).trans (by simp)

theorem pl_mem_lt (R k : ℕ) : ∀ p ∈ pl R k, p < R + k := by
  intro p hp
  unfold pl at hp
  simp only [List.mem_filter, List.mem_range'_1] at hp
  omega

theorem scan_runs (A : St w) (c R Bd : ℕ) (h2R : 2 ≤ R) (hRB : 2 * R + 2 ≤ Bd) (hW : Win w Bd)
    (h6 : A.v 6 = nv w R)
    (hcell : ∀ y ≤ 2 * R, A.a 12 y = nv w (bit (marked (2 * R) y))) :
    Runs E scan A c (R * 75 + 14) (fun B d => d = c ∧ B.e = A.e ∧
      VFr A B [24, 26, 27, 46, 47, 48, 49] ∧ AFr A B [6] ∧ B.v 46 = nv w (pl R R).length ∧
      ∀ i < (pl R R).length, B.a 6 i = nv w ((pl R R).getD i 0)) := by
  have hlt : ∀ k ≤ Bd, (k : ℤ) < 2 ^ (w - 1) := fun k hk => win_lt (hW.mono hk)
  have hsv : ∀ (C : St w) (x : Fin NV) (u : BitVec w) (y : Fin NV), (C.setv x u).v y =
      if y = x then u else C.v y := fun C x u y => by simp
  let A1 := A.setv 46 (BitVec.ofInt w 0)
  let Inv : ℕ → St w → ℕ → Prop := fun k B d => d = c ∧ B.e = A.e ∧
    VFr A B [24, 26, 27, 46, 47, 48, 49] ∧ AFr A B [6] ∧ B.v 46 = nv w (pl R k).length ∧
      ∀ i < (pl R k).length, B.a 6 i = nv w ((pl R k).getD i 0)
  have h61 : A1.v 6 = nv w R := by simp only [A1, hsv, Fin.isValue, Fin.reduceEq, if_false, h6]
  have H := forLoop_runs (E := E) 24 6 26 27 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) scanBody R 68 (hlt R (by omega)) Inv ?_ ?_ A1 c
    ⟨rfl, rfl, (VFr.refl _ _).setv 46 (by decide) _, AFr.refl _ _, by
      simp [A1, pl, nv_zero_eq], fun i hi => by simp [pl] at hi⟩
    (by rw [h61, nv_toInt (hlt R (by omega))])
  · refine Runs.bind' (r_setc 46 0 A c) (H.mono le_rfl (fun B d h => h.1)) ?_
    rw [cC_0]; omega
  · rintro k B d x u hx ⟨e1, e2, e3, e4, e5, e6⟩
    have hx' : x ≠ 46 := by rcases hx with rfl | rfl | rfl <;> decide
    refine ⟨e1, e2, e3.setv x (by rcases hx with rfl | rfl | rfl <;> decide) u, e4, ?_, e6⟩
    simp only [St.setv_v]; rw [if_neg (Ne.symm hx')]; exact e5
  · intro k hk B d ⟨e1, e2, e3, e4, e5, e6⟩ hi hone hn
    have hBi : B.v 24 = nv w k := v_of_toInt hi
    have hone' : B.v 27 = nv w 1 := by rw [hone, nv_one_eq]
    have hB6 : B.v 6 = nv w R := by rw [e3 6 (by decide), h6]
    have hBa12 : B.a 12 = A.a 12 := e4 12 (by decide)
    have hy : (B.setv 47 (B.v 6 + B.v 24)).v 47 = nv w (R + k) := by
      simp only [hsv, if_true, hB6, hBi, nv_add]
    have hyW : Win w (R + k) := hW.mono (by omega)
    set len := (pl R k).length with hlen
    have hlenk := pl_length_le R k
    have hlenW : Win w len := hW.mono (by omega)
    set mk := bit (marked (2 * R) (R + k)) with hmk
    have hmk1 : mk ≤ 1 := bit_le _
    have hcellk : A.a 12 (R + k) = nv w mk := hcell (R + k) (by omega)
    refine Runs.bind' (r_add 47 6 24 B d) (Runs.bind' (r_aget 48 12 47 _ d (k := R + k) hy
      (win_lt hyW) hyW) (Runs.bind' (r_sub 49 48 27 _ d) (Runs.ite (ka := 31) (kb := 0) ?_ ?_)
      le_rfl) le_rfl) (by omega)
    · intro hneg
      simp only [hsv, Fin.isValue, Fin.reduceEq, if_true, if_false, St.setv_a, hBa12, hcellk,
          hone'] at hneg
      rw [nv_lt_iff (hlt _ (by omega)) (hlt 1 (by omega))] at hneg
      have hm0 : ¬ marked (2 * R) (R + k) := by
        intro h; simp [hmk, bit, h] at hneg
      have hpr : (R + k).Prime := by
        by_contra hc; exact hm0 ((marked_iff (2 * R) (R + k) (by omega) (by omega)).2 hc)
      refine Runs.bind' (r_aset 6 46 47 _ d (k := len) ?_ (win_lt hlenW) hlenW)
        (Runs.last (r_add 46 46 27 _ d) ?_) le_rfl
      · simp only [hsv, Fin.isValue, Fin.reduceEq, if_false, e5]
      refine ⟨⟨e1, e2, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · exact (((((e3.setv 47 (by decide) _).setv 48 (by decide) _).setv 49 (by decide) _).seta
          _ _ _).setv 46 (by decide) _)
      · exact (((((e4.setv _ _).setv _ _).setv _ _).seta 6 (by decide) _ _).setv _ _)
      · simp only [hsv, Fin.isValue, Fin.reduceEq, if_true, if_false, St.seta_v, e5, hone',
          nv_add, pl_succ, if_pos hpr, List.length_append, List.length_singleton, hlen]
      · intro i hi
        rw [pl_succ, if_pos hpr] at hi ⊢
        simp only [List.length_append, List.length_singleton] at hi
        simp only [St.setv_a, St.seta_a, true_and]
        by_cases hil : i = len
        · rw [if_pos hil]
          simp only [hsv, Fin.isValue, Fin.reduceEq, if_true, if_false, hB6, hBi, nv_add]
          rw [hil, hlen, List.getD_append_right _ _ _ _ le_rfl]; simp
        · rw [if_neg hil, List.getD_append _ _ _ _ (by omega)]
          exact e6 i (by omega)
      · simp only [hsv, Fin.isValue, Fin.reduceEq, if_false, St.seta_v, hBi]
      · simp only [hsv, Fin.isValue, Fin.reduceEq, if_false, St.seta_v]
      · simp only [hsv, Fin.isValue, Fin.reduceEq, if_false, St.seta_v]
    · intro hneg
      simp only [hsv, Fin.isValue, Fin.reduceEq, if_true, if_false, St.setv_a, hBa12, hcellk,
          hone'] at hneg
      rw [nv_lt_iff (hlt _ (by omega)) (hlt 1 (by omega))] at hneg
      have hm0 : marked (2 * R) (R + k) := by
        by_contra h; simp [hmk, bit, h] at hneg
      have hpr : ¬ (R + k).Prime := (marked_iff (2 * R) (R + k) (by omega) (by omega)).1 hm0
      refine (Runs.skip _ d).mono le_rfl (fun B' d' h => ?_)
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨⟨e1, e2, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · exact (((e3.setv 47 (by decide) _).setv 48 (by decide) _).setv 49 (by decide) _)
      · exact (((e4.setv _ _).setv _ _).setv _ _)
      · simp only [hsv, Fin.isValue, Fin.reduceEq, if_false, e5, pl_succ, if_neg hpr,
          List.append_nil, hlen]
      · intro i hi
        rw [pl_succ, if_neg hpr, List.append_nil] at hi ⊢
        simp only [St.setv_a]; exact e6 i hi
      · simp only [hsv, Fin.isValue, Fin.reduceEq, if_false]
      · simp only [hsv, Fin.isValue, Fin.reduceEq, if_false]
      · simp only [hsv, Fin.isValue, Fin.reduceEq, if_false]


/-! ## Numeric facts -/

theorem rootP_pos (n u v : ℕ) (hn : 1 ≤ n) : 1 ≤ RecoveryStorage3SUM.Variant.rootP n u v :=
  Nat.le_findGreatest (Nat.one_le_pow _ _ hn) (by simpa using Nat.one_le_pow _ _ hn)

theorem rootP_le (n u v : ℕ) (hn : 1 ≤ n) (hv : 0 < v) (huv : u ≤ 2 * v) :
    RecoveryStorage3SUM.Variant.rootP n u v ≤ n ^ 2 := by
  have hs : (RecoveryStorage3SUM.Variant.rootP n u v) ^ v ≤ n ^ u :=
    Nat.findGreatest_spec (P := fun r => r ^ v ≤ n ^ u) (Nat.zero_le _)
      (by simp [Nat.pos_iff_ne_zero.mp hv])
  by_contra h
  push_neg at h
  have h1 : n ^ u ≤ (n ^ 2) ^ v := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right hn (by omega)
  have h2 : (n ^ 2) ^ v < (RecoveryStorage3SUM.Variant.rootP n u v) ^ v :=
    Nat.pow_lt_pow_left h (by omega)
  omega

theorem lg_le (n : ℕ) : lg n ≤ n + 3 := by
  unfold lg; have := Nat.log_le_self 2 (n + 2); omega

theorem lg_two (n : ℕ) : 2 ≤ lg n := by
  unfold lg
  have : 1 ≤ Nat.log 2 (n + 2) := Nat.le_log_of_pow_le (by norm_num) (by omega)
  omega

theorem Rp_bounds (X : PCtx) (hc : 0 < X.cfg.c) (ha : 2 * X.cfg.a ≤ X.cfg.c) (hn : 1 ≤ X.n) :
    2 ≤ X.Rp ∧ X.Rp ≤ (X.n + 3) ^ 5 := by
  have h1 := rootP_pos X.n (3 * X.cfg.c + 2 * X.cfg.a) (2 * X.cfg.c) hn
  have h2 := rootP_le X.n (3 * X.cfg.c + 2 * X.cfg.a) (2 * X.cfg.c) hn (by omega) (by omega)
  have h3 := lg_le X.n
  have h4 := lg_two X.n
  show 2 ≤ RecoveryStorage3SUM.Variant.rootP _ _ _ * lg X.n ^ 3 ∧
    RecoveryStorage3SUM.Variant.rootP _ _ _ * lg X.n ^ 3 ≤ (X.n + 3) ^ 5
  constructor
  · have : 8 ≤ lg X.n ^ 3 := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ lg X.n ^ 3 := Nat.pow_le_pow_left h4 3
    nlinarith
  · calc RecoveryStorage3SUM.Variant.rootP _ _ _ * lg X.n ^ 3 ≤ (X.n + 3) ^ 2 * (X.n + 3) ^ 3 := by
          apply Nat.mul_le_mul
          · exact h2.trans (Nat.pow_le_pow_left (by omega) 2)
          · exact Nat.pow_le_pow_left h3 3
      _ = (X.n + 3) ^ 5 := by ring

theorem bigI_ge (X : PCtx) : 4 * (X.n + 3) ^ 5 + 2 ≤ bigI X.cfg X.n := by
  unfold bigI
  have h1 : 12 ^ 4 ≤ (X.cfg.cJ + X.cfg.cK + X.cfg.cA + 12) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : (X.n + 3) ^ 5 ≤ (X.n + 2) ^ 10 := by
    calc (X.n + 3) ^ 5 ≤ ((X.n + 2) ^ 2) ^ 5 := Nat.pow_le_pow_left (by nlinarith) 5
      _ = (X.n + 2) ^ 10 := by ring
  have h3 : 1 ≤ (X.n + 2) ^ 10 := Nat.one_le_pow _ _ (by omega)
  nlinarith

theorem log_two_mul_le (R : ℕ) (hR : 1 ≤ R) : Nat.log 2 (2 * R) ≤ lg R := by
  unfold lg
  have h1 : R + 2 < 2 ^ (Nat.log 2 (R + 2)).succ := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : 2 * R < 2 ^ (Nat.log 2 (R + 2) + 2) := by rw [pow_succ]; rw [Nat.succ_eq_add_one] at h1; omega
  have := Nat.log_lt_of_lt_pow (by omega) h2
  omega

/-! ## Stage transport -/

theorem S_mk_congr (X : PCtx) (A B : St X.w)
    (hv : ∀ x : Fin NV, x.val < 16 → x ≠ vNP → B.v x = A.v x)
    (ha : ∀ t : Fin NA, t.val < 6 → B.a t = A.a t) (h : X.S_mk A) : X.S_mk B := by
  simp only [PCtx.S_mk, PCtx.S_R, PCtx.S_par, PCtx.S_in, PCtx.MKok, VI, ALo] at h ⊢
  rw [hv vN (by decide) (by decide), hv vWH (by decide) (by decide), hv vLG (by decide) (by decide),
    hv vTAU (by decide) (by decide), hv vL (by decide) (by decide), hv vS (by decide) (by decide),
    hv vRP (by decide) (by decide), hv vK (by decide) (by decide), hv vJ (by decide) (by decide),
    hv vNA (by decide) (by decide), hv vT (by decide) (by decide), hv vTH (by decide) (by decide),
    hv vBR (by decide) (by decide), ha aAS (by decide), ha aBS (by decide), ha aRV (by decide),
    ha aBSO (by decide), ha aASO (by decide), ha aMK (by decide)]
  exact h

/-! ## The phase -/

def svProg : HS := .seq (.add 30 6 6) (.seq (.setc 28 1) (.seq (.add 31 30 28) (.seq clr
  (.seq sieve (.seq scan (.mov 12 46))))))

theorem svProg_evalFree : svProg.EvalFree := by
  simp [svProg, clr, sieve, sieveBody, sieveInner, scan, scanBody, forLoop, HS.EvalFree]

def svL : List (Fin NV) := [12, 24, 26, 27, 28, 30, 31, 41, 42, 43, 44, 45, 46, 47, 48, 49]

theorem svProg_runs (A : St w) (c R Bd : ℕ) (h2R : 2 ≤ R) (hRB : 4 * R + 2 ≤ Bd) (hW : Win w Bd)
    (h6 : A.v 6 = nv w R) :
    Runs E svProg A c (1 + 4 + 1 + ((2 * R + 1) * 39 + 12) +
      (37 * (2 * R) * (Nat.log 2 (2 * R) + 2) + 25 * (2 * R) + 13) + (R * 75 + 14) + 2)
      (fun B d => d = c ∧ B.e = A.e ∧ VFr A B svL ∧ AFr A B [6, 12] ∧
        B.v 12 = nv w (pl R R).length ∧
        ∀ i < (pl R R).length, B.a 6 i = nv w ((pl R R).getD i 0)) := by
  have hlt : ∀ k ≤ Bd, (k : ℤ) < 2 ^ (w - 1) := fun k hk => win_lt (hW.mono hk)
  have hsv : ∀ (C : St w) (x : Fin NV) (u : BitVec w) (y : Fin NV), (C.setv x u).v y =
      if y = x then u else C.v y := fun C x u y => by simp
  refine Runs.bind' (r_add 30 6 6 A c) (Runs.bind' (r_setc 28 1 _ c) (Runs.bind'
    (r_add 31 30 28 _ c) (Runs.seq' (clr_runs (E := E) _ c (2 * R + 1) ?h31 (hW.mono (by omega)))
    (fun B1 d1 hB1 => ?_) (k2 := (37 * (2 * R) * (Nat.log 2 (2 * R) + 2) + 25 * (2 * R) + 13) +
      (R * 75 + 14) + 2) le_rfl) le_rfl) (by rw [cC_1])) (by omega)
  case h31 =>
    simp only [hsv, Fin.isValue, Fin.reduceEq, if_true, if_false, h6, nv_add]
    rw [show (BitVec.ofInt w 1) = nv w 1 by simp [nv, iv], nv_add]; congr 1; omega
  obtain ⟨a1, a2, a3, a4, a5⟩ := hB1
  have hB16 : B1.v 6 = nv w R := by
    rw [a3 6 (by decide)]; simp only [hsv, Fin.isValue, Fin.reduceEq, if_false, h6]
  refine Runs.seq' (sieve_runs (E := E) B1 d1 R Bd hRB hW hB16 (fun y hy => a5 y (by omega)))
    (fun B2 d2 hB2 => ?_) (k2 := R * 75 + 14 + 2) (by omega)
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hB2
  have hB26 : B2.v 6 = nv w R := by rw [b3 6 (by decide), hB16]
  refine Runs.seq' (scan_runs (E := E) B2 d2 R Bd h2R (by omega) hW hB26 b6)
    (fun B3 d3 hB3 => ?_) (k2 := 2) (by omega)
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hB3
  refine Runs.last (r_mov 12 46 _ d3) ?_
  refine ⟨by rw [c1, b1, a1], ?_, ?_, ?_, ?_, ?_⟩
  · simp only [St.setv_e]; rw [c2, b2, a2]; simp
  · have v0 : VFr A (((A.setv 30 (A.v 6 + A.v 6)).setv 28 (BitVec.ofInt w 1)).setv 31
        (((A.setv 30 (A.v 6 + A.v 6)).setv 28 (BitVec.ofInt w 1)).v 30 +
          ((A.setv 30 (A.v 6 + A.v 6)).setv 28 (BitVec.ofInt w 1)).v 28)) svL :=
      (((VFr.refl A svL).setv 30 (by decide) _).setv 28 (by decide) _).setv 31 (by decide) _
    exact ((v0.trans (a3.mono (by decide))).trans ((b3.mono (by decide)).trans
      (c3.mono (by decide)))).setv 12 (by decide) _
  · exact (((a4.mono (by decide)).trans ((b4.mono (by decide)).trans (c4.mono (by decide)))).setv
      _ _)
  · simp only [hsv, if_true, c5]
  · intro i hi; simp only [St.setv_a]; exact c6 i hi

theorem svL_val : ∀ x ∈ svL, x.val = 12 ∨ 24 ≤ x.val := by decide

theorem arr_val : ∀ t ∈ ([6, 12] : List (Fin NA)), 6 ≤ t.val := by decide

theorem coe_list (l : List ℕ) : (l.map fun p => (p : ℤ)) = List.map (fun a => ((a : ℕ) : ℤ)) l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons] at *
    rw [← ih]; rfl

theorem pl_eq (R : ℕ) : pl R R = primesIn R := rfl

end RS3_PR4

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RS3_RR RecoveryStorage3SUM.PR RS3_PR4
open RecoveryStorage3SUM.Variant (lg theta fySteps sampleR labelOf vecS primesIn primeS
  attemptS retry seqOpt blocksS fnOrder gMap fnPr prepSampler Stored WFStored)

theorem solution (S : PSt) : ∃ ph : HS, ph.EvalFree ∧ ∃ κ : ℕ, ∀ X : PCtx, X.S = S → X.Good →
    X.cfg.n0 < X.n → ∀ (A : St X.w) c, X.S_mk A → X.ExtInit A →
    Runs X.E ph A c (κ * X.shSv) (fun A' c' => X.S_pr A' ∧ X.ExtInit A' ∧ c' = c) := by
  refine ⟨svProg, svProg_evalFree, 1000, fun X _ hG hn0 A c hmk hext => ?_⟩
  have hn : 1 ≤ X.n := by omega
  obtain ⟨hR2, hRle⟩ := Rp_bounds X hG.2.2.1 hG.2.2.2.1 hn
  have hWin : Win X.w (bigI X.cfg X.n + X.Gd.P.length) := hG.2.1.2.2.1
  have hBd : 4 * X.Rp + 2 ≤ bigI X.cfg X.n + X.Gd.P.length := by
    have := bigI_ge X; omega
  have h6 : A.v 6 = nv X.w X.Rp := v_of_toInt hmk.1.1.2.2.2.2.2.1
  have H := svProg_runs (E := X.E) A c X.Rp _ hR2 hBd hWin h6
  have hlt : ((primesIn X.Rp).length : ℤ) < 2 ^ (X.w - 1) := by
    have := pl_length_le X.Rp X.Rp
    have := win_lt (hWin.mono (show (primesIn X.Rp).length ≤ _ by rw [← pl_eq]; omega))
    exact this
  have hsvL : ∀ x : Fin NV, x.val < 16 → x ≠ vNP → x ∉ svL := by
    intro x hx hne hm
    rcases svL_val x hm with h | h
    · exact hne (Fin.ext h)
    · omega
  have haL : ∀ t : Fin NA, t.val < 6 → t ∉ ([6, 12] : List (Fin NA)) := by
    intro t ht hm
    have := arr_val t hm
    omega
  refine H.mono ?_ ?_
  · have hL := log_two_mul_le X.Rp (by omega)
    have hL1 : 1 ≤ lg X.Rp := by unfold lg; omega
    show _ ≤ 1000 * ((X.Rp + 1) * lg X.Rp)
    generalize X.Rp = R at *
    generalize Nat.log 2 (2 * R) = LL at *
    generalize lg R = L at *
    have h1 : R * LL ≤ R * L := Nat.mul_le_mul_left _ hL
    have h4 : R ≤ R * L := Nat.le_mul_of_pos_right _ hL1
    have e : 37 * (2 * R) * (LL + 2) = 74 * (R * LL) + 148 * R := by ring
    have e2 : 1000 * ((R + 1) * L) = 1000 * (R * L) + 1000 * L := by ring
    rw [e, e2]; omega
  · rintro B d ⟨e1, e2, e3, e4, e5, e6⟩
    refine ⟨⟨S_mk_congr X A B ?_ ?_ hmk, ?_, ?_⟩, fun m => by rw [e2]; exact hext m, e1⟩
    · intro x hx hne
      exact e3 x (hsvL x hx hne)
    · intro t ht
      exact e4 t (haL t ht)
    · show (B.v 12).toInt = _
      rw [e5, pl_eq, nv_toInt hlt]
    · intro i hi
      have hi' : i < (primesIn X.Rp).length := by simpa using hi
      show (B.a 6 (0 + i)).toInt = _
      rw [zero_add, e6 i (by rw [pl_eq]; exact hi'), pl_eq]
      have hmem : (primesIn X.Rp).getD i 0 < 2 * X.Rp := by
        rw [List.getD_eq_getElem _ _ hi']
        have := pl_mem_lt X.Rp X.Rp _ (by rw [pl_eq]; exact List.getElem_mem hi')
        omega
      rw [nv_toInt (win_lt (hWin.mono (by omega))), coe_list]
      simp [List.getElem?_eq_getElem hi']
