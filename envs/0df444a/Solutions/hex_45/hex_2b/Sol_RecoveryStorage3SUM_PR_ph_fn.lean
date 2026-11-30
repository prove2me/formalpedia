-- Prove2me | solution 1 for RecoveryStorage3SUM.PR.ph_fn
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:53:21.879713+00:00
-- url     : https://prove2.me/submissions/1ff45a93-4a7a-489a-a5ca-4cceb8f797cc

import Mathlib
import Definitions.hex_06.hex_02.Def_RecoveryStorage3SUM_PR
import Theorems.hex_45.hex_30.Thm_RecoveryStorage3SUM_PR_fn_one


set_option autoImplicit false

namespace RS3_PR8

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR

variable {w : ℕ} {E : Env}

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

theorem win_lt {k : ℕ} (h : Win w k) : (k : ℤ) < 2 ^ (w - 1) := by
  unfold Win at h
  have : ((100 + 32 * k + 32 : ℕ) : ℤ) ≤ ((2 ^ (w - 1) : ℕ) : ℤ) := by exact_mod_cast h
  push_cast at this; omega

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
        (fun A' c' => Inv N A' c' ∧ (A'.v n).toInt = N ∧ A'.v one = 1) := by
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
  · rintro B d ⟨hI, -, hone, hn, -⟩; exact ⟨hI, hn, hone⟩
  · rw [cC_1, cC_0]
    have : ∑ k ∈ Finset.range N, (cost k + 2 + 5) = ∑ k ∈ Finset.range N, (cost k + 7) := by
      apply Finset.sum_congr rfl; intro k _; omega
    omega

theorem EL_append (A : St w) (p : ℕ) (l1 l2 : List ℤ) :
    RecoveryStorage3SUM.PR.EL A p (l1 ++ l2) ↔
      RecoveryStorage3SUM.PR.EL A p l1 ∧ RecoveryStorage3SUM.PR.EL A (p + l1.length) l2 := by
  unfold RecoveryStorage3SUM.PR.EL
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i (by simp; omega)
      rwa [List.getD_append _ _ _ _ hi] at this
    · have := h (l1.length + i) (by simp; omega)
      rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left] at this
      rwa [Nat.add_assoc]
  · rintro ⟨h1, h2⟩ i hi
    by_cases hi1 : i < l1.length
    · rw [List.getD_append _ _ _ _ hi1]; exact h1 i hi1
    · have := h2 (i - l1.length) (by simp at hi; omega)
      rw [List.getD_append_right _ _ _ _ (by omega)]
      rwa [Nat.add_assoc, Nat.add_sub_cancel' (by omega)] at this

end RS3_PR8

set_option autoImplicit false

namespace RS3_PR8

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RS3_RR RecoveryStorage3SUM.PR
open RecoveryStorage3SUM.Variant (lg theta fySteps sampleR labelOf vecS primesIn primeS
  attemptS retry seqOpt blocksS fnOrder gMap fnPr prepSampler Stored WFStored swapL rootP iroot)

lemma draw_lt' (u : unitInterval) (m : ℕ) : MatroidSensOracle.draw u m < max m 1 := by
  unfold MatroidSensOracle.draw; omega

def AllS {α : Type} (P : α → Prop) : Sampler α → Prop
  | .ret a => P a
  | .draw m k => ∀ v, v < max m 1 → AllS P (k v)

lemma AllS.run {α : Type} {P : α → Prop} {s : Sampler α} (h : AllS P s) (ω : Coins) (c : ℕ) :
    P (s.run ω c).1 := by
  induction s generalizing c with
  | ret a => exact h
  | draw m k ih => exact ih _ (h _ (draw_lt' _ _)) _

lemma AllS.bind {α β : Type} {P : α → Prop} {Q : β → Prop} {s : Sampler α} {f : α → Sampler β}
    (h : AllS P s) (hf : ∀ a, P a → AllS Q (f a)) : AllS Q (s.bind f) := by
  induction s with
  | ret a => exact hf a h
  | draw m k ih => intro v hv; exact ih v (h v hv)

lemma AllS.map {α β : Type} {P : α → Prop} {Q : β → Prop} {s : Sampler α} {f : α → β}
    (h : AllS P s) (hf : ∀ a, P a → Q (f a)) : AllS Q (s.map f) :=
  h.bind fun a ha => hf a ha

lemma AllS.mono {α : Type} {P Q : α → Prop} {s : Sampler α} (h : AllS P s) (hPQ : ∀ a, P a → Q a) :
    AllS Q s := by
  induction s with
  | ret a => exact hPQ a h
  | draw m k ih => intro v hv; exact ih v (h v hv)

lemma swapL_length (l : List ℤ) (i j : ℕ) : (swapL l i j).length = l.length := by
  simp [swapL]

lemma swapL_getElem (l : List ℤ) (i j : ℕ) (hi : i < l.length) (hj : j < l.length) (k : ℕ)
    (hk : k < (swapL l i j).length) :
    (swapL l i j)[k] = if k = j then l[i] else if k = i then l[j] else l[k]'(by
      rw [swapL_length] at hk; exact hk) := by
  simp only [swapL, List.getElem_set, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
  split_ifs <;> (try subst_vars) <;> simp_all

lemma swapL_perm (l : List ℤ) (i j : ℕ) (hi : i < l.length) (hj : j < l.length) :
    (swapL l i j).Perm l := by
  have key : swapL l i j = List.ofFn ((fun k : Fin l.length => l[(k : ℕ)]) ∘
      Equiv.swap (⟨i, hi⟩ : Fin l.length) ⟨j, hj⟩) := by
    apply List.ext_getElem
    · simp [swapL_length]
    · intro k hk1 hk2
      rw [swapL_getElem l i j hi hj k hk1, List.getElem_ofFn]
      simp only [Function.comp, Equiv.swap_apply_def, Fin.ext_iff]
      split_ifs <;> (try subst_vars) <;> simp_all
  rw [key]
  refine (Equiv.Perm.ofFn_comp_perm _ _).trans ?_
  rw [List.ofFn_getElem]

lemma swapL_take (l : List ℤ) (i j : ℕ) (hij : i ≤ j) (hj : j < l.length) :
    (swapL l i j).take i = l.take i := by
  apply List.ext_getElem
  · simp [swapL_length]
  · intro k hk1 hk2
    simp only [List.length_take] at hk1
    rw [List.getElem_take, List.getElem_take, swapL_getElem l i j (by omega) hj k
      (by rw [swapL_length]; omega), if_neg (by omega), if_neg (by omega)]

lemma fy_all (k : ℕ) : ∀ (l : List ℤ) (t : ℕ), t + k ≤ l.length →
    AllS (fun l' => l'.Perm l ∧ l'.take t = l.take t) (fySteps k l t) := by
  induction k with
  | zero => intro l t _; exact ⟨List.Perm.refl _, rfl⟩
  | succ k ih =>
    intro l t hk v hv
    have hv' : v < l.length - t := by omega
    have hsl := swapL_length l t (t + v)
    refine (ih (swapL l t (t + v)) (t + 1) (by omega)).mono ?_
    rintro l' ⟨h1, h2⟩
    refine ⟨h1.trans (swapL_perm l t (t + v) (by omega) (by omega)), ?_⟩
    have := congrArg (List.take t) h2
    rw [List.take_take, List.take_take, min_eq_left (by omega)] at this
    rw [this, swapL_take l t (t + v) (by omega) (by omega)]

lemma retry_all {β : Type} (s : Sampler β) (ok : β → Prop) (Q : β → Prop) (hs : AllS Q s) :
    ∀ m, AllS (fun o => ∀ x, o = some x → Q x ∧ ok x) (retry s ok m) := by
  classical
  intro m
  induction m with
  | zero => intro x hx; cases hx
  | succ m ih =>
    show AllS _ (Sampler.bind s _)
    refine hs.bind fun x hx => ?_
    split_ifs with h
    · intro y hy; cases hy; exact ⟨hx, h⟩
    · exact ih

lemma seqOpt_all {β : Type} (s : Sampler (Option β)) (Q : β → Prop)
    (hs : AllS (fun o => ∀ x, o = some x → Q x) s) :
    ∀ J, AllS (fun o => ∀ f, o = some f → ∀ j, Q (f j)) (seqOpt J s) := by
  intro J
  induction J with
  | zero => intro f _ j; exact j.elim0
  | succ J ih =>
    show AllS _ (Sampler.bind s _)
    refine hs.bind fun o ho => ?_
    rcases o with _ | x
    · intro f hf; cases hf
    · refine ih.map fun o' ho' f hf => ?_
      rcases o' with _ | g
      · cases hf
      · simp only [Option.map_some, Option.some.injEq] at hf
        subst hf
        intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · simpa using ho x rfl
        · simpa using ho' g rfl i

lemma vecS_all {β : Type} (s : Sampler β) (Q : β → Prop) (hs : AllS Q s) :
    ∀ K, AllS (fun f => ∀ i, Q (f i)) (vecS K s) := by
  intro K
  induction K with
  | zero => intro i; exact i.elim0
  | succ K ih =>
    refine hs.bind fun x hx => ih.map fun f hf i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hx
    · simpa using hf j

lemma primeS_all (Rp : ℕ) (hRp : 2 ≤ Rp) : AllS (· ∈ primeSpaceP Rp) (primeS Rp) := by
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul Rp (by omega)
  have hp2 : p < 2 * Rp := by
    rcases lt_or_eq_of_le h2 with h | h
    · exact h
    · have := (Nat.Prime.even_iff hp).mp ⟨Rp, by omega⟩; omega
  have hmem : p ∈ primesIn Rp := by
    unfold primesIn
    rw [List.mem_filter, List.mem_range'_1]
    exact ⟨⟨by omega, by omega⟩, by simpa using hp⟩
  have hlen : 0 < (primesIn Rp).length := List.length_pos_of_mem hmem
  intro v hv
  have hv' : v < (primesIn Rp).length := by omega
  show (primesIn Rp).getD v 0 ∈ primeSpaceP Rp
  rw [List.getD_eq_getElem _ _ hv']
  have hall : ∀ q ∈ primesIn Rp, (Rp ≤ q ∧ q < Rp + Rp) ∧ decide (Nat.Prime q) = true := by
    intro q hq
    unfold primesIn at hq
    rwa [List.mem_filter, List.mem_range'_1] at hq
  have := hall _ (List.getElem_mem hv')
  simp only [primeSpaceP, Finset.mem_filter, Finset.mem_Ico]
  refine ⟨⟨this.1.1, by omega⟩, by simpa using this.2⟩

lemma Rp_ge (cfg : VCfg) (n : ℕ) (hn : 1 ≤ n) : 2 ≤ cfg.Rp n := by
  have h1 : 1 ≤ rootP n (3 * cfg.c + 2 * cfg.a) (2 * cfg.c) := by
    unfold rootP iroot
    exact Nat.le_findGreatest (Nat.one_le_pow _ _ hn) (by simpa using Nat.one_le_pow _ _ hn)
  have h2 : 2 ≤ lg n := by
    unfold lg
    have := Nat.log_pos (b := 2) (n := n + 2) (by norm_num) (by omega)
    omega
  have h3 : lg n ≤ lg n ^ 3 := Nat.le_self_pow (by norm_num) _
  unfold RecoveryStorage3SUM.Variant.Cfg.Rp
  calc 2 ≤ lg n ^ 3 := by omega
    _ ≤ _ := Nat.le_mul_of_pos_left _ h1

/-! ## Support of the list-level attempt sampler -/

lemma partL_all (n L : ℕ) :
    AllS (fun x : List ℤ × List ℤ => x.1.Perm (idxL n) ∧ x.2.Perm (idxL L)) (partL n L) :=
  (fy_all n (idxL n) 0 (by simp [idxL])).bind fun _ hι =>
    (fy_all L (idxL L) 0 (by simp [idxL])).map fun _ hρ => ⟨hι.1, hρ.1⟩

lemma attL_all (n Rp K L : ℕ) (hRp : 2 ≤ Rp) :
    AllS (fun x : AttL K => x.1 ∈ primeSpaceP Rp ∧
      ∀ k, (x.2 k).1.Perm (idxL n) ∧ (x.2 k).2.Perm (idxL L)) (attemptL n Rp K L) :=
  (primeS_all Rp hRp).bind fun _ hp => (vecS_all _ _ (partL_all n L) K).map fun _ hv => ⟨hp, hv⟩

lemma att_facts (X : PCtx) (hn : 1 ≤ X.n) (runsL : Fin X.J → AttL X.K)
    (h : X.att.1 = some runsL) (j : Fin X.J) :
    (runsL j).1 ∈ primeSpaceP X.Rp ∧
      ∀ k, ((runsL j).2 k).1.Perm (idxL X.n) ∧ ((runsL j).2 k).2.Perm (idxL X.L) := by
  have hr := retry_all (attemptL X.n X.Rp X.K X.L) X.okL _ (attL_all X.n X.Rp X.K X.L
    (Rp_ge X.cfg X.n hn)) (X.cfg.NA X.n)
  have hs := (seqOpt_all _ _ (hr.mono fun o ho x hx => (ho x hx).1) X.J).run X.ω X.c1
  exact hs runsL h j

/-! ## Coin blocks -/

lemma blocksS_run {ι : Type} [DecidableEq ι] (len P : ι → ℕ) (ω : Coins) :
    ∀ (xs : List ι) (c : ℕ),
      ((blocksS len P xs).run ω c).2 = c + (xs.map len).sum ∧
      ∀ ys x zs, xs = ys ++ x :: zs → x ∉ ys → ((blocksS len P xs).run ω c).1 x =
        fun t => if t < len x then draw (ω (c + (ys.map len).sum + t)) (P x) else 0 := by
  intro xs
  induction xs with
  | nil =>
    intro c
    refine ⟨by simp [blocksS, Sampler.run], fun ys x zs h => ?_⟩
    exact absurd h (by simp)
  | cons y xs ih =>
    intro c
    obtain ⟨ih2, ih1⟩ := ih (c + len y)
    simp only [blocksS]
    rw [Sampler.run_bind, Sampler.uniformVec_run, Sampler.run_map]
    dsimp only
    refine ⟨by simp only [List.map_cons, List.sum_cons]; rw [ih2]; ring, fun ys x zs h hx => ?_⟩
    rcases ys with _ | ⟨y', ys⟩
    · simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [Function.update_self]
      funext t
      simp only [List.map_nil, List.sum_nil, Nat.add_zero]
      split_ifs <;> rfl
    · simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, hxs⟩ := h
      have hxy : x ≠ y := fun e => hx (by rw [e]; simp)
      have hx' : x ∉ ys := fun hm => hx (List.mem_cons_of_mem _ hm)
      rw [Function.update_of_ne hxy, ih1 ys x zs hxs hx']
      funext t
      simp only [List.map_cons, List.sum_cons]
      congr 3; ring

/-! ## Parts -/

lemma idxOf_map_eq (g : ℤ → ℤ) (a b : ℤ) :
    ∀ l : List ℤ, (∀ x ∈ l, g x = a ↔ x = b) → (l.map g).idxOf a = l.idxOf b := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons x l ih =>
    intro h
    simp only [List.map_cons, List.idxOf_cons]
    have hx := h x (by simp)
    rw [ih fun y hy => h y (by simp [hy])]
    by_cases hb : x = b
    · have h1 : (g x == a) = true := by simpa using hx.mpr hb
      have h2 : (x == b) = true := by simp [hb]
      rw [h1, h2]
    · have h1 : (g x == a) = false := by simpa using fun e => hb (hx.mp e)
      have h2 : (x == b) = false := by simp [hb]
      rw [h1, h2]

lemma mem_idxL {n : ℕ} {x : ℤ} : x ∈ idxL n ↔ 0 ≤ x ∧ x < n := by
  unfold idxL
  simp
  constructor
  · rintro ⟨m, hm, rfl⟩; omega
  · intro h; exact ⟨x.toNat, by omega, by omega⟩

lemma getD_idxOf (as : List ℤ) {a : ℤ} (ha : a ∈ as) : as.getD (as.idxOf a) 0 = a := by
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem ha), List.getElem_idxOf]

lemma idxOf_getD (as : List ℤ) (has : as.Nodup) {m : ℕ} (hm : m < as.length) :
    as.idxOf (as.getD m 0) = m := by
  rw [List.getD_eq_getElem _ _ hm]; exact has.idxOf_getElem m hm

lemma sigma_idxOf (as : List ℤ) (has : as.Nodup) (ι : List ℤ) (hι : ι.Perm (idxL as.length))
    {a : ℤ} (ha : a ∈ as) : (valsOf as ι).idxOf a = ι.idxOf (as.idxOf a : ℤ) := by
  unfold valsOf
  apply idxOf_map_eq
  intro x hx
  have hx' := mem_idxL.mp (hι.mem_iff.mp hx)
  have hlt : x.toNat < as.length := by omega
  constructor
  · intro e
    have := idxOf_getD as has hlt
    rw [e] at this; omega
  · intro e
    subst e
    simp only [Int.toNat_natCast]; exact getD_idxOf as ha

lemma rho_range {L : ℕ} (hL : 0 < L) {ρ : List ℤ} (hρ : ρ.Perm (idxL L)) (t : ℕ) :
    0 ≤ ρ.getD t 0 ∧ ρ.getD t 0 < L := by
  by_cases ht : t < ρ.length
  · rw [List.getD_eq_getElem _ _ ht]
    exact mem_idxL.mp (hρ.mem_iff.mp (List.getElem_mem ht))
  · rw [List.getD_eq_default _ _ (by omega)]; omega

/-- The host's part index list. -/
noncomputable def xiL (as ι ρ : List ℤ) (L i : ℕ) : List ℤ :=
  (asoL as).filter fun i0 => decide (ρ.getD (ι.idxOf ((i0.toNat : ℕ) : ℤ) % L) 0 = (i : ℤ))

lemma asoL_mem (as : List ℤ) {i0 : ℤ} (h : i0 ∈ asoL as) : 0 ≤ i0 ∧ i0 < as.length := by
  unfold asoL at h
  simp only [List.mem_map, Finset.mem_sort, List.mem_toFinset] at h
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨by positivity, by exact_mod_cast List.idxOf_lt_length_of_mem ha⟩

lemma asoL_length (as : List ℤ) (has : as.Nodup) : (asoL as).length = as.length := by
  unfold asoL; rw [List.length_map, Finset.length_sort, List.toFinset_card_of_nodup has]

lemma xiL_mem (as ι ρ : List ℤ) (L i : ℕ) {i0 : ℤ} (h : i0 ∈ xiL as ι ρ L i) :
    0 ≤ i0 ∧ i0 < as.length := asoL_mem as (List.mem_filter.mp h).1

lemma xiL_length_le (as ι ρ : List ℤ) (has : as.Nodup) (L i : ℕ) :
    (xiL as ι ρ L i).length ≤ as.length := by
  unfold xiL; rw [← asoL_length as has]; exact List.length_filter_le _ _

lemma parts_eq (as : List ℤ) (has : as.Nodup) (L : ℕ) (hL : 0 < L) (ι ρ : List ℤ)
    (hι : ι.Perm (idxL as.length)) (hρ : ρ.Perm (idxL L)) (i : Fin L) :
    valsOf as (xiL as ι ρ L i) =
      (part (fun a : as.toFinset => labelOf L hL (valsOf as ι) ρ a.1) i).sort (· ≤ ·) := by
  set sorted := as.toFinset.sort (· ≤ ·) with hs
  have key : ∀ a ∈ sorted, (decide (ρ.getD (ι.idxOf (((as.idxOf a : ℤ).toNat : ℕ) : ℤ) % L) 0
      = (i : ℤ)) = true ↔ labelOf L hL (valsOf as ι) ρ a = i) := by
    intro a ha
    have ha' : a ∈ as := by simpa [hs] using ha
    simp only [Int.toNat_natCast, decide_eq_true_eq, labelOf, Fin.ext_iff]
    rw [sigma_idxOf as has ι hι ha']
    have hr := rho_range hL hρ ((ι.idxOf (as.idxOf a : ℤ)) % L)
    have hi := i.isLt
    constructor
    · intro e; rw [e]; simp only [Int.toNat_natCast]; exact Nat.mod_eq_of_lt hi
    · intro e
      rw [Nat.mod_eq_of_lt (by omega)] at e
      omega
  have h1 : valsOf as (xiL as ι ρ L i) = sorted.filter fun a =>
      decide (labelOf L hL (valsOf as ι) ρ a = i) := by
    unfold valsOf xiL asoL
    rw [← hs, List.filter_map, List.map_map]
    rw [List.filter_congr (q := fun a => decide (labelOf L hL (valsOf as ι) ρ a = i))
      (fun a ha => by
        simp only [Function.comp_apply]
        exact Bool.eq_iff_iff.mpr ((key a ha).trans decide_eq_true_iff.symm))]
    conv_rhs => rw [← List.map_id (List.filter _ sorted)]
    apply List.map_congr_left
    intro a ha
    have ha' : a ∈ as := by
      have := (List.mem_filter.mp ha).1; simpa [hs] using this
    simp only [Function.comp_apply, Int.toNat_natCast, id]
    exact getD_idxOf as ha'
  rw [h1]
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · exact (Finset.pairwise_sort _ _).filter _
  · exact Finset.pairwise_sort _ _
  · apply (List.perm_ext_iff_of_nodup ((Finset.sort_nodup _ _).filter _)
      (Finset.sort_nodup _ _)).mpr
    intro a
    simp only [List.mem_filter, Finset.mem_sort, part, Finset.mem_image, Finset.mem_filter,
      Finset.mem_attach, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨ha, e⟩; exact ⟨⟨a, ha⟩, e, rfl⟩
    · rintro ⟨⟨b, hb⟩, e, rfl⟩; exact ⟨hb, e⟩

lemma part_sub {A : Finset ℤ} {L : ℕ} (π : A → Fin L) (i : Fin L) : part π i ⊆ A := by
  intro a ha
  simp only [part, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and] at ha
  obtain ⟨⟨b, hb⟩, -, rfl⟩ := ha; exact hb

end RS3_PR8

set_option autoImplicit false

namespace RS3_PR8

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RS3_RR RecoveryStorage3SUM.PR
open RecoveryStorage3SUM.Variant (lg theta fySteps sampleR labelOf vecS primesIn primeS
  attemptS retry seqOpt blocksS fnOrder gMap fnPr prepSampler Stored WFStored swapL rootP iroot)

/-! ## Lists -/

lemma take_succ_fm {α β : Type} (l : List α) (f : α → List β) (i : ℕ) (hi : i < l.length) :
    (l.take (i + 1)).flatMap f = (l.take i).flatMap f ++ f l[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.flatMap_append]
  simp

lemma take_succ_map {α β : Type} (l : List α) (f : α → β) (i : ℕ) (hi : i < l.length) :
    (l.take (i + 1)).map f = (l.take i).map f ++ [f l[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append]
  simp

lemma len_take_fm {α β : Type} (l : List α) (f : α → List β) (i : ℕ) (hi : i < l.length) :
    ((l.take i).flatMap f).length + (f l[i]).length ≤ (l.flatMap f).length := by
  have h1 := take_succ_fm l f i hi
  have h2 : ((l.take (i + 1)).flatMap f).length ≤ (l.flatMap f).length := by
    conv_rhs => rw [← List.take_append_drop (i + 1) l]
    rw [List.flatMap_append, List.length_append]; omega
  rw [h1, List.length_append] at h2; exact h2

lemma finRange_get {n : ℕ} (k : ℕ) (hk : k < (List.finRange n).length) :
    (List.finRange n)[k] = ⟨k, by simpa using hk⟩ := Fin.ext (by simp)

/-! ## Size bounds -/

lemma lg_le (n : ℕ) : lg n ≤ n + 2 := by
  unfold lg
  have h1 := Nat.pow_log_le_self 2 (show n + 2 ≠ 0 by omega)
  have h2 := Nat.lt_two_pow_self (n := Nat.log 2 (n + 2))
  omega

lemma iroot_le (x v n : ℕ) (hv : 1 ≤ v) (hx : x ≤ n ^ v) : iroot x v ≤ n := by
  unfold iroot
  have hs : (Nat.findGreatest (fun r => r ^ v ≤ x) x) ^ v ≤ x :=
    Nat.findGreatest_spec (P := fun r => r ^ v ≤ x) (Nat.zero_le x) (by show 0 ^ v ≤ x; rw [Nat.zero_pow (by omega)]; exact Nat.zero_le _)
  by_contra h
  have : n ^ v < (Nat.findGreatest (fun r => r ^ v ≤ x) x) ^ v :=
    Nat.pow_lt_pow_left (by omega) (by omega)
  omega

lemma sizes (cfg : VCfg) (n : ℕ) (hn : 1 ≤ n) (hc : 0 < cfg.c) (hac : 2 * cfg.a ≤ cfg.c) :
    cfg.J n * cfg.K n * cfg.L n ≤ bigI cfg n ∧ cfg.J n * cfg.K n * n ≤ bigI cfg n ∧
      n ≤ bigI cfg n ∧ cfg.J n ≤ bigI cfg n ∧ cfg.L n ≤ bigI cfg n ∧ cfg.K n ≤ bigI cfg n := by
  set m := n + 2 with hm
  set M := cfg.cJ + cfg.cK + cfg.cA + 12 with hM
  have hlg := lg_le n
  have hJ : cfg.J n ≤ M * m := by
    unfold RecoveryStorage3SUM.Variant.Cfg.J; exact Nat.mul_le_mul (by omega) hlg
  have hK : cfg.K n ≤ M * m := by
    unfold RecoveryStorage3SUM.Variant.Cfg.K; exact Nat.mul_le_mul (by omega) hlg
  have hr : rootP n (cfg.c - 2 * cfg.a) (2 * cfg.c) ≤ n := by
    unfold rootP
    exact iroot_le _ _ _ (by omega) (Nat.pow_le_pow_right hn (by omega))
  have hL : cfg.L n ≤ 6 * m ^ 3 := by
    unfold RecoveryStorage3SUM.Variant.Cfg.L RecoveryStorage3SUM.Variant.Cfg.tau
    have h1 : max 1 (rootP n (cfg.c - 2 * cfg.a) (2 * cfg.c)) ≤ m := by omega
    have h2 : lg n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hlg 2
    have h3 := Nat.mul_le_mul h1 h2
    have : m * m ^ 2 = m ^ 3 := by ring
    omega
  have hm1 : 1 ≤ m := by omega
  have hM1 : 12 ≤ M := by omega
  have hbig : bigI cfg n = M ^ 4 * m ^ 10 := rfl
  have hp1 : m ^ 5 ≤ m ^ 10 := Nat.pow_le_pow_right hm1 (by omega)
  have hp2 : m ^ 3 ≤ m ^ 10 := Nat.pow_le_pow_right hm1 (by omega)
  have hp3 : m ≤ m ^ 10 := by
    calc m = m ^ 1 := (pow_one m).symm
      _ ≤ m ^ 10 := Nat.pow_le_pow_right hm1 (by omega)
  have hq1 : M * M * 6 ≤ M ^ 4 := by
    have : 6 ≤ M * M := by nlinarith
    calc M * M * 6 ≤ M * M * (M * M) := Nat.mul_le_mul_left _ this
      _ = M ^ 4 := by ring
  have hq2 : M * M ≤ M ^ 4 := by
    calc M * M = M ^ 2 := by ring
      _ ≤ M ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have hq3 : M ≤ M ^ 4 := by
    calc M = M ^ 1 := (pow_one M).symm
      _ ≤ M ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have hq4 : 1 ≤ M ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hq5 : 6 ≤ M ^ 4 := by
    calc 6 ≤ M := by omega
      _ ≤ M ^ 4 := hq3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc cfg.J n * cfg.K n * cfg.L n ≤ (M * m) * (M * m) * (6 * m ^ 3) :=
          Nat.mul_le_mul (Nat.mul_le_mul hJ hK) hL
      _ = (M * M * 6) * m ^ 5 := by ring
      _ ≤ M ^ 4 * m ^ 10 := Nat.mul_le_mul hq1 hp1
      _ = bigI cfg n := hbig.symm
  · calc cfg.J n * cfg.K n * n ≤ (M * m) * (M * m) * m := Nat.mul_le_mul (Nat.mul_le_mul hJ hK) (by omega)
      _ = (M * M) * m ^ 3 := by ring
      _ ≤ M ^ 4 * m ^ 10 := Nat.mul_le_mul hq2 hp2
      _ = bigI cfg n := hbig.symm
  · calc n ≤ 1 * m := by omega
      _ ≤ M ^ 4 * m ^ 10 := Nat.mul_le_mul hq4 hp3
      _ = bigI cfg n := hbig.symm
  · calc cfg.J n ≤ M * m := hJ
      _ ≤ M ^ 4 * m ^ 10 := Nat.mul_le_mul hq3 hp3
      _ = bigI cfg n := hbig.symm
  · calc cfg.L n ≤ 6 * m ^ 3 := hL
      _ ≤ M ^ 4 * m ^ 10 := Nat.mul_le_mul hq5 hp2
      _ = bigI cfg n := hbig.symm
  · calc cfg.K n ≤ M * m := hK
      _ ≤ M ^ 4 * m ^ 10 := Nat.mul_le_mul hq3 hp3
      _ = bigI cfg n := hbig.symm

end RS3_PR8

set_option autoImplicit false

namespace RS3_PR8

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RS3_RR RecoveryStorage3SUM.PR

variable {w : ℕ} {E : Env}


lemma iv_eq_nv {x : ℤ} {m : ℕ} (h : x = m) : iv w x = nv w m := by rw [h]

lemma v_nv {A : St w} {x : Fin NV} {k : ℕ} (h : (A.v x).toInt = k) : A.v x = nv w k := by
  rw [← iv_toInt (A.v x), h]

lemma idxL_eq (n : ℕ) : idxL n = (List.range n).map (fun i : ℕ => (i : ℤ)) := by
  unfold idxL
  first
  | rfl
  | (simp only []; induction List.range n with
      | nil => rfl
      | cons a l ih => simp [List.flatMap_cons, ih])
  | (simp; induction List.range n with
      | nil => rfl
      | cons a l ih => simp [List.flatMap_cons, ih])

lemma idxL_nodup (n : ℕ) : (idxL n).Nodup := by
  rw [idxL_eq]; exact List.Nodup.map (fun a b h => by exact_mod_cast h) List.nodup_range

lemma idxL_length (n : ℕ) : (idxL n).length = n := by simp [idxL]

/-! ## POS: inverse of an index shuffle slice -/

def posBody : HS := .seq (.add 27 26 25) (.seq (.aget 28 8 27) (.aset 11 28 25))

def posB : HS := .seq (.mul 26 19 7) (.seq (.add 26 26 20) (.seq (.mul 26 26 0)
  (forLoop 25 0 23 22 posBody)))

theorem posB_runs (A : St w) (c j k K n : ℕ) (ι : List ℤ)
    (h19 : A.v 19 = nv w j) (h20 : A.v 20 = nv w k) (h7 : A.v 7 = nv w K) (h0 : A.v 0 = nv w n)
    (hsig : ∀ t < n, A.a 8 ((j * K + k) * n + t) = iv w (ι.getD t 0))
    (hι : ι.Perm (idxL n)) (hW : Win w ((j * K + k) * n + n)) :
    Runs E posB A c (70 * n + 20) (fun B d => d = c ∧ B.e = A.e ∧
      VFr A B [22, 23, 25, 26, 27, 28] ∧ AFr A B [11] ∧ B.v 22 = 1 ∧
      ∀ m < n, B.a 11 m = nv w (ι.idxOf (m : ℤ))) := by
  set base := (j * K + k) * n with hbase
  have hlt : ∀ q ≤ base + n, (q : ℤ) < 2 ^ (w - 1) := fun q hq => win_lt (hW.mono hq)
  have hnd : ι.Nodup := hι.nodup_iff.mpr (idxL_nodup n)
  have hlen : ι.length = n := by rw [hι.length_eq, idxL_length]
  have hmem : ∀ t < n, 0 ≤ ι.getD t 0 ∧ ι.getD t 0 < n := by
    intro t ht
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact mem_idxL.mp (hι.mem_iff.mp (List.getElem_mem _))
  let Inv : ℕ → St w → ℕ → Prop := fun q B d => d = c ∧ B.e = A.e ∧
    VFr A B [22, 23, 25, 26, 27, 28] ∧ AFr A B [11] ∧ B.v 26 = nv w base ∧
    ∀ t < q, B.a 11 (ι.getD t 0).toNat = nv w t
  set A1 := ((A.setv 26 (A.v 19 * A.v 7)).setv 26 ((A.setv 26 (A.v 19 * A.v 7)).v 26 +
    (A.setv 26 (A.v 19 * A.v 7)).v 20)) with hA1
  have hA1v : ∀ x : Fin NV, x ≠ 26 → A1.v x = A.v x := by intro x hx; simp [hA1, hx]
  set A2 := A1.setv 26 (A1.v 26 * A1.v 0) with hA2
  have hA2v26 : A2.v 26 = nv w base := by
    simp only [hA2, hA1, St.setv_v, if_true, Fin.isValue, Fin.reduceEq, if_false, h19, h7, h20,
      h0, nv_mul, nv_add, hbase]
  have H := forLoopV_runs (E := E) 25 0 23 22 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) posBody n (fun _ => 61) (hlt n (by omega)) Inv ?_ ?_ A2 c
    ⟨rfl, rfl, by
      intro x hx
      have : x ≠ 26 := by rintro rfl; exact hx (by decide)
      simp [hA2, hA1, this], fun _ _ => rfl, hA2v26, fun t ht => absurd ht (by omega)⟩
    (by rw [show A2.v 0 = A.v 0 by simp [hA2, hA1v 0 (by decide)], h0, nv_toInt (hlt n (by omega))])
  · refine Runs.bind' (r_mul 26 19 7 A c) (Runs.bind' (r_add 26 26 20 _ c)
      (Runs.bind' (r_mul 26 26 0 _ c) (H.mono le_rfl ?_) le_rfl) le_rfl) ?_
    · rintro B d ⟨⟨hd, he, hv, ha, -, hp⟩, -, h22⟩
      refine ⟨hd, he, hv, ha, h22, fun m hm => ?_⟩
      have hm' : (m : ℤ) ∈ ι := hι.mem_iff.mpr (mem_idxL.mpr ⟨by positivity, by exact_mod_cast hm⟩)
      have hi := List.idxOf_lt_length_of_mem hm'
      have := hp (ι.idxOf (m : ℤ)) (by omega)
      rwa [List.getD_eq_getElem _ _ hi, List.getElem_idxOf, Int.toNat_natCast] at this
    · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
  · rintro q B d x u hx ⟨hd, he, hv, ha, h26, hp⟩
    refine ⟨hd, he, hv.setv x (by rcases hx with rfl | rfl | rfl <;> decide) u, ha.setv x u, ?_, hp⟩
    rcases hx with rfl | rfl | rfl <;> simpa using h26
  · intro q hq B d ⟨hd, he, hv, ha, h26, hp⟩ hi hone hn
    have h25 : B.v 25 = nv w q := v_nv hi
    obtain ⟨hx0, hxn⟩ := hmem q hq
    set m := (ι.getD q 0).toNat with hm
    have hxm : ι.getD q 0 = (m : ℤ) := by omega
    refine Runs.bind' (r_add 27 26 25 B d) (Runs.bind' (r_aget 28 8 27 _ d (k := base + q)
      (by (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]); rw [h26, h25, nv_add]) (hlt _ (by omega)) (hW.mono (by omega)))
      (Runs.last (r_aset 11 28 25 _ d (k := m) (by (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]); rw [ha 8 (by decide), hsig q hq, hxm])
        (hlt _ (by omega)) (hW.mono (by omega))) ?_) le_rfl) (by norm_num)
    have hva : ∀ y : Fin NV, y ∈ ([25, 0, 22] : List (Fin NV)) →
        ((((B.setv 27 (B.v 26 + B.v 25)).setv 28 ((B.setv 27 (B.v 26 + B.v 25)).a 8 (base + q))).seta
          11 m (((B.setv 27 (B.v 26 + B.v 25)).setv 28
            ((B.setv 27 (B.v 26 + B.v 25)).a 8 (base + q))).v 25)).v y = B.v y) := by
      intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false])
    refine ⟨⟨hd, he, ?_, ?_, ?_, ?_⟩, hva 25 (by simp), hva 0 (by simp), hva 22 (by simp)⟩
    · exact ((hv.setv 27 (by decide) _).setv 28 (by decide) _).seta _ _ _
    · exact ((ha.setv _ _).setv _ _).seta 11 (by decide) _ _
    · (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]); exact h26
    · intro t ht
      (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false])
      by_cases htq : t = q
      · subst htq; rw [if_pos (by rw [hm])]; exact h25
      · have hne : (ι.getD t 0).toNat ≠ m := by
          intro e
          have ht' : t < n := by omega
          obtain ⟨h1, -⟩ := hmem t ht'
          rw [List.getD_eq_getElem _ _ (by omega)] at h1 e
          rw [hm, List.getD_eq_getElem _ _ (by omega)] at e
          have e2 : ι[t] = ι[q] := by
            rw [List.getD_eq_getElem _ _ (by omega)] at hx0
            omega
          exact htq ((hnd.getElem_inj_iff).mp e2)
        rw [if_neg hne]; exact hp t (by omega)

/-! ## XI: the part as original indices in increasing value order -/

lemma bTrue_neg (hw : 1 ≤ w) : (bTrue w).toInt < 0 := by
  unfold bTrue
  have h1 : (2 : ℤ) ≤ 2 ^ w := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) hw
  rw [toInt_iv (by omega) (by omega)]; norm_num

lemma bFalse_nn : ¬ (bFalse w).toInt < 0 := by unfold bFalse; simp

lemma iv_inj {x y : ℤ} (hx0 : 0 ≤ x) (hx : x < 2 ^ (w - 1)) (hy0 : 0 ≤ y) (hy : y < 2 ^ (w - 1))
    (h : iv w x = iv w y) : x = y := by
  have := congrArg BitVec.toInt h
  rwa [toInt_iv_nat hx0 hx, toInt_iv_nat hy0 hy] at this

lemma nmem_ne {x y : Fin NV} {S : List (Fin NV)} (hy : y ∈ S) (hx : x ∉ S) : x ≠ y := by
  rintro rfl; exact hx hy

lemma one_nv : (1 : BitVec w) = nv w 1 := by simp [nv, iv]

/-- The host's part filter with an abstract position map. -/
noncomputable def xiP (as ρ : List ℤ) (pos : ℕ → ℕ) (L i : ℕ) : List ℤ :=
  (asoL as).filter fun i0 => decide (ρ.getD (pos i0.toNat % L) 0 = (i : ℤ))

lemma xiP_take_succ (l ρ : List ℤ) (pos : ℕ → ℕ) (L i q : ℕ) (hq : q < l.length) :
    (l.take (q + 1)).filter (fun i0 => decide (ρ.getD (pos i0.toNat % L) 0 = (i : ℤ))) =
      (l.take q).filter (fun i0 => decide (ρ.getD (pos i0.toNat % L) 0 = (i : ℤ))) ++
        (if ρ.getD (pos (l.getD q 0).toNat % L) 0 = (i : ℤ) then [l.getD q 0] else []) := by
  rw [List.take_succ, List.getElem?_eq_getElem hq, List.filter_append, List.getD_eq_getElem _ _ hq]
  simp only [Option.toList_some, List.filter_cons, List.filter_nil]
  split_ifs <;> simp_all

def xiBody : HS := .seq (.aget 27 3 25) (.seq (.aget 28 11 27) (.seq (.umod 28 28 4)
  (.seq (.add 28 26 28) (.seq (.aget 29 9 28) (.seq (eqS 29 21 30 31 32)
    (.ite 30 (.seq (.aset 10 18 27) (.add 18 18 22)) .skip))))))

def xiB : HS := .seq (.mul 26 19 7) (.seq (.add 26 26 20) (.seq (.mul 26 26 4) (.seq (.setc 18 0)
  (forLoop 25 0 23 22 xiBody))))

def SX : List (Fin NV) := [18, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32]

theorem xiB_runs (A : St w) (c j k i K L n : ℕ) (as ρ : List ℤ) (pos : ℕ → ℕ)
    (has : as.Nodup) (hn : as.length = n)
    (h19 : A.v 19 = nv w j) (h20 : A.v 20 = nv w k) (h21 : A.v 21 = nv w i) (h7 : A.v 7 = nv w K)
    (h4 : A.v 4 = nv w L) (h0 : A.v 0 = nv w n)
    (haso : ∀ u < n, A.a 3 u = iv w ((asoL as).getD u 0))
    (hpos : ∀ m < n, A.a 11 m = nv w (pos m)) (hposl : ∀ m < n, pos m < n)
    (hrho : ∀ t < L, A.a 9 ((j * K + k) * L + t) = iv w (ρ.getD t 0))
    (hρ : ∀ t, 0 ≤ ρ.getD t 0 ∧ ρ.getD t 0 < L) (hiL : i < L)
    (hW : Win w ((j * K + k) * L + L)) (hWn : Win w n) :
    Runs E xiB A c (200 * n + 20) (fun B d => d = c ∧ B.e = A.e ∧ VFr A B SX ∧ AFr A B [10] ∧
      B.v 22 = 1 ∧ B.v 18 = nv w (xiP as ρ pos L i).length ∧
      ∀ v < (xiP as ρ pos L i).length, B.a 10 v = iv w ((xiP as ρ pos L i).getD v 0)) := by
  set rb := (j * K + k) * L with hrb
  have hlt : ∀ q ≤ rb + L, (q : ℤ) < 2 ^ (w - 1) := fun q hq => win_lt (hW.mono hq)
  have hltn : ∀ q ≤ n, (q : ℤ) < 2 ^ (w - 1) := fun q hq => win_lt (hWn.mono hq)
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · exfalso; subst h; unfold Win at hWn; simp only [Nat.zero_sub, pow_zero] at hWn; omega
    · exact h
  have halen : (asoL as).length = n := by rw [asoL_length as has, hn]
  set P : ℤ → Bool := fun i0 => decide (ρ.getD (pos i0.toNat % L) 0 = (i : ℤ)) with hP
  let xs : ℕ → List ℤ := fun q => ((asoL as).take q).filter P
  have hxs_le : ∀ q, (xs q).length ≤ q := fun q =>
    (List.length_filter_le _ _).trans (by simp)
  let Inv : ℕ → St w → ℕ → Prop := fun q B d => d = c ∧ B.e = A.e ∧ VFr A B SX ∧
    AFr A B [10] ∧ B.v 26 = nv w rb ∧ B.v 18 = nv w (xs q).length ∧
    ∀ v < (xs q).length, B.a 10 v = iv w ((xs q).getD v 0)
  set A2 := (((A.setv 26 (A.v 19 * A.v 7)).setv 26 ((A.setv 26 (A.v 19 * A.v 7)).v 26 +
    (A.setv 26 (A.v 19 * A.v 7)).v 20)).setv 26
      (((A.setv 26 (A.v 19 * A.v 7)).setv 26 ((A.setv 26 (A.v 19 * A.v 7)).v 26 +
        (A.setv 26 (A.v 19 * A.v 7)).v 20)).v 26 * A.v 4)).setv 18 (BitVec.ofInt w 0) with hA2
  have hA2v : ∀ x : Fin NV, x ≠ 26 → x ≠ 18 → A2.v x = A.v x := by
    intro x h1 h2; simp [hA2, h1, h2]
  have H := forLoopV_runs (E := E) 25 0 23 22 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) xiBody n (fun _ => 168) (hltn n le_rfl) Inv ?_ ?_ A2 c
    ⟨rfl, rfl, by
      intro x hx
      exact hA2v x (by rintro rfl; exact hx (by decide)) (by rintro rfl; exact hx (by decide)),
      fun _ _ => rfl, by
        simp only [hA2, St.setv_v, if_true, Fin.isValue, Fin.reduceEq, if_false, h19, h7, h20,
          h4, nv_mul, nv_add, hrb],
      by simp [hA2, xs], fun v hv => by simp [xs] at hv⟩
    (by rw [hA2v 0 (by decide) (by decide), h0, nv_toInt (hltn n le_rfl)])
  · refine Runs.bind' (r_mul 26 19 7 A c) (Runs.bind' (r_add 26 26 20 _ c)
      (Runs.bind' (r_mul 26 26 4 _ c) (Runs.bind' (r_setc 18 0 _ c) (H.mono le_rfl ?_) le_rfl)
        le_rfl) le_rfl) ?_
    · rintro B d ⟨⟨hd, he, hv, ha, -, h18, hx⟩, -, h22⟩
      have e : xs n = xiP as ρ pos L i := by
        simp only [xs, xiP, hP]; rw [List.take_of_length_le (by omega)]
      rw [e] at h18 hx
      exact ⟨hd, he, hv, ha, h22, h18, hx⟩
    · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, cC_0]; omega
  · rintro q B d x u hx ⟨hd, he, hv, ha, h26, h18, hp⟩
    have h1 : x ≠ 26 := by rcases hx with rfl | rfl | rfl <;> decide
    have h2 : x ≠ 18 := by rcases hx with rfl | rfl | rfl <;> decide
    refine ⟨hd, he, hv.setv x (by rcases hx with rfl | rfl | rfl <;> decide) u, ha.setv x u, ?_, ?_,
      hp⟩
    · simp [h1.symm, h26]
    · simp [h2.symm, h18]
  · intro q hq B d ⟨hd, he, hv, ha, h26, h18, hp⟩ hi hone hn'
    have h25 : B.v 25 = nv w q := v_nv hi
    have hB : ∀ x : Fin NV, x ∉ SX → B.v x = A.v x := hv
    have hB21 : B.v 21 = nv w i := by rw [hB 21 (by decide), h21]
    have hB4 : B.v 4 = nv w L := by rw [hB 4 (by decide), h4]
    have hBa3 : B.a 3 = A.a 3 := ha 3 (by decide)
    have hBa11 : B.a 11 = A.a 11 := ha 11 (by decide)
    have hBa9 : B.a 9 = A.a 9 := ha 9 (by decide)
    have hB22 : B.v 22 = 1 := hone
    set i0 := (asoL as).getD q 0 with hi0
    have hi0r : 0 ≤ i0 ∧ i0 < n := by
      rw [hi0, List.getD_eq_getElem _ _ (by omega)]; exact asoL_mem as (List.getElem_mem _) |>.imp
        id (by rw [hn]; exact id)
    set m0 := i0.toNat with hm0d
    have hm0 : i0 = (m0 : ℤ) := by omega
    have hm0n : m0 < n := by omega
    have hpm : pos m0 < n := hposl m0 hm0n
    have hL0 : 0 < L := by omega
    set tm := pos m0 % L with htmd
    have htm : tm < L := Nat.mod_lt _ hL0
    set r := ρ.getD tm 0 with hrd
    obtain ⟨hr0, hrL⟩ := hρ tm
    have hxs1 : xs (q + 1) = xs q ++ (if P i0 then [i0] else []) := by
      simp only [xs, hP]
      rw [xiP_take_succ (asoL as) ρ pos L i q (by omega)]
      simp [hi0, hm0d, htmd, hrd]
    have hxq : (xs q).length ≤ q := hxs_le q
    have htail : ∀ (B5 : St w), VFr B B5 [27, 28, 29] → B5.a = B.a → B5.e = B.e →
        B5.v 29 = iv w r → B5.v 27 = iv w i0 →
        Runs E (.seq (eqS 29 21 30 31 32) (.ite 30 (.seq (.aset 10 18 27) (.add 18 18 22)) .skip))
          B5 d 76 (fun B' d' => Inv (q + 1) B' d' ∧ B'.v 25 = B.v 25 ∧ B'.v 0 = B.v 0 ∧
            B'.v 22 = B.v 22) := by
      intro B5 hv5 ha5 he5 h29 h27
      refine Runs.seq' (k2 := 36) (eqS_runs (E := E) 29 21 30 31 32 (by decide) B5 d)
        (fun B6 d6 h6 => ?_) (by norm_num)
      obtain ⟨h30, hz, ha6, he6, hd6⟩ := h6
      subst d6
      have hz' : ∀ x : Fin NV, x ∉ SX → B6.v x = B.v x := by
        intro x hx
        rw [hz x (nmem_ne (by decide) hx) (nmem_ne (by decide) hx) (nmem_ne (by decide) hx)]
        exact hv5 x (fun h => hx (by revert h; decide +revert))
      have h6_18 : B6.v 18 = nv w (xs q).length := by
        rw [hz 18 (by decide) (by decide) (by decide), hv5 18 (by decide), h18]
      have h6_22 : B6.v 22 = 1 := by
        rw [hz 22 (by decide) (by decide) (by decide), hv5 22 (by decide), hB22]
      have h6_26 : B6.v 26 = nv w rb := by
        rw [hz 26 (by decide) (by decide) (by decide), hv5 26 (by decide), h26]
      have h6_27 : B6.v 27 = iv w i0 := by rw [hz 27 (by decide) (by decide) (by decide), h27]
      have h6p : ∀ x : Fin NV, x = 25 ∨ x = 0 ∨ x = 22 → B6.v x = B.v x := by
        rintro x (rfl | rfl | rfl) <;>
          rw [hz _ (by decide) (by decide) (by decide), hv5 _ (by decide)]
      have heq : B5.v 29 = B5.v 21 ↔ P i0 = true := by
        rw [h29, hv5 21 (by decide), hB21]
        simp only [hP, decide_eq_true_eq, ← hm0d, ← htmd, ← hrd]
        constructor
        · intro e; exact iv_inj hr0 (hlt _ (by omega) |> lt_of_le_of_lt (by exact_mod_cast hrL.le))
            (by positivity) (hlt i (by omega)) e
        · intro e; rw [e]
      have hVF : VFr A B6 SX := by
        intro x hx; rw [hz' x hx]; exact hv x hx
      have hAF : AFr A B6 [10] := by intro t ht; rw [ha6, ha5]; exact ha t ht
      by_cases hc : P i0 = true
      · have hneg : (B6.v 30).toInt < 0 := by rw [h30, if_pos (heq.mpr hc)]; exact bTrue_neg hw1
        refine (Runs.iteT' hneg (Runs.bind' (r_aset 10 18 27 B6 d (k := (xs q).length) h6_18
          (hltn _ (by omega)) (hWn.mono (by omega))) (Runs.last (r_add 18 18 22 _ d) ?_) le_rfl)).mono
          (by norm_num) (fun _ _ h => h)
        refine ⟨⟨hd, by (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]); rw [he6, he5, he], (hVF.seta _ _ _).setv 18 (by decide) _,
          hAF.seta 10 (by decide) _ _, by (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]); exact h6_26, ?_, ?_⟩, ?_, ?_, ?_⟩
        · rw [hxs1, if_pos hc]; (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]); rw [h6_18, h6_22, one_nv, nv_add]; simp
        · rw [hxs1, if_pos hc]
          intro v hv'
          simp only [List.length_append, List.length_singleton] at hv'
          (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false])
          by_cases hvl : v = (xs q).length
          · rw [if_pos hvl, h6_27, hvl, List.getD_append_right _ _ _ _ le_rfl]; simp
          · rw [if_neg hvl, List.getD_append _ _ _ _ (by omega), ha6, ha5]
            exact hp v (by omega)
        · (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]); exact h6p 25 (by simp)
        · (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]); exact h6p 0 (by simp)
        · (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]); exact h6p 22 (by simp)
      · have hnn : ¬ (B6.v 30).toInt < 0 := by
          rw [h30, if_neg (fun h => hc (heq.mp h))]; exact bFalse_nn
        refine (Runs.iteF' hnn (Runs.done ?_)).mono (by norm_num) (fun _ _ h => h)
        have hx1 : xs (q + 1) = xs q := by rw [hxs1, if_neg hc, List.append_nil]
        refine ⟨⟨hd, by rw [he6, he5, he], hVF, hAF, h6_26, by rw [hx1]; exact h6_18,
          fun v hv' => ?_⟩, h6p 25 (by simp), h6p 0 (by simp), h6p 22 (by simp)⟩
        rw [hx1] at hv' ⊢
        rw [ha6, ha5]; exact hp v hv'
    refine Runs.bind' (r_aget 27 3 25 B d (k := q) h25 (hltn q (by omega)) (hWn.mono (by omega)))
      (Runs.bind' (r_aget 28 11 27 _ d (k := m0) (by (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]); rw [hBa3, haso q hq, ← hi0, hm0])
        (hltn _ (by omega)) (hWn.mono (by omega)))
      (Runs.bind' (r_umod 28 28 4 _ d) (Runs.bind' (r_add 28 26 28 _ d)
      (Runs.bind' (r_aget 29 9 28 _ d (k := rb + tm) (by
          (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]); rw [h26, hBa11, hpos m0 hm0n, hB4, nv_umod (hltn _ (by omega)) (hlt L (by omega)),
            nv_add]) (hlt _ (by omega)) (hW.mono (by omega)))
        (htail _ ?_ (by (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false])) (by (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false])) ?_ ?_) le_rfl) le_rfl) le_rfl) le_rfl) (by norm_num)
    · intro x hx
      have h27 : x ≠ 27 := nmem_ne (by decide) hx
      have h28 : x ≠ 28 := nmem_ne (by decide) hx
      have h29 : x ≠ 29 := nmem_ne (by decide) hx
      (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]); simp [h27, h28, h29]
    · (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]); rw [hBa9, hrho tm htm]
    · (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]); rw [hBa3, haso q hq, ← hi0]

end RS3_PR8

set_option autoImplicit false

namespace RS3_PR8

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RS3_RR RecoveryStorage3SUM.PR

variable {w : ℕ} {E : Env}

/-! ## Writing a part: its length, then its values -/

def wrBody : HS := .seq (.aget 27 10 25) (.seq (.aget 28 0 27) (.seq (.eset 14 28) (.add 14 14 22)))

def wrB : HS := .seq (.eset 14 18) (.seq (.add 14 14 22) (forLoop 25 18 23 22 wrBody))

theorem wrB_runs (A : St w) (c wp n : ℕ) (as xi : List ℤ)
    (h14 : A.v 14 = nv w wp) (h18 : A.v 18 = nv w xi.length) (h22 : A.v 22 = 1)
    (hxi : ∀ v < xi.length, A.a 10 v = iv w (xi.getD v 0)) (hxr : ∀ x ∈ xi, 0 ≤ x ∧ x < n)
    (has : ∀ m < n, A.a 0 m = iv w (as.getD m 0)) (hWn : Win w n) (hlen : xi.length ≤ n)
    (hwp : ((wp + 1 + xi.length : ℕ) : ℤ) < 2 ^ (w - 1)) :
    Runs E wrB A c (70 * n + 20) (fun B d => d = c ∧ VFr A B [14, 22, 23, 25, 27, 28] ∧
      B.a = A.a ∧ B.v 22 = 1 ∧ B.v 14 = nv w (wp + 1 + xi.length) ∧
      EL B wp ((xi.length : ℤ) :: valsOf as xi) ∧
      ∀ q, (q < wp ∨ wp + 1 + xi.length ≤ q) → B.e q = A.e q) := by
  set m := xi.length with hm
  have hltn : ∀ q ≤ n, (q : ℤ) < 2 ^ (w - 1) := fun q hq => win_lt (hWn.mono hq)
  have hltw : ∀ q ≤ wp + 1 + m, (q : ℤ) < 2 ^ (w - 1) := fun q hq =>
    lt_of_le_of_lt (by exact_mod_cast hq) hwp
  let Inv : ℕ → St w → ℕ → Prop := fun v B d => d = c ∧ VFr A B [14, 22, 23, 25, 27, 28] ∧
    B.a = A.a ∧ B.v 14 = nv w (wp + 1 + v) ∧ B.e wp = nv w m ∧
    (∀ v' < v, B.e (wp + 1 + v') = iv w ((valsOf as xi).getD v' 0)) ∧
    ∀ q, (q < wp ∨ wp + 1 + v ≤ q) → B.e q = A.e q
  set A2 := (A.sete wp (A.v 18)).setv 14 ((A.sete wp (A.v 18)).v 14 + (A.sete wp (A.v 18)).v 22)
    with hA2
  have H := forLoopV_runs (E := E) 25 18 23 22 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) wrBody m (fun _ => 62) (hltn m hlen) Inv ?_ ?_ A2 c
    ⟨rfl, (VFr.refl _ _).setv 14 (by decide) _, by simp [hA2], by
      simp only [hA2]; (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]); rw [h14, h22, one_nv, nv_add], by simp [hA2, h18],
      fun v' hv' => absurd hv' (by omega), fun q hq => by
        simp only [hA2]; (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]); rw [if_neg (by omega)]⟩
    (by simp only [hA2]; (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]); rw [h18, nv_toInt (hltn m hlen)])
  · refine Runs.bind' (r_eset 14 18 A c h14 (hltw wp (by omega)))
      (Runs.bind' (r_add 14 14 22 _ c) (H.mono le_rfl ?_) le_rfl) ?_
    · rintro B d ⟨⟨hd, hv, ha, h14', he0, hev, heq⟩, -, h22'⟩
      refine ⟨hd, hv, ha, h22', h14', ?_, heq⟩
      intro t ht
      rcases t with _ | t
      · simpa using he0
      · have := hev t (by simp [valsOf] at ht; omega)
        simp only [List.getD_cons_succ]
        rw [show wp + (t + 1) = wp + 1 + t by ring, this]
    · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
  · rintro q B d x u hx ⟨hd, hv, ha, h14', he0, hev, heq⟩
    have h1 : x ≠ 14 := by rcases hx with rfl | rfl | rfl <;> decide
    refine ⟨hd, hv.setv x (by rcases hx with rfl | rfl | rfl <;> decide) u, ha, ?_, he0, hev, heq⟩
    simp [h1.symm, h14']
  · intro v hv B d ⟨hd, hvf, ha, h14', he0, hev, heq⟩ hi hone hn'
    have h25 : B.v 25 = nv w v := v_nv hi
    set x := xi.getD v 0 with hxd
    have hxm : x ∈ xi := by rw [hxd, List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    obtain ⟨hx0, hxn⟩ := hxr x hxm
    set mx := x.toNat with hmx
    have hxe : x = (mx : ℤ) := by omega
    have hvl : v < xi.length := by omega
    have hval : (valsOf as xi).getD v 0 = as.getD mx 0 := by
      unfold valsOf
      rw [List.getD_eq_getElem _ _ (by simpa using hvl), List.getElem_map, hmx, hxd,
        List.getD_eq_getElem xi 0 hvl]
    refine Runs.bind' (r_aget 27 10 25 B d (k := v) h25 (hltn v (by omega)) (hWn.mono (by omega)))
      (Runs.bind' (r_aget 28 0 27 _ d (k := mx) (by (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]); rw [ha, hxi v hvl, ← hxd, hxe])
        (hltn _ (by omega)) (hWn.mono (by omega)))
      (Runs.bind' (r_eset 14 28 _ d (k := wp + 1 + v) (by (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]); exact h14') (hltw _ (by omega)))
        (Runs.last (r_add 14 14 22 _ d) ?_) le_rfl) le_rfl) (by norm_num)
    refine ⟨⟨hd, ((hvf.setv 27 (by decide) _).setv 28 (by decide) _).setv 14 (by decide) _,
      by (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]); exact ha, ?_, ?_, ?_, ?_⟩, by (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]), by (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]), by (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false])⟩
    · (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]); rw [h14', hone, one_nv, nv_add]; rfl
    · (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]); rw [if_neg (by omega)]; exact he0
    · intro v' hv'
      (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false])
      by_cases hvv : v' = v
      · subst hvv; rw [if_pos rfl, ha, has mx (by omega), hval]
      · rw [if_neg (by omega)]; exact hev v' (by omega)
    · intro q hq
      (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false])
      rw [if_neg (by omega)]; exact heq q (by omega)

end RS3_PR8

set_option autoImplicit false

namespace RS3_PR8

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RS3_RR RecoveryStorage3SUM.PR
open RecoveryStorage3SUM.Variant (lg theta fySteps sampleR labelOf vecS primesIn primeS
  attemptS retry seqOpt blocksS fnOrder gMap fnPr prepSampler Stored WFStored)

/-! ## Persistent frame -/

def Fr {w : ℕ} (A0 A : St w) : Prop :=
  (∀ x : Fin NV, x.val < 14 ∨ x.val = 15 → A.v x = A0.v x) ∧
    ∀ t : Fin NA, t.val < 10 → A.a t = A0.a t

lemma Fr.refl {w : ℕ} (A : St w) : Fr A A := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

lemma Fr.vfr {w : ℕ} {A0 A B : St w} (h : Fr A0 A) {S : List (Fin NV)} (hv : VFr A B S)
    (hS : ∀ x ∈ S, 14 ≤ x.val ∧ x.val ≠ 15) {T : List (Fin NA)} (ha : AFr A B T)
    (hT : ∀ t ∈ T, 10 ≤ t.val) : Fr A0 B := by
  refine ⟨fun x hx => ?_, fun t ht => ?_⟩
  · rw [hv x (fun hm => by have := hS x hm; omega)]; exact h.1 x hx
  · rw [ha t (fun hm => by have := hT t hm; omega)]; exact h.2 t ht

lemma Fr.keep {w : ℕ} {A0 A B : St w} (h : Fr A0 A) (hk : KeepFN A B) : Fr A0 B := by
  refine ⟨fun x hx => ?_, fun t ht => ?_⟩
  · rw [hk.1 x (by omega) (fun e => by subst e; revert hx; decide)
      (fun e => by subst e; revert hx; decide)]
    exact h.1 x hx
  · rw [hk.2 t (by omega)]; exact h.2 t ht

lemma Smk_fr {X : PCtx} {A0 A : St X.w} (hfr : Fr A0 A) (h : X.S_mk A0) : X.S_mk A := by
  obtain ⟨hv, ha⟩ := hfr
  simp only [PCtx.S_mk, PCtx.S_R, PCtx.S_par, PCtx.S_in, PCtx.MKok, VI, ALo, vN, vWH, vLG, vTAU,
    vL, vS, vRP, vK, vJ, vNA, vT, vTH, vBR, aAS, aBS, aBSO, aASO, aRV, aMK] at h ⊢
  rw [hv 0 (by decide), hv 1 (by decide), hv 2 (by decide), hv 3 (by decide), hv 4 (by decide),
    hv 5 (by decide), hv 6 (by decide), hv 7 (by decide), hv 8 (by decide), hv 9 (by decide),
    hv 10 (by decide), hv 11 (by decide), hv 15 (by decide), ha 0 (by decide), ha 1 (by decide),
    ha 2 (by decide), ha 3 (by decide), ha 4 (by decide), ha 5 (by decide)]
  exact h

lemma alo_iv {w : ℕ} {B : St w} {t : Fin NA} {off : ℕ} {l : List ℤ} (h : ALo B t off l) :
    ∀ i < l.length, B.a t (off + i) = iv w (l.getD i 0) := by
  intro i hi; rw [← iv_toInt (B.a t (off + i)), h i hi]

/-! ## Global hypotheses -/

structure Hyps (X : PCtx) (runsL : Fin X.J → AttL X.K) (A0 : St X.w) : Prop where
  good : X.Good
  n0 : X.cfg.n0 < X.n
  att : X.att.1 = some runsL
  sa : X.S_att A0
  fit : ((X.headW ++ X.runsW runsL).length + 2) * X.w < 2 ^ (X.w - 2)

section H
variable {X : PCtx} {runsL : Fin X.J → AttL X.K} {A0 : St X.w} (H : Hyps X runsL A0)
include H

lemma Hyps.nodup : X.as.Nodup := H.good.1.as_nodup
lemma Hyps.n1 : 1 ≤ X.n := by have := H.n0; omega
lemma Hyps.w16 : 16 ≤ X.w := H.good.2.1.1
lemma Hyps.win : Win X.w (bigI X.cfg X.n) := (H.good.2.1.2.2.1).mono (by omega)
lemma Hyps.sz : X.J * X.K * X.L ≤ bigI X.cfg X.n ∧ X.J * X.K * X.n ≤ bigI X.cfg X.n ∧
    X.n ≤ bigI X.cfg X.n ∧ X.J ≤ bigI X.cfg X.n ∧ X.L ≤ bigI X.cfg X.n ∧ X.K ≤ bigI X.cfg X.n :=
  sizes X.cfg X.n H.n1 H.good.2.2.1 H.good.2.2.2.1
lemma Hyps.winn : Win X.w X.n := H.win.mono H.sz.2.2.1
lemma Hyps.L0 : 0 < X.L := X.cfg.L_pos X.n

lemma Hyps.Tlt : (X.headW ++ X.runsW runsL).length + 2 < 2 ^ (X.w - 2) := by
  have := H.fit; have := H.w16
  calc _ = ((X.headW ++ X.runsW runsL).length + 2) * 1 := by ring
    _ < _ := lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) H.fit

lemma Hyps.ltw {m : ℕ} (hm : m ≤ (X.headW ++ X.runsW runsL).length + 1) :
    (m : ℤ) < 2 ^ (X.w - 1) := by
  have h1 := H.Tlt
  have h2 : 2 ^ (X.w - 2) ≤ 2 ^ (X.w - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : m < 2 ^ (X.w - 1) := by omega
  exact_mod_cast this

lemma Hyps.ltw2 {m : ℕ} (hm : m + 1 ≤ (X.headW ++ X.runsW runsL).length + 1) :
    m + 1 < 2 ^ (X.w - 2) := by have := H.Tlt; omega

lemma Hyps.region : (2 * X.J * X.K * X.L + 2) * 2 ^ gx X.cfg X.Gd X.n ≤ 2 ^ (X.w - 3) :=
  H.good.2.1.2.2.2.2.2.1

lemma Hyps.facts (j : Fin X.J) :
    (runsL j).1 ∈ primeSpaceP X.Rp ∧
      ∀ k, ((runsL j).2 k).1.Perm (idxL X.n) ∧ ((runsL j).2 k).2.Perm (idxL X.L) :=
  att_facts X H.n1 runsL H.att j

variable {A : St X.w} (hfr : Fr A0 A)
include hfr

lemma Hyps.vars : A.v 0 = nv X.w X.n ∧ A.v 4 = nv X.w X.L ∧ A.v 7 = nv X.w X.K ∧
    A.v 8 = nv X.w X.J ∧ A.v 1 = A0.v 1 := by
  obtain ⟨⟨⟨⟨hN, -, -, -, -⟩, -, -, hL, -, -, hK, hJ, -⟩, -⟩, -⟩ := H.sa.1.1
  refine ⟨?_, ?_, ?_, ?_, hfr.1 1 (by decide)⟩
  · rw [hfr.1 0 (by decide)]; exact v_nv hN
  · rw [hfr.1 4 (by decide)]; exact v_nv hL
  · rw [hfr.1 7 (by decide)]; exact v_nv hK
  · rw [hfr.1 8 (by decide)]; exact v_nv hJ

lemma Hyps.arrs : (∀ m < X.n, A.a 0 m = iv X.w (X.as.getD m 0)) ∧
    (∀ u < X.n, A.a 3 u = iv X.w ((asoL X.as).getD u 0)) := by
  obtain ⟨⟨⟨⟨-, -, hAS, -, -⟩, -⟩, -⟩, -, hASO, -⟩ := H.sa.1.1
  refine ⟨fun m hm => ?_, fun u hu => ?_⟩
  · rw [hfr.2 0 (by decide)]; simpa [aAS] using alo_iv hAS m hm
  · rw [hfr.2 3 (by decide)]
    simpa [aASO] using alo_iv hASO u (by rw [asoL_length _ H.nodup]; exact hu)

lemma Hyps.runs (j : Fin X.J) : (A.a 7 j).toInt = (runsL j).1 ∧ ∀ k : Fin X.K,
    (∀ t < X.n, A.a 8 ((j * X.K + k) * X.n + t) = iv X.w (((runsL j).2 k).1.getD t 0)) ∧
    (∀ t < X.L, A.a 9 ((j * X.K + k) * X.L + t) = iv X.w (((runsL j).2 k).2.getD t 0)) := by
  have hR := H.sa.2.2 runsL H.att j
  refine ⟨by rw [hfr.2 7 (by decide)]; exact hR.1, fun k => ⟨fun t ht => ?_, fun t ht => ?_⟩⟩
  · rw [hfr.2 8 (by decide)]
    exact alo_iv (hR.2 k).1 t (by rw [((H.facts j).2 k).1.length_eq, idxL_length]; exact ht)
  · rw [hfr.2 9 (by decide)]
    exact alo_iv (hR.2 k).2 t (by rw [((H.facts j).2 k).2.length_eq, idxL_length]; exact ht)

end H

end RS3_PR8

set_option autoImplicit false

namespace RS3_PR8

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RS3_RR RecoveryStorage3SUM.PR
open RecoveryStorage3SUM.Variant (lg theta fySteps sampleR labelOf vecS primesIn primeS
  attemptS retry seqOpt blocksS fnOrder gMap fnPr prepSampler Stored WFStored)

/-! ## Output words -/

section W
variable (X : PCtx) (runsL : Fin X.J → AttL X.K)

noncomputable def pw (j : Fin X.J) (k : Fin X.K) (i : Fin X.L) : List ℤ :=
  ((part (((X.runsOf runsL) j).2 k) i).card : ℤ) :: (part (((X.runsOf runsL) j).2 k) i).sort (· ≤ ·)

noncomputable def fw (j : Fin X.J) (k : Fin X.K) (i : Fin X.L) : List ℤ :=
  let ws := storedList (2 * ((X.runsOf runsL) j).1) X.T X.cfg.D
    (gMap X.bs.toFinset X.Rl.toFinset ((X.runsOf runsL) j) k i) ((X.blk runsL).1 (j, k, i))
  (ws.length : ℤ) :: ws

noncomputable def LK (j : Fin X.J) (k : Fin X.K) : List ℤ := (List.finRange X.L).flatMap (pw X runsL j k)
noncomputable def LF (j : Fin X.J) (k : Fin X.K) : List ℤ := (List.finRange X.L).flatMap (fw X runsL j k)
noncomputable def Pj (j : Fin X.J) : List ℤ := (List.finRange X.K).flatMap (LK X runsL j)
noncomputable def Fj (j : Fin X.J) : List ℤ := (List.finRange X.K).flatMap (LF X runsL j)
noncomputable def Rw (j : Fin X.J) : List ℤ :=
  [(((X.runsOf runsL) j).1 : ℤ)] ++ Pj X runsL j ++ Fj X runsL j

lemma runsW_eq : X.runsW runsL = (List.finRange X.J).flatMap (Rw X runsL) := rfl

noncomputable def WJ (jj : ℕ) : List ℤ := ((List.finRange X.J).take jj).flatMap (Rw X runsL)
noncomputable def PK (j : Fin X.J) (kk : ℕ) : List ℤ := ((List.finRange X.K).take kk).flatMap (LK X runsL j)
noncomputable def FK (j : Fin X.J) (kk : ℕ) : List ℤ := ((List.finRange X.K).take kk).flatMap (LF X runsL j)
noncomputable def PI (j : Fin X.J) (k : Fin X.K) (ii : ℕ) : List ℤ :=
  ((List.finRange X.L).take ii).flatMap (pw X runsL j k)
noncomputable def FI (j : Fin X.J) (k : Fin X.K) (ii : ℕ) : List ℤ :=
  ((List.finRange X.L).take ii).flatMap (fw X runsL j k)

end W

lemma fr_step {β : Type} {n : ℕ} (f : Fin n → List β) (i : ℕ) (hi : i < n) :
    ((List.finRange n).take (i + 1)).flatMap f = ((List.finRange n).take i).flatMap f ++ f ⟨i, hi⟩ := by
  rw [take_succ_fm _ _ _ (by simpa using hi), finRange_get]

lemma fr_stepm {β : Type} {n : ℕ} (f : Fin n → β) (i : ℕ) (hi : i < n) :
    ((List.finRange n).take (i + 1)).map f = ((List.finRange n).take i).map f ++ [f ⟨i, hi⟩] := by
  rw [take_succ_map _ _ _ (by simpa using hi), finRange_get]

lemma fr_full {n : ℕ} : (List.finRange n).take n = List.finRange n :=
  List.take_of_length_le (by simp)

lemma fr_len {β : Type} {n : ℕ} (f : Fin n → List β) (i : ℕ) (hi : i < n) :
    (((List.finRange n).take i).flatMap f).length + (f ⟨i, hi⟩).length ≤
      ((List.finRange n).flatMap f).length := by
  have := len_take_fm (List.finRange n) f i (by simpa using hi)
  rwa [finRange_get] at this

lemma mem_take_fr {n m : ℕ} {a : Fin n} (h : a ∈ (List.finRange n).take m) : a.val < m := by
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp h
  simp only [List.length_take, List.length_finRange] at ht
  rw [List.getElem_take, finRange_get]; simp only; omega

section W2
variable (X : PCtx) (runsL : Fin X.J → AttL X.K)

lemma lenP (j : Fin X.J) (k : Fin X.K) (i : ℕ) (hi : i < X.L) :
    (X.headW ++ WJ X runsL j ++ [(((X.runsOf runsL) j).1 : ℤ)] ++ PK X runsL j k ++
      PI X runsL j k i).length + (pw X runsL j k ⟨i, hi⟩).length ≤
      (X.headW ++ X.runsW runsL).length := by
  have h1 := fr_len (pw X runsL j k) i hi
  have h2 := fr_len (LK X runsL j) k k.isLt
  have h3 := fr_len (Rw X runsL) j j.isLt
  simp only [Fin.eta] at h1 h2 h3
  simp only [PI, PK, WJ, LK, Pj, Rw, runsW_eq, List.length_append, List.length_singleton] at *
  omega

lemma lenF (j : Fin X.J) (k : Fin X.K) (i : ℕ) (hi : i < X.L) :
    (X.headW ++ WJ X runsL j ++ [(((X.runsOf runsL) j).1 : ℤ)] ++ Pj X runsL j ++ FK X runsL j k ++
      FI X runsL j k i).length + (fw X runsL j k ⟨i, hi⟩).length ≤
      (X.headW ++ X.runsW runsL).length := by
  have h1 := fr_len (fw X runsL j k) i hi
  have h2 := fr_len (LF X runsL j) k k.isLt
  have h3 := fr_len (Rw X runsL) j j.isLt
  simp only [Fin.eta] at h1 h2 h3
  simp only [FI, FK, WJ, LF, Fj, Rw, runsW_eq, List.length_append, List.length_singleton] at *
  omega

lemma lenR (j : Fin X.J) :
    (X.headW ++ WJ X runsL j).length + 1 ≤ (X.headW ++ X.runsW runsL).length := by
  have h3 := fr_len (Rw X runsL) j j.isLt
  simp only [Fin.eta] at h3
  simp only [WJ, Rw, runsW_eq, List.length_append, List.length_singleton] at *
  omega

/-! ## Coin offsets -/

noncomputable abbrev lenx (x : Fin X.J × Fin X.K × Fin X.L) : ℕ :=
  numCoins (fnPr X.cfg X.n X.bs.toFinset X.Rl.toFinset (X.runsOf runsL) x)

def blkJ (j : Fin X.J) : List (Fin X.J × Fin X.K × Fin X.L) :=
  (List.finRange X.K).flatMap fun k => (List.finRange X.L).map fun i => (j, k, i)
def preJ (jj : ℕ) : List (Fin X.J × Fin X.K × Fin X.L) := ((List.finRange X.J).take jj).flatMap (blkJ X)
def preK (j : Fin X.J) (kk : ℕ) : List (Fin X.J × Fin X.K × Fin X.L) :=
  ((List.finRange X.K).take kk).flatMap fun k => (List.finRange X.L).map fun i => (j, k, i)
def preI (j : Fin X.J) (k : Fin X.K) (ii : ℕ) : List (Fin X.J × Fin X.K × Fin X.L) :=
  ((List.finRange X.L).take ii).map fun i => (j, k, i)

lemma split_fm {α β : Type} (l : List α) (f : α → List β) (i : ℕ) (hi : i < l.length) :
    l.flatMap f = (l.take i).flatMap f ++ f l[i] ++ (l.drop (i + 1)).flatMap f := by
  conv_lhs => rw [← List.take_append_drop (i + 1) l]
  rw [List.flatMap_append, take_succ_fm _ _ _ hi]

lemma split_map {α β : Type} (l : List α) (f : α → β) (i : ℕ) (hi : i < l.length) :
    l.map f = (l.take i).map f ++ f l[i] :: (l.drop (i + 1)).map f := by
  conv_lhs => rw [← List.take_append_drop (i + 1) l]
  rw [List.map_append, take_succ_map _ _ _ hi]; simp

lemma fnOrder_split (j : Fin X.J) (k : Fin X.K) (i : Fin X.L) :
    ∃ zs, fnOrder X.J X.K X.L = (preJ X j ++ preK X j k ++ preI X j k i) ++ (j, k, i) :: zs := by
  have e1 := split_fm (List.finRange X.J) (blkJ X) j (by simp)
  have e2 := split_fm (List.finRange X.K)
    (fun k => (List.finRange X.L).map fun i => (j, k, i)) k (by simp)
  have e3 := split_map (List.finRange X.L) (fun i => (j, k, i)) i (by simp)
  rw [finRange_get] at e1 e2 e3
  simp only [Fin.eta] at e1 e2 e3
  have e2' : blkJ X j = _ := e2
  refine ⟨((List.finRange X.L).drop (i + 1)).map (fun i => (j, k, i)) ++
    ((List.finRange X.K).drop (k + 1)).flatMap (fun k => (List.finRange X.L).map fun i => (j, k, i)) ++
    ((List.finRange X.J).drop (j + 1)).flatMap (blkJ X), ?_⟩
  show (List.finRange X.J).flatMap (blkJ X) = _
  rw [e1, e2', e3]
  simp only [preJ, preK, preI, List.append_assoc, List.cons_append]

lemma not_mem_pre (j : Fin X.J) (k : Fin X.K) (i : Fin X.L) :
    (j, k, i) ∉ preJ X j ++ preK X j k ++ preI X j k i := by
  simp only [List.mem_append, preJ, preK, preI, blkJ, List.mem_flatMap, List.mem_map,
    List.mem_finRange, true_and, not_or]
  refine ⟨⟨fun ⟨a, ha, _, _, e⟩ => ?_, fun ⟨a, ha, _, e⟩ => ?_⟩, fun ⟨a, ha, e⟩ => ?_⟩
  · simp only [Prod.mk.injEq] at e; have := mem_take_fr ha; rw [e.1] at this; omega
  · simp only [Prod.mk.injEq] at e; have := mem_take_fr ha; rw [e.2.1] at this; omega
  · simp only [Prod.mk.injEq] at e; have := mem_take_fr ha; rw [e.2.2] at this; omega

lemma blk_at (j : Fin X.J) (k : Fin X.K) (i : Fin X.L) :
    (X.blk runsL).1 (j, k, i) = fun t => if t < lenx X runsL (j, k, i) then
      draw (X.ω (X.c2 + ((preJ X j ++ preK X j k ++ preI X j k i).map (lenx X runsL)).sum + t))
        (fnPr X.cfg X.n X.bs.toFinset X.Rl.toFinset (X.runsOf runsL) (j, k, i)).P else 0 := by
  obtain ⟨zs, hz⟩ := fnOrder_split X j k i
  unfold PCtx.blk
  exact (blocksS_run _ _ _ _ _).2 _ _ _ hz (not_mem_pre X j k i)

lemma blk_end : (X.blk runsL).2 = X.c2 + ((preJ X X.J).map (lenx X runsL)).sum := by
  unfold PCtx.blk
  rw [(blocksS_run _ _ _ _ _).1]
  simp only [preJ, fr_full]
  rfl

lemma fw_eq (j : Fin X.J) (k : Fin X.K) (i : Fin X.L) :
    fw X runsL j k i =
      ((X.fnWS (part (((X.runsOf runsL) j).2 k) i) (runsL j).1
        (X.c2 + ((preJ X j ++ preK X j k ++ preI X j k i).map (lenx X runsL)).sum)).length : ℤ) ::
        X.fnWS (part (((X.runsOf runsL) j).2 k) i) (runsL j).1
          (X.c2 + ((preJ X j ++ preK X j k ++ preI X j k i).map (lenx X runsL)).sum) := by
  unfold fw
  rw [blk_at]
  rfl

end W2

end RS3_PR8

set_option autoImplicit false

namespace RS3_PR8

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RS3_RR RecoveryStorage3SUM.PR
open RecoveryStorage3SUM.Variant (lg theta fySteps sampleR labelOf vecS primesIn primeS
  attemptS retry seqOpt blocksS fnOrder gMap fnPr prepSampler Stored WFStored)

/-! ## Code -/

def primeW : HS := .seq (.aget 25 7 19) (.seq (.eset 14 25) (.add 14 14 22))
def iB1 : HS := .seq xiB wrB
def kB1 : HS := .seq posB (forLoop 21 4 23 22 iB1)
def pass1 : HS := forLoop 20 7 23 22 kB1
def iB2 (fo : HS) : HS := .seq xiB (.seq (.aget 16 7 19) fo)
def kB2 (fo : HS) : HS := .seq posB (forLoop 21 4 23 22 (iB2 fo))
def pass2 (fo : HS) : HS := forLoop 20 7 23 22 (kB2 fo)
def jB (fo : HS) : HS := .seq primeW (.seq pass1 (pass2 fo))
def mainB (fo : HS) : HS := .seq (.setc 17 0) (forLoop 19 8 23 22 (jB fo))

/-! ## Loop state -/

def G (X : PCtx) (A0 A : St X.w) (c : ℕ) (W : List ℤ) (g co : ℕ) : Prop :=
  Fr A0 A ∧ A.v 14 = nv X.w (1 + W.length) ∧ EL A 1 W ∧ A.v 17 = nv X.w (2 * g) ∧
    EZ A (X.gBase (2 * g)) ∧ c = X.c2 + co

def POSok {w : ℕ} (A : St w) (ι : List ℤ) (n : ℕ) : Prop :=
  ∀ m < n, A.a 11 m = nv w (ι.idxOf (m : ℤ))

lemma G_setv {X : PCtx} {A0 B : St X.w} {d : ℕ} {W : List ℤ} {g co : ℕ}
    (hG : G X A0 B d W g co) (x : Fin NV) (hx : x = 21 ∨ x = 23 ∨ x = 22 ∨ x = 20 ∨ x = 19)
    (u : BitVec X.w) : G X A0 (B.setv x u) d W g co := by
  obtain ⟨hfr, h14, hel, h17, hez, hc⟩ := hG
  have hx16 : 16 ≤ x.val := by rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
  have h14' : x ≠ 14 := by rintro rfl; revert hx16; decide
  have h17' : x ≠ 17 := by rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨⟨fun y hy => ?_, hfr.2⟩, ?_, hel, ?_, hez, hc⟩
  · have : y ≠ x := by rintro rfl; omega
    simp only [St.setv_v, if_neg this]; exact hfr.1 y hy
  · simp only [St.setv_v, if_neg h14'.symm]; exact h14
  · simp only [St.setv_v, if_neg h17'.symm]; exact h17

lemma EL_keep {w : ℕ} {A B : St w} {p : ℕ} {l : List ℤ} (h : EL A p l)
    (he : ∀ q, q < p + l.length → B.e q = A.e q) : EL B p l := by
  intro i hi; rw [he _ (by omega)]; exact h i hi

lemma EZ_keep {w : ℕ} {A B : St w} {lo : ℕ} (h : EZ A lo) (he : ∀ q, lo ≤ q → B.e q = A.e q) :
    EZ B lo := by
  intro q hq; rw [he q hq]; exact h q hq

lemma gBase_ge (X : PCtx) (g : ℕ) : 2 ^ (X.w - 2) ≤ X.gBase g := by
  unfold PCtx.gBase; omega

lemma slot_le {J K L j k : ℕ} (hj : j < J) (hk : k < K) : (j * K + k) * L + L ≤ J * K * L := by
  have h1 : j * K + k + 1 ≤ J * K := by
    have : (j + 1) * K ≤ J * K := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, one_mul] at this; omega
  calc (j * K + k) * L + L = (j * K + k + 1) * L := by ring
    _ ≤ J * K * L := Nat.mul_le_mul_right _ h1

lemma slot_len {J K n j k : ℕ} (hj : j < J) (hk : k < K) : (j * K + k) * n + n ≤ J * K * n :=
  slot_le hj hk

section L1
variable {X : PCtx} {runsL : Fin X.J → AttL X.K} {A0 : St X.w} (H : Hyps X runsL A0)
include H

lemma Hyps.pw_eq (j : Fin X.J) (k : Fin X.K) (i : Fin X.L) :
    pw X runsL j k i = ((xiP X.as ((runsL j).2 k).2 (fun m => ((runsL j).2 k).1.idxOf (m : ℤ))
      X.L i).length : ℤ) :: valsOf X.as (xiP X.as ((runsL j).2 k).2
        (fun m => ((runsL j).2 k).1.idxOf (m : ℤ)) X.L i) := by
  have e := parts_eq X.as H.nodup X.L H.L0 ((runsL j).2 k).1 ((runsL j).2 k).2
    ((H.facts j).2 k).1 ((H.facts j).2 k).2 i
  have e' : xiL X.as ((runsL j).2 k).1 ((runsL j).2 k).2 X.L i =
      xiP X.as ((runsL j).2 k).2 (fun m => ((runsL j).2 k).1.idxOf (m : ℤ)) X.L i := rfl
  rw [e'] at e
  have e2 : (part (((X.runsOf runsL) j).2 k) i).sort (· ≤ ·) =
      valsOf X.as (xiP X.as ((runsL j).2 k).2 (fun m => ((runsL j).2 k).1.idxOf (m : ℤ)) X.L i) :=
    e.symm
  have hcard : (part (((X.runsOf runsL) j).2 k) i).card =
      (xiP X.as ((runsL j).2 k).2 (fun m => ((runsL j).2 k).1.idxOf (m : ℤ)) X.L i).length := by
    have := congrArg List.length e2
    rw [Finset.length_sort] at this
    simpa [valsOf] using this
  unfold pw
  rw [hcard, e2]

lemma Hyps.posl (j : Fin X.J) (k : Fin X.K) (m : ℕ) (hm : m < X.n) :
    ((runsL j).2 k).1.idxOf (m : ℤ) < X.n := by
  have hp := ((H.facts j).2 k).1
  have hm' : (m : ℤ) ∈ ((runsL j).2 k).1 :=
    hp.mem_iff.mpr (mem_idxL.mpr ⟨by positivity, by exact_mod_cast hm⟩)
  have := List.idxOf_lt_length_of_mem hm'
  rwa [hp.length_eq, idxL_length] at this

lemma Hyps.xir (ρ : List ℤ) (pos : ℕ → ℕ) (i : ℕ) :
    (∀ x ∈ xiP X.as ρ pos X.L i, 0 ≤ x ∧ x < X.n) ∧ (xiP X.as ρ pos X.L i).length ≤ X.n := by
  refine ⟨fun x hx => asoL_mem X.as (List.mem_filter.mp hx).1, ?_⟩
  unfold xiP; exact (List.length_filter_le _ _).trans (asoL_length X.as H.nodup).le

/-- One part: build `XI`, write `|XI|` and its values. -/
theorem Hyps.istep1 (j : Fin X.J) (k : Fin X.K) (ii : ℕ) (hii : ii < X.L) (W : List ℤ)
    (hW : W = X.headW ++ WJ X runsL j ++ [(((X.runsOf runsL) j).1 : ℤ)] ++ PK X runsL j k ++
      PI X runsL j k ii) (g co : ℕ) (B : St X.w) (d : ℕ) (hG : G X A0 B d W g co)
    (h19 : B.v 19 = nv X.w j) (h20 : B.v 20 = nv X.w k) (h21 : B.v 21 = nv X.w ii)
    (h22 : B.v 22 = 1) (hpos : POSok B ((runsL j).2 k).1 X.n) :
    Runs X.E iB1 B d (270 * X.n + 40) (fun B2 d2 =>
      G X A0 B2 d2 (W ++ pw X runsL j k ⟨ii, hii⟩) g co ∧ B2.v 19 = B.v 19 ∧ B2.v 20 = B.v 20 ∧
      POSok B2 ((runsL j).2 k).1 X.n ∧ B2.v 21 = B.v 21 ∧ B2.v 4 = B.v 4 ∧ B2.v 22 = B.v 22) := by
  obtain ⟨hfr, h14, hel, h17, hez, hc⟩ := hG
  obtain ⟨hv0, hv4, hv7, -, -⟩ := H.vars hfr
  obtain ⟨hAS, hASO⟩ := H.arrs hfr
  obtain ⟨-, hR⟩ := H.runs hfr j
  have hsl := slot_le (L := X.L) j.isLt k.isLt
  have hWs : Win X.w ((j * X.K + k) * X.L + X.L) := H.win.mono (hsl.trans H.sz.1)
  set ρ := ((runsL j).2 k).2 with hρd
  set pos : ℕ → ℕ := fun m => ((runsL j).2 k).1.idxOf (m : ℤ) with hposd
  set xi := xiP X.as ρ pos X.L ii with hxid
  have hxl : (xiP X.as ((runsL j).2 k).2 (fun m => ((runsL j).2 k).1.idxOf (m : ℤ)) X.L ii).length =
      xi.length := rfl
  have hlenP := lenP X runsL j k ii hii
  rw [← hW, H.pw_eq] at hlenP
  simp only [List.length_cons, valsOf, List.length_map] at hlenP
  refine Runs.seq' (k1 := 200 * X.n + 20) (k2 := 70 * X.n + 20)
    (xiB_runs B d j k ii X.K X.L X.n X.as ρ pos H.nodup rfl h19 h20 h21 hv7 hv4 hv0 hASO hpos
      (H.posl j k) (hR k).2 (rho_range H.L0 ((H.facts j).2 k).2) hii hWs H.winn)
    (fun B1 d1 h1 => ?_) (by omega)
  obtain ⟨hd1, he1, hvf1, haf1, h22', h18, hxi⟩ := h1
  subst d1
  have hB1_14 : B1.v 14 = nv X.w (1 + W.length) := by rw [hvf1 14 (by decide), h14]
  have hB1a0 : ∀ m < X.n, B1.a 0 m = iv X.w (X.as.getD m 0) := by
    intro m hm; rw [haf1 0 (by decide)]; exact hAS m hm
  refine (wrB_runs B1 d (1 + W.length) X.n X.as xi hB1_14 h18 h22' hxi (H.xir ρ pos ii).1
    hB1a0 H.winn (H.xir ρ pos ii).2 (H.ltw (by omega))).mono le_rfl ?_
  rintro B2 d2 ⟨rfl, hvf2, ha2, h22'', h14', hel2, hout⟩
  have hfr2 : Fr A0 B2 := Fr.vfr (Fr.vfr hfr hvf1 (by decide) haf1 (by decide)) hvf2 (by decide)
    (T := []) (fun t _ => by rw [ha2]) (by decide)
  have he2 : ∀ q, (q < 1 + W.length ∨ 1 + W.length + 1 + xi.length ≤ q) → B2.e q = B.e q := by
    intro q hq; rw [hout q hq, he1]
  have hgb := gBase_ge X (2 * g)
  have hT := H.Tlt
  refine ⟨⟨hfr2, ?_, ?_, ?_, ?_, hc⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h14', H.pw_eq]
    simp only [List.length_append, List.length_cons, valsOf, List.length_map]; congr 1; omega
  · rw [EL_append, H.pw_eq]
    refine ⟨EL_keep hel ?_, hel2⟩
    intro q hq; exact he2 q (Or.inl (by omega))
  · rw [hvf2 17 (by decide), hvf1 17 (by decide), h17]
  · refine EZ_keep hez ?_
    intro q hq; exact he2 q (Or.inr (by omega))
  · rw [hvf2 19 (by decide), hvf1 19 (by decide)]
  · rw [hvf2 20 (by decide), hvf1 20 (by decide)]
  · intro m hm; rw [ha2, haf1 11 (by decide)]; exact hpos m hm
  · rw [hvf2 21 (by decide), hvf1 21 (by decide)]
  · rw [hvf2 4 (by decide), hvf1 4 (by decide)]
  · rw [h22'', h22]

theorem Hyps.iloop1 (j : Fin X.J) (k : Fin X.K) (W0 : List ℤ)
    (hW0 : W0 = X.headW ++ WJ X runsL j ++ [(((X.runsOf runsL) j).1 : ℤ)] ++ PK X runsL j k)
    (g co : ℕ) (A : St X.w) (c : ℕ) (hG : G X A0 A c W0 g co)
    (h19 : A.v 19 = nv X.w j) (h20 : A.v 20 = nv X.w k) (hpos : POSok A ((runsL j).2 k).1 X.n) :
    Runs X.E (forLoop 21 4 23 22 iB1) A c (X.L * (270 * X.n + 47) + 12) (fun B d =>
      G X A0 B d (W0 ++ LK X runsL j k) g co ∧ B.v 19 = A.v 19 ∧ B.v 20 = A.v 20 ∧ B.v 22 = 1 ∧
      POSok B ((runsL j).2 k).1 X.n) := by
  let Inv : ℕ → St X.w → ℕ → Prop := fun ii B d => G X A0 B d (W0 ++ PI X runsL j k ii) g co ∧
    B.v 19 = A.v 19 ∧ B.v 20 = A.v 20 ∧ POSok B ((runsL j).2 k).1 X.n
  have hv4 := (H.vars hG.1).2.1
  have hL : (X.L : ℤ) < 2 ^ (X.w - 1) := win_lt (H.win.mono H.sz.2.2.2.2.1)
  have H1 := forLoopV_runs (E := X.E) 21 4 23 22 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) iB1 X.L (fun _ => 270 * X.n + 40) hL Inv ?_ ?_ A c
    ⟨by simpa [PI] using hG, rfl, rfl, hpos⟩ (by rw [hv4, nv_toInt hL])
  · refine H1.mono (le_of_eq (by simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]; try ring)) ?_
    rintro B d ⟨⟨hG', h19', h20', hp'⟩, -, h22'⟩
    have e : PI X runsL j k X.L = LK X runsL j k := by simp only [PI, LK, fr_full]
    rw [e] at hG'
    exact ⟨hG', h19', h20', h22', hp'⟩
  · rintro ii B d x u hx ⟨hG', h19', h20', hp'⟩
    have h1 : x ≠ 19 := by rcases hx with rfl | rfl | rfl <;> decide
    have h2 : x ≠ 20 := by rcases hx with rfl | rfl | rfl <;> decide
    refine ⟨G_setv hG' x (by rcases hx with rfl | rfl | rfl <;> simp) u, ?_, ?_, hp'⟩
    · simp only [St.setv_v, if_neg h1.symm]; exact h19'
    · simp only [St.setv_v, if_neg h2.symm]; exact h20'
  · intro ii hii B d ⟨hG', h19', h20', hp'⟩ hi hone hn
    refine (H.istep1 j k ii hii _ (by rw [hW0]) g co B d hG' (h19'.trans h19) (h20'.trans h20)
      (v_nv hi) hone hp').mono le_rfl ?_
    rintro B2 d2 ⟨hG2, h19b, h20b, hp2, h21b, h4b, h22b⟩
    refine ⟨⟨?_, h19b.trans h19', h20b.trans h20', hp2⟩, h21b, h4b, h22b⟩
    have e : PI X runsL j k (ii + 1) = PI X runsL j k ii ++ pw X runsL j k ⟨ii, hii⟩ :=
      fr_step _ ii hii
    rw [e, ← List.append_assoc]; exact hG2

omit H in
lemma G_e {X : PCtx} {A0 B B1 : St X.w} {d : ℕ} {W : List ℤ} {g co : ℕ}
    (hG : G X A0 B d W g co) (hfr : Fr A0 B1) (he : B1.e = B.e) (h14 : B1.v 14 = B.v 14)
    (h17 : B1.v 17 = B.v 17) : G X A0 B1 d W g co := by
  obtain ⟨-, h14', hel, h17', hez, hc⟩ := hG
  refine ⟨hfr, h14.trans h14', fun i hi => by rw [he]; exact hel i hi, h17.trans h17',
    fun q hq => by rw [he]; exact hez q hq, hc⟩

theorem Hyps.kloop1 (j : Fin X.J) (W1 : List ℤ)
    (hW1 : W1 = X.headW ++ WJ X runsL j ++ [(((X.runsOf runsL) j).1 : ℤ)])
    (g co : ℕ) (A : St X.w) (c : ℕ) (hG : G X A0 A c W1 g co) (h19 : A.v 19 = nv X.w j) :
    Runs X.E pass1 A c (X.K * (70 * X.n + 20 + (X.L * (270 * X.n + 47) + 12) + 7) + 12)
      (fun B d => G X A0 B d (W1 ++ Pj X runsL j) g co ∧ B.v 19 = A.v 19 ∧ B.v 22 = 1) := by
  let Inv : ℕ → St X.w → ℕ → Prop := fun kk B d => G X A0 B d (W1 ++ PK X runsL j kk) g co ∧
    B.v 19 = A.v 19
  have hv7 := (H.vars hG.1).2.2.1
  have hK : (X.K : ℤ) < 2 ^ (X.w - 1) := win_lt (H.win.mono H.sz.2.2.2.2.2)
  have H1 := forLoopV_runs (E := X.E) 20 7 23 22 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) kB1 X.K (fun _ => 70 * X.n + 20 + (X.L * (270 * X.n + 47) + 12)) hK
    Inv ?_ ?_ A c ⟨by simpa [PK] using hG, rfl⟩ (by rw [hv7, nv_toInt hK])
  · refine H1.mono (le_of_eq (by simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]; try ring)) ?_
    rintro B d ⟨⟨hG', h19'⟩, -, h22'⟩
    have e : PK X runsL j X.K = Pj X runsL j := by simp only [PK, Pj, fr_full]
    rw [e] at hG'
    exact ⟨hG', h19', h22'⟩
  · rintro kk B d x u hx ⟨hG', h19'⟩
    have h1 : x ≠ 19 := by rcases hx with rfl | rfl | rfl <;> decide
    refine ⟨G_setv hG' x (by rcases hx with rfl | rfl | rfl <;> simp) u, ?_⟩
    simp only [St.setv_v, if_neg h1.symm]; exact h19'
  · intro kk hk B d ⟨hG', h19'⟩ hi hone hn
    have hfr := hG'.1
    obtain ⟨hv0, -, hv7', -, -⟩ := H.vars hfr
    obtain ⟨-, hR⟩ := H.runs hfr j
    have hWs : Win X.w ((j * X.K + kk) * X.n + X.n) :=
      H.win.mono ((slot_len j.isLt hk).trans H.sz.2.1)
    refine Runs.seq' (k1 := 70 * X.n + 20) (k2 := X.L * (270 * X.n + 47) + 12)
      (posB_runs B d j kk X.K X.n ((runsL j).2 ⟨kk, hk⟩).1 (h19'.trans h19) (v_nv hi) hv7' hv0
        (hR ⟨kk, hk⟩).1 ((H.facts j).2 ⟨kk, hk⟩).1 hWs) (fun B1 d1 h1 => ?_) le_rfl
    obtain ⟨hd1, he1, hvf1, haf1, h22', hpos⟩ := h1
    subst d1
    have hG1 : G X A0 B1 d (W1 ++ PK X runsL j kk) g co :=
      G_e hG' (Fr.vfr hfr hvf1 (by decide) haf1 (by decide)) he1 (hvf1 14 (by decide))
        (hvf1 17 (by decide))
    have h19B1 : B1.v 19 = nv X.w j := by rw [hvf1 19 (by decide), h19', h19]
    have h20B1 : B1.v 20 = nv X.w (⟨kk, hk⟩ : Fin X.K) := by rw [hvf1 20 (by decide)]; exact v_nv hi
    refine (H.iloop1 j ⟨kk, hk⟩ (W1 ++ PK X runsL j kk) (by rw [hW1]) g co B1 d hG1 h19B1 h20B1
      hpos).mono le_rfl ?_
    rintro B2 d2 ⟨hG2, h19b, h20b, h22b, -⟩
    have e : PK X runsL j (kk + 1) = PK X runsL j kk ++ LK X runsL j ⟨kk, hk⟩ := fr_step _ kk hk
    refine ⟨⟨by rw [e, ← List.append_assoc]; exact hG2, by rw [h19b, h19B1, h19]⟩,
      by rw [h20b, hvf1 20 (by decide)], ?_, by rw [h22b, hone]⟩
    rw [(H.vars hG2.1).2.2.1, hv7']

end L1

end RS3_PR8

set_option autoImplicit false

namespace RS3_PR8

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RS3_RR RecoveryStorage3SUM.PR
open RecoveryStorage3SUM.Variant (lg theta fySteps sampleR labelOf vecS primesIn primeS
  attemptS retry seqOpt blocksS fnOrder gMap fnPr prepSampler Stored WFStored)

noncomputable def foOf (S : PSt) : HS := (fn_one S).choose
noncomputable def κ1Of (S : PSt) : ℕ := (fn_one S).choose_spec.2.choose
theorem foOf_ef (S : PSt) : (foOf S).EvalFree := (fn_one S).choose_spec.1

noncomputable def g3 (X : PCtx) (runsL : Fin X.J → AttL X.K) (j k i : ℕ) : ℕ :=
  if h : j < X.J ∧ k < X.K ∧ i < X.L then X.fnOneSh runsL (⟨j, h.1⟩, ⟨k, h.2.1⟩, ⟨i, h.2.2⟩)
  else 0

lemma g3_eq (X : PCtx) (runsL : Fin X.J → AttL X.K) (j : Fin X.J) (k : Fin X.K) (i : ℕ)
    (hi : i < X.L) : g3 X runsL j k i = X.fnOneSh runsL (j, k, ⟨i, hi⟩) := by
  unfold g3; rw [dif_pos ⟨j.isLt, k.isLt, hi⟩]

section L2
variable {X : PCtx} {runsL : Fin X.J → AttL X.K} {A0 : St X.w} (H : Hyps X runsL A0)
include H

lemma Hyps.gslot (j : Fin X.J) (k : Fin X.K) (ii : ℕ) (hii : ii < X.L) :
    j * X.K * X.L + k * X.L + ii + 1 ≤ X.J * X.K * X.L := by
  have := slot_le (L := X.L) j.isLt k.isLt
  have e : ((j : ℕ) * X.K + k) * X.L = j * X.K * X.L + k * X.L := by ring
  omega

/-- One FN structure: build `XI`, load the prime, run `fn_one`. -/
theorem Hyps.istep2 (j : Fin X.J) (k : Fin X.K) (ii : ℕ) (hii : ii < X.L) (W : List ℤ)
    (hW : W = X.headW ++ WJ X runsL j ++ [(((X.runsOf runsL) j).1 : ℤ)] ++ Pj X runsL j ++
      FK X runsL j k ++ FI X runsL j k ii) (g : ℕ) (hg : g = j * X.K * X.L + k * X.L + ii)
    (co : ℕ) (hco : co = ((preJ X j ++ preK X j k ++ preI X j k ii).map (lenx X runsL)).sum)
    (B : St X.w) (d : ℕ) (hG : G X A0 B d W g co)
    (h19 : B.v 19 = nv X.w j) (h20 : B.v 20 = nv X.w k) (h21 : B.v 21 = nv X.w ii)
    (h22 : B.v 22 = 1) (hpos : POSok B ((runsL j).2 k).1 X.n) :
    Runs X.E (iB2 (foOf X.S)) B d (200 * X.n + 50 + κ1Of X.S * g3 X runsL j k ii) (fun B2 d2 =>
      G X A0 B2 d2 (W ++ fw X runsL j k ⟨ii, hii⟩) (g + 1) (co + lenx X runsL (j, k, ⟨ii, hii⟩)) ∧
      B2.v 19 = B.v 19 ∧ B2.v 20 = B.v 20 ∧ POSok B2 ((runsL j).2 k).1 X.n ∧ B2.v 21 = B.v 21 ∧
      B2.v 4 = B.v 4 ∧ B2.v 22 = B.v 22) := by
  have hfo := (fn_one X.S).choose_spec.2.choose_spec
  obtain ⟨hfr, h14, hel, h17, hez, hc⟩ := hG
  obtain ⟨hv0, hv4, hv7, -, -⟩ := H.vars hfr
  obtain ⟨hAS, hASO⟩ := H.arrs hfr
  obtain ⟨hPJ, hR⟩ := H.runs hfr j
  have hsl := slot_le (L := X.L) j.isLt k.isLt
  have hWs : Win X.w ((j * X.K + k) * X.L + X.L) := H.win.mono (hsl.trans H.sz.1)
  have hgs := H.gslot j k ii hii
  set ρ := ((runsL j).2 k).2 with hρd
  set pos : ℕ → ℕ := fun m => ((runsL j).2 k).1.idxOf (m : ℤ) with hposd
  set xi := xiP X.as ρ pos X.L ii with hxid
  set Xs := part (((X.runsOf runsL) j).2 k) ⟨ii, hii⟩ with hXs
  set p := (runsL j).1 with hpd
  have hfw : fw X runsL j k ⟨ii, hii⟩ = ((X.fnWS Xs p d).length : ℤ) :: X.fnWS Xs p d := by
    rw [fw_eq, hc, hco]
  have hlenF := lenF X runsL j k ii hii
  rw [← hW, hfw] at hlenF
  simp only [List.length_cons] at hlenF
  have hvals : valsOf X.as xi = Xs.sort (· ≤ ·) :=
    parts_eq X.as H.nodup X.L H.L0 ((runsL j).2 k).1 ((runsL j).2 k).2
      ((H.facts j).2 k).1 ((H.facts j).2 k).2 ⟨ii, hii⟩
  have hpr : X.Rp ≤ p ∧ p < 2 * X.Rp := by
    have := (H.facts j).1
    simp only [primeSpaceP, Finset.mem_filter, Finset.mem_Ico] at this
    exact this.1
  have hT := H.Tlt
  have hreg := H.region
  have hgx : 1 ≤ 2 ^ gx X.cfg X.Gd X.n := Nat.one_le_two_pow
  have h2J : 2 * X.J * X.K * X.L = 2 * (X.J * X.K * X.L) := by ring
  have hreg' : (2 * g + 2) * 2 ^ gx X.cfg X.Gd X.n ≤ 2 ^ (X.w - 3) :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) hreg
  have h2g : 2 * g + 2 ≤ 2 ^ (X.w - 3) := le_trans (Nat.le_mul_of_pos_right _ hgx) hreg'
  have hw3 : 2 ^ (X.w - 3) ≤ 2 ^ (X.w - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2gl : ((2 * g : ℕ) : ℤ) < 2 ^ (X.w - 1) := by
    have : 2 * g < 2 ^ (X.w - 1) := by omega
    exact_mod_cast this
  have hes : X.fnOneShape Xs p = X.fnOneSh runsL (j, k, ⟨ii, hii⟩) := rfl
  refine Runs.seq' (k1 := 200 * X.n + 20) (k2 := 30 + κ1Of X.S * X.fnOneShape Xs p)
    (xiB_runs B d j k ii X.K X.L X.n X.as ρ pos H.nodup rfl h19 h20 h21 hv7 hv4 hv0 hASO hpos
      (H.posl j k) (hR k).2 (rho_range H.L0 ((H.facts j).2 k).2) hii hWs H.winn)
    (fun B1 d1 h1 => ?_) (by rw [hes, g3_eq X runsL j k ii hii]; omega)
  obtain ⟨hd1, he1, hvf1, haf1, h22', h18, hxi⟩ := h1
  subst d1
  have hjW : Win X.w j := H.win.mono (le_trans (le_of_lt j.isLt) H.sz.2.2.2.1)
  have h19' : B1.v 19 = nv X.w j := by rw [hvf1 19 (by decide), h19]
  set B1' := B1.setv 16 (B1.a 7 j) with hB1'
  have hvf1' : VFr B B1' (16 :: SX) := (hvf1.mono (by intro x hx; simp [hx])).setv 16 (by simp) _
  have hfr1 : Fr A0 B1' := Fr.vfr hfr hvf1' (by decide) haf1 (by decide)
  have hxr := H.xir ρ pos ii
  have hF := hfo X rfl H.good H.n0 p Xs xi (2 * g) (1 + W.length) B1' d hpr.1 hpr.2
    (part_sub _ _) hxr.1 hvals (Smk_fr hfr1 H.sa.1.1)
    (by show (B1'.v 16).toInt = (p : ℤ); simp only [hB1', St.setv_v, if_true]
        rw [haf1 7 (by decide)]; exact hPJ)
    (by show (B1'.v 17).toInt = ((2 * g : ℕ) : ℤ)
        rw [hB1']; (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]); rw [hvf1 17 (by decide), h17, nv_toInt h2gl])
    (by show (B1'.v 14).toInt = ((1 + W.length : ℕ) : ℤ)
        rw [hB1']; (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]); rw [hvf1 14 (by decide), h14, nv_toInt (H.ltw (by omega))])
    (by show (B1'.v 18).toInt = (xi.length : ℤ)
        rw [hB1']; (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]); rw [h18, nv_toInt (win_lt (H.winn.mono hxr.2))])
    (by intro t ht
        show (B1'.a 10 (0 + t)).toInt = xi.getD t 0
        rw [hB1']; (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]); rw [zero_add, hxi t ht]
        have hm : xi.getD t 0 ∈ xi := by
          rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem _
        obtain ⟨h0, h1⟩ := hxr.1 _ hm
        exact toInt_iv_nat h0 (lt_of_lt_of_le (by exact_mod_cast h1) (le_of_lt (win_lt H.winn))))
    hreg' (by rw [hB1']; intro q hq; (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]); rw [he1]; exact hez q hq)
    (by have := H.ltw2 (m := 1 + W.length + (X.fnWS Xs p d).length) (by omega); omega)
  refine Runs.bind' (r_aget 16 7 19 B1 d (k := j) h19' (win_lt hjW) hjW) (hF.mono le_rfl ?_) le_rfl
  rintro A' c' ⟨hc', hel', hwp', hg', hez', hpre, hk⟩
  have hfr' : Fr A0 A' := Fr.keep hfr1 hk
  have hkv : ∀ x : Fin NV, x ∉ 16 :: SX → x.val < 25 → x ≠ vWP → x ≠ vG → A'.v x = B.v x := by
    intro x hx h25 h1 h2; rw [hk.1 x h25 h1 h2, hvf1' x hx]
  refine ⟨⟨hfr', ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := v_nv hwp'
    simp only [vWP] at this
    rw [this, hfw]; simp only [List.length_append, List.length_cons]; congr 1; omega
  · rw [EL_append, hfw]
    refine ⟨EL_keep hel (fun q hq => ?_), hel'⟩
    rw [hpre q (by omega), hB1']; (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]); rw [he1]
  · have := v_nv hg'
    simp only [vG] at this
    rw [this]; congr 1
  · exact hez'
  · rw [hc', hc, Nat.add_assoc]; rfl
  · exact hkv 19 (by decide) (by decide) (by decide) (by decide)
  · exact hkv 20 (by decide) (by decide) (by decide) (by decide)
  · intro m hm; rw [hk.2 11 (by decide), hB1']; (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]); rw [haf1 11 (by decide)]; exact hpos m hm
  · exact hkv 21 (by decide) (by decide) (by decide) (by decide)
  · exact hkv 4 (by decide) (by decide) (by decide) (by decide)
  · rw [hk.1 22 (by decide) (by decide) (by decide), hB1']; (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]); rw [h22', h22]

theorem Hyps.iloop2 (j : Fin X.J) (k : Fin X.K) (W0 : List ℤ)
    (hW0 : W0 = X.headW ++ WJ X runsL j ++ [(((X.runsOf runsL) j).1 : ℤ)] ++ Pj X runsL j ++
      FK X runsL j k) (g0 : ℕ) (hg0 : g0 = j * X.K * X.L + k * X.L)
    (co0 : ℕ) (hco0 : co0 = ((preJ X j ++ preK X j k).map (lenx X runsL)).sum)
    (A : St X.w) (c : ℕ) (hG : G X A0 A c W0 g0 co0)
    (h19 : A.v 19 = nv X.w j) (h20 : A.v 20 = nv X.w k) (hpos : POSok A ((runsL j).2 k).1 X.n) :
    Runs X.E (forLoop 21 4 23 22 (iB2 (foOf X.S))) A c
      ((∑ ii ∈ Finset.range X.L, (200 * X.n + 50 + κ1Of X.S * g3 X runsL j k ii + 7)) + 12)
      (fun B d => G X A0 B d (W0 ++ LF X runsL j k) (g0 + X.L)
        (co0 + (((List.finRange X.L).map fun i => (j, k, i)).map (lenx X runsL)).sum) ∧
        B.v 19 = A.v 19 ∧ B.v 20 = A.v 20 ∧ B.v 22 = 1) := by
  let Inv : ℕ → St X.w → ℕ → Prop := fun ii B d =>
    G X A0 B d (W0 ++ FI X runsL j k ii) (g0 + ii) (co0 + ((preI X j k ii).map (lenx X runsL)).sum) ∧
    B.v 19 = A.v 19 ∧ B.v 20 = A.v 20 ∧ POSok B ((runsL j).2 k).1 X.n
  have hv4 := (H.vars hG.1).2.1
  have hL : (X.L : ℤ) < 2 ^ (X.w - 1) := win_lt (H.win.mono H.sz.2.2.2.2.1)
  have H1 := forLoopV_runs (E := X.E) 21 4 23 22 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (iB2 (foOf X.S)) X.L
    (fun ii => 200 * X.n + 50 + κ1Of X.S * g3 X runsL j k ii) hL Inv ?_ ?_ A c
    ⟨by simpa [FI, preI] using hG, rfl, rfl, hpos⟩ (by rw [hv4, nv_toInt hL])
  · refine H1.mono le_rfl ?_
    rintro B d ⟨⟨hG', h19', h20', -⟩, -, h22'⟩
    have e1 : FI X runsL j k X.L = LF X runsL j k := by simp only [FI, LF, fr_full]
    have e2 : preI X j k X.L = (List.finRange X.L).map fun i => (j, k, i) := by
      simp only [preI, fr_full]
    rw [e1, e2] at hG'
    exact ⟨hG', h19', h20', h22'⟩
  · rintro ii B d x u hx ⟨hG', h19', h20', hp'⟩
    have h1 : x ≠ 19 := by rcases hx with rfl | rfl | rfl <;> decide
    have h2 : x ≠ 20 := by rcases hx with rfl | rfl | rfl <;> decide
    refine ⟨G_setv hG' x (by rcases hx with rfl | rfl | rfl <;> simp) u, ?_, ?_, hp'⟩
    · simp only [St.setv_v, if_neg h1.symm]; exact h19'
    · simp only [St.setv_v, if_neg h2.symm]; exact h20'
  · intro ii hii B d ⟨hG', h19', h20', hp'⟩ hi hone hn
    refine (H.istep2 j k ii hii _ (by rw [hW0]) _ (by rw [hg0]) _
      (by simp only [hco0, List.map_append, List.sum_append]) B d hG' (h19'.trans h19)
      (h20'.trans h20) (v_nv hi) hone hp').mono le_rfl ?_
    rintro B2 d2 ⟨hG2, h19b, h20b, hp2, h21b, h4b, h22b⟩
    refine ⟨⟨?_, h19b.trans h19', h20b.trans h20', hp2⟩, h21b, h4b, h22b⟩
    have e : FI X runsL j k (ii + 1) = FI X runsL j k ii ++ fw X runsL j k ⟨ii, hii⟩ :=
      fr_step _ ii hii
    have e2 : preI X j k (ii + 1) = preI X j k ii ++ [(j, k, ⟨ii, hii⟩)] :=
      fr_stepm (fun i => (j, k, i)) ii hii
    rw [e, ← List.append_assoc, e2, List.map_append, List.sum_append]
    simpa [Nat.add_assoc] using hG2

theorem Hyps.kloop2 (j : Fin X.J) (W1 : List ℤ)
    (hW1 : W1 = X.headW ++ WJ X runsL j ++ [(((X.runsOf runsL) j).1 : ℤ)] ++ Pj X runsL j)
    (A : St X.w) (c : ℕ)
    (hG : G X A0 A c W1 (j * X.K * X.L) (((preJ X j).map (lenx X runsL)).sum))
    (h19 : A.v 19 = nv X.w j) :
    Runs X.E (pass2 (foOf X.S)) A c
      ((∑ kk ∈ Finset.range X.K, (70 * X.n + 20 + ((∑ ii ∈ Finset.range X.L,
        (200 * X.n + 50 + κ1Of X.S * g3 X runsL j kk ii + 7)) + 12) + 7)) + 12)
      (fun B d => G X A0 B d (W1 ++ Fj X runsL j) (j * X.K * X.L + X.K * X.L)
        (((preJ X j).map (lenx X runsL)).sum + ((blkJ X j).map (lenx X runsL)).sum) ∧
        B.v 19 = A.v 19 ∧ B.v 22 = 1) := by
  let Inv : ℕ → St X.w → ℕ → Prop := fun kk B d => G X A0 B d (W1 ++ FK X runsL j kk)
    (j * X.K * X.L + kk * X.L) (((preJ X j).map (lenx X runsL)).sum +
      ((preK X j kk).map (lenx X runsL)).sum) ∧ B.v 19 = A.v 19
  have hv7 := (H.vars hG.1).2.2.1
  have hK : (X.K : ℤ) < 2 ^ (X.w - 1) := win_lt (H.win.mono H.sz.2.2.2.2.2)
  have H1 := forLoopV_runs (E := X.E) 20 7 23 22 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (kB2 (foOf X.S)) X.K
    (fun kk => 70 * X.n + 20 + ((∑ ii ∈ Finset.range X.L,
        (200 * X.n + 50 + κ1Of X.S * g3 X runsL j kk ii + 7)) + 12)) hK
    Inv ?_ ?_ A c ⟨by simpa [FK, preK] using hG, rfl⟩ (by rw [hv7, nv_toInt hK])
  · refine H1.mono le_rfl ?_
    rintro B d ⟨⟨hG', h19'⟩, -, h22'⟩
    have e1 : FK X runsL j X.K = Fj X runsL j := by simp only [FK, Fj, fr_full]
    have e2 : preK X j X.K = blkJ X j := by simp only [preK, blkJ, fr_full]
    rw [e1, e2] at hG'
    exact ⟨hG', h19', h22'⟩
  · rintro kk B d x u hx ⟨hG', h19'⟩
    have h1 : x ≠ 19 := by rcases hx with rfl | rfl | rfl <;> decide
    refine ⟨G_setv hG' x (by rcases hx with rfl | rfl | rfl <;> simp) u, ?_⟩
    simp only [St.setv_v, if_neg h1.symm]; exact h19'
  · intro kk hk B d ⟨hG', h19'⟩ hi hone hn
    have hfr := hG'.1
    obtain ⟨hv0, -, hv7', -, -⟩ := H.vars hfr
    obtain ⟨-, hR⟩ := H.runs hfr j
    have hWs : Win X.w ((j * X.K + kk) * X.n + X.n) :=
      H.win.mono ((slot_len j.isLt hk).trans H.sz.2.1)
    refine Runs.seq' (k1 := 70 * X.n + 20) (posB_runs B d j kk X.K X.n ((runsL j).2 ⟨kk, hk⟩).1
        (h19'.trans h19) (v_nv hi) hv7' hv0 (hR ⟨kk, hk⟩).1 ((H.facts j).2 ⟨kk, hk⟩).1 hWs)
      (fun B1 d1 h1 => ?_) le_rfl
    obtain ⟨hd1, he1, hvf1, haf1, h22', hpos⟩ := h1
    subst d1
    have hG1 := G_e hG' (Fr.vfr hfr hvf1 (by decide) haf1 (by decide)) he1 (hvf1 14 (by decide))
      (hvf1 17 (by decide))
    have h19B1 : B1.v 19 = nv X.w j := by rw [hvf1 19 (by decide), h19', h19]
    have h20B1 : B1.v 20 = nv X.w (⟨kk, hk⟩ : Fin X.K) := by
      rw [hvf1 20 (by decide)]; exact v_nv hi
    refine (H.iloop2 j ⟨kk, hk⟩ (W1 ++ FK X runsL j kk) (by rw [hW1]) _ rfl _
      (by rw [List.map_append, List.sum_append]) B1 d hG1 h19B1 h20B1 hpos).mono le_rfl ?_
    rintro B2 d2 ⟨hG2, h19b, h20b, h22b⟩
    have e : FK X runsL j (kk + 1) = FK X runsL j kk ++ LF X runsL j ⟨kk, hk⟩ := fr_step _ kk hk
    have e2 : preK X j (kk + 1) = preK X j kk ++
        (List.finRange X.L).map (fun i => (j, (⟨kk, hk⟩ : Fin X.K), i)) :=
      fr_step (fun k => (List.finRange X.L).map fun i => (j, k, i)) kk hk
    have e3 : j * X.K * X.L + (kk + 1) * X.L = j * X.K * X.L + kk * X.L + X.L := by ring
    refine ⟨⟨?_, by rw [h19b, h19B1, h19]⟩, by rw [h20b, hvf1 20 (by decide)],
      ?_, by rw [h22b, hone]⟩
    · rw [e, ← List.append_assoc, e3, e2, List.map_append, List.sum_append, ← Nat.add_assoc]
      exact hG2
    · rw [(H.vars hG2.1).2.2.1, hv7']

end L2

end RS3_PR8

set_option autoImplicit false

namespace RS3_PR8

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RS3_RR RecoveryStorage3SUM.PR
open RecoveryStorage3SUM.Variant (lg theta fySteps sampleR labelOf vecS primesIn primeS
  attemptS retry seqOpt blocksS fnOrder gMap fnPr prepSampler Stored WFStored)

theorem mainB_ef (fo : HS) (h : fo.EvalFree) : (mainB fo).EvalFree := by
  simp [HS.EvalFree, mainB, jB, primeW, pass1, pass2, kB1, kB2, iB1, iB2, posB, posBody, xiB,
    xiBody, wrB, wrBody, forLoop, eqS, h]

/-- Pure cost arithmetic of the FN phase. -/
theorem cost_bound (n J K L κ1 : ℕ) (g : ℕ → ℕ → ℕ → ℕ) (hJ : 1 ≤ J) (hL : 1 ≤ L) :
    2 + ((∑ jj ∈ Finset.range J, (32 + ((K * (70 * n + 20 + (L * (270 * n + 47) + 12) + 7) + 12) +
      ((∑ kk ∈ Finset.range K, (70 * n + 20 + ((∑ ii ∈ Finset.range L,
        (200 * n + 50 + κ1 * g jj kk ii + 7)) + 12) + 7)) + 12)) + 7)) + 12) ≤
    (1000 + κ1) * (J * (1 + K * L * (n + 1)) +
      ∑ jj ∈ Finset.range J, ∑ kk ∈ Finset.range K, ∑ ii ∈ Finset.range L, g jj kk ii) := by
  have e1 : ∀ jj kk, (∑ ii ∈ Finset.range L, (200 * n + 50 + κ1 * g jj kk ii + 7)) =
      L * (200 * n + 57) + κ1 * ∑ ii ∈ Finset.range L, g jj kk ii := by
    intro jj kk
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      ← Finset.mul_sum]
    ring
  simp only [e1]
  have e2 : ∀ jj, (∑ kk ∈ Finset.range K, (70 * n + 20 + (L * (200 * n + 57) +
      κ1 * ∑ ii ∈ Finset.range L, g jj kk ii + 12) + 7)) =
      K * (70 * n + 39 + L * (200 * n + 57)) +
        κ1 * ∑ kk ∈ Finset.range K, ∑ ii ∈ Finset.range L, g jj kk ii := by
    intro jj
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      ← Finset.mul_sum]
    ring
  simp only [e2]
  set T := fun jj => ∑ kk ∈ Finset.range K, ∑ ii ∈ Finset.range L, g jj kk ii with hT
  have e3 : (∑ jj ∈ Finset.range J, (32 + ((K * (70 * n + 20 + (L * (270 * n + 47) + 12) + 7) + 12) +
      (K * (70 * n + 39 + L * (200 * n + 57)) + κ1 * T jj + 12)) + 7)) =
      J * (63 + K * (70 * n + 39 + L * (270 * n + 47)) + K * (70 * n + 39 + L * (200 * n + 57))) +
        κ1 * ∑ jj ∈ Finset.range J, T jj := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      ← Finset.mul_sum]
    ring
  rw [e3]
  have hK1 : K * (70 * n + 39) ≤ K * L * (70 * n + 39) := by
    calc K * (70 * n + 39) = K * 1 * (70 * n + 39) := by ring
      _ ≤ K * L * (70 * n + 39) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hL)
  have hX : 63 + K * (70 * n + 39 + L * (270 * n + 47)) + K * (70 * n + 39 + L * (200 * n + 57)) + 14
      ≤ 1000 * (1 + K * L * (n + 1)) := by nlinarith
  set S := ∑ jj ∈ Finset.range J, T jj
  set Y := 63 + K * (70 * n + 39 + L * (270 * n + 47)) + K * (70 * n + 39 + L * (200 * n + 57))
  have hJY : J * Y + 14 ≤ J * (1000 * (1 + K * L * (n + 1))) := by
    calc J * Y + 14 ≤ J * Y + J * 14 := by omega
      _ = J * (Y + 14) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hX
  have : (1000 + κ1) * (J * (1 + K * L * (n + 1)) + S) =
      J * (1000 * (1 + K * L * (n + 1))) + κ1 * (J * (1 + K * L * (n + 1))) + 1000 * S + κ1 * S := by
    ring
  rw [this]; omega

section M
variable {X : PCtx} {runsL : Fin X.J → AttL X.K} {A0 : St X.w} (H : Hyps X runsL A0)
include H

theorem Hyps.prime_step (j : Fin X.J) (W : List ℤ) (hW : W = X.headW ++ WJ X runsL j) (g co : ℕ)
    (B : St X.w) (d : ℕ) (hG : G X A0 B d W g co) (h19 : B.v 19 = nv X.w j) (h22 : B.v 22 = 1) :
    Runs X.E primeW B d 32 (fun B2 d2 => G X A0 B2 d2 (W ++ [(((X.runsOf runsL) j).1 : ℤ)]) g co ∧
      B2.v 19 = B.v 19 ∧ B2.v 22 = B.v 22) := by
  obtain ⟨hfr, h14, hel, h17, hez, hc⟩ := hG
  obtain ⟨hPJ, -⟩ := H.runs hfr j
  have hjW : Win X.w j := H.win.mono (le_trans (le_of_lt j.isLt) H.sz.2.2.2.1)
  have hl := lenR X runsL j
  rw [← hW] at hl
  have hT := H.Tlt
  have hgb := gBase_ge X (2 * g)
  refine Runs.bind' (r_aget 25 7 19 B d (k := j) h19 (win_lt hjW) hjW)
    (Runs.bind' (r_eset 14 25 _ d (k := 1 + W.length) (by (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]); exact h14) (H.ltw (by omega)))
      (Runs.last (r_add 14 14 22 _ d) ?_) le_rfl) (by norm_num)
  have hvf : VFr B ((((B.setv 25 (B.a 7 j)).sete (1 + W.length) ((B.setv 25 (B.a 7 j)).v 25)).setv 14
      (((B.setv 25 (B.a 7 j)).sete (1 + W.length) ((B.setv 25 (B.a 7 j)).v 25)).v 14 +
        ((B.setv 25 (B.a 7 j)).sete (1 + W.length) ((B.setv 25 (B.a 7 j)).v 25)).v 22))) [14, 25] :=
    (((VFr.refl B _).setv 25 (by decide) _).sete _ _).setv 14 (by decide) _
  refine ⟨⟨Fr.vfr hfr hvf (by decide) (T := []) (fun t _ => rfl) (by decide), ?_, ?_, ?_, ?_, hc⟩,
    by (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]), by (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false])⟩
  · (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]); rw [h14, h22, one_nv, nv_add]; simp only [List.length_append, List.length_singleton]
    congr 1
  · rw [EL_append]
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]); rw [if_neg (by omega)]; exact hel i hi
    · simp only [List.length_singleton] at hi
      have hi0 : i = 0 := by omega
      subst hi0
      (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false])
      rw [if_pos (by omega), ← iv_toInt (B.a 7 j), hPJ]; rfl
  · (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]); exact h17
  · intro q hq; (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]); rw [if_neg (by omega)]; exact hez q hq

theorem Hyps.jloop (A : St X.w) (c : ℕ) (hG : G X A0 A c X.headW 0 0) :
    Runs X.E (forLoop 19 8 23 22 (jB (foOf X.S))) A c
      ((∑ jj ∈ Finset.range X.J, (32 + ((X.K * (70 * X.n + 20 + (X.L * (270 * X.n + 47) + 12) + 7) +
        12) + ((∑ kk ∈ Finset.range X.K, (70 * X.n + 20 + ((∑ ii ∈ Finset.range X.L,
          (200 * X.n + 50 + κ1Of X.S * g3 X runsL jj kk ii + 7)) + 12) + 7)) + 12)) + 7)) + 12)
      (fun B d => G X A0 B d (X.headW ++ X.runsW runsL) (X.J * X.K * X.L)
        (((preJ X X.J).map (lenx X runsL)).sum)) := by
  let Inv : ℕ → St X.w → ℕ → Prop := fun jj B d =>
    G X A0 B d (X.headW ++ WJ X runsL jj) (jj * X.K * X.L) (((preJ X jj).map (lenx X runsL)).sum)
  have hv8 := (H.vars hG.1).2.2.2.1
  have hJ : (X.J : ℤ) < 2 ^ (X.w - 1) := win_lt (H.win.mono H.sz.2.2.2.1)
  have H1 := forLoopV_runs (E := X.E) 19 8 23 22 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (jB (foOf X.S)) X.J
    (fun jj => 32 + ((X.K * (70 * X.n + 20 + (X.L * (270 * X.n + 47) + 12) + 7) + 12) +
        ((∑ kk ∈ Finset.range X.K, (70 * X.n + 20 + ((∑ ii ∈ Finset.range X.L,
          (200 * X.n + 50 + κ1Of X.S * g3 X runsL jj kk ii + 7)) + 12) + 7)) + 12))) hJ
    Inv ?_ ?_ A c (by
      show G X A0 A c (X.headW ++ WJ X runsL 0) (0 * X.K * X.L) (((preJ X 0).map (lenx X runsL)).sum)
      have e0 : WJ X runsL 0 = [] := by simp [WJ]
      have p0 : preJ X 0 = [] := by simp [preJ]
      rw [e0, p0]; simpa using hG) (by rw [hv8, nv_toInt hJ])
  · refine H1.mono le_rfl ?_
    rintro B d ⟨hG', -, -⟩
    have hG'' : G X A0 B d (X.headW ++ WJ X runsL X.J) (X.J * X.K * X.L)
        (((preJ X X.J).map (lenx X runsL)).sum) := hG'
    have e1 : WJ X runsL X.J = X.runsW runsL := by simp only [WJ, runsW_eq, fr_full]
    rw [e1] at hG''
    exact hG''
  · rintro jj B d x u hx hG'
    exact G_setv hG' x (by rcases hx with rfl | rfl | rfl <;> simp) u
  · intro jj hj B d hG' hi hone hn
    set j : Fin X.J := ⟨jj, hj⟩ with hjd
    have h19 : B.v 19 = nv X.w j := v_nv hi
    refine Runs.seq' (k1 := 32) (H.prime_step j _ rfl _ _ B d hG' h19 hone) (fun B1 d1 h1 => ?_)
      le_rfl
    obtain ⟨hG1, h19a, h22a⟩ := h1
    refine Runs.seq' (H.kloop1 j _ rfl _ _ B1 d1 hG1 (h19a.trans h19)) (fun B2 d2 h2 => ?_) le_rfl
    obtain ⟨hG2, h19b, h22b⟩ := h2
    refine (H.kloop2 j _ (by simp [List.append_assoc]) B2 d2 hG2 (by rw [h19b, h19a, h19]))
      |>.mono le_rfl ?_
    rintro B3 d3 ⟨hG3, h19c, h22c⟩
    refine ⟨?_, by rw [h19c, h19b, h19a], by rw [(H.vars hG3.1).2.2.2.1, (H.vars hG'.1).2.2.2.1], by
      rw [h22c, hone]⟩
    have e1 : WJ X runsL (jj + 1) = WJ X runsL jj ++ Rw X runsL j := fr_step _ jj hj
    have e2 : preJ X (jj + 1) = preJ X jj ++ blkJ X j := fr_step _ jj hj
    have e3 : (jj + 1) * X.K * X.L = jj * X.K * X.L + X.K * X.L := by ring
    show G X A0 B3 d3 (X.headW ++ WJ X runsL (jj + 1)) ((jj + 1) * X.K * X.L)
      (((preJ X (jj + 1)).map (lenx X runsL)).sum)
    rw [e1, e2, e3, List.map_append, List.sum_append]
    simpa [Rw, List.append_assoc] using hG3

theorem Hyps.main (hEL : EL A0 1 X.headW) (hWP : VI A0 vWP (1 + X.headW.length : ℕ))
    (hEZ : EZ A0 (2 ^ (X.w - 2))) (hJ1 : 1 ≤ X.J) :
    Runs X.E (mainB (foOf X.S)) A0 X.c2 ((1000 + κ1Of X.S) * X.shFN runsL) (fun A' c' =>
      VI A' vWH X.w ∧ EL A' 1 (X.headW ++ X.runsW runsL) ∧
      VI A' vWP (1 + (X.headW ++ X.runsW runsL).length : ℕ) ∧ c' = (X.blk runsL).2) := by
  have hG0 : G X A0 (A0.setv 17 (BitVec.ofInt X.w 0)) X.c2 X.headW 0 0 := by
    refine ⟨Fr.vfr (Fr.refl A0) ((VFr.refl A0 [17]).setv 17 (by decide) _) (by decide) (T := [])
      (fun t _ => rfl) (by decide), ?_, hEL, ?_, ?_, rfl⟩
    · (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]); have := v_nv hWP; simpa [vWP] using this
    · (simp only [St.setv_v, St.seta_v, St.sete_v, St.setv_a, St.sete_a, St.setv_e, St.seta_e, St.seta_a, St.sete_e, Fin.isValue, Fin.reduceEq, if_false, if_true, ite_true, ite_false, true_and, and_true, false_and, and_false]); simp [nv, iv]
    · intro q hq; simp only [PCtx.gBase, Nat.mul_zero, zero_mul, Nat.add_zero] at hq
      exact hEZ q hq
  have hc := cost_bound X.n X.J X.K X.L (κ1Of X.S) (g3 X runsL) hJ1 H.L0
  refine Runs.bind' (r_setc 17 0 A0 X.c2) ((H.jloop _ X.c2 hG0).mono le_rfl ?_) ?_
  · rintro B d ⟨hfr, h14, hel, -, -, hc'⟩
    refine ⟨?_, hel, ?_, ?_⟩
    · show (B.v 1).toInt = _
      rw [(H.vars hfr).2.2.2.2]; exact H.sa.1.1.1.1.1.2.1
    · show (B.v 14).toInt = _
      rw [h14, nv_toInt (H.ltw (by omega))]
    · rw [hc', blk_end]
  · rw [cC_0]
    have e : X.shFN runsL = X.J * (1 + X.K * X.L * (X.n + 1)) +
        ∑ jj ∈ Finset.range X.J, ∑ kk ∈ Finset.range X.K, ∑ ii ∈ Finset.range X.L,
          g3 X runsL jj kk ii := by
      unfold PCtx.shFN
      congr 1
      rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [g3_eq X runsL j k i i.isLt]
    rw [e]; omega

end M

end RS3_PR8

set_option autoImplicit false

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RS3_RR RecoveryStorage3SUM.PR
open RecoveryStorage3SUM.Variant (lg theta fySteps sampleR labelOf vecS primesIn primeS
  attemptS retry seqOpt blocksS fnOrder gMap fnPr prepSampler Stored WFStored)

theorem solution (S : PSt) : ∃ ph : HS, ph.EvalFree ∧ ∃ κ : ℕ, ∀ X : PCtx, X.S = S → X.Good →
    X.cfg.n0 < X.n → ∀ runsL, X.att.1 = some runsL → ∀ (A : St X.w),
    X.S_att A → EL A 1 X.headW → VI A vWP (1 + X.headW.length : ℕ) → EZ A (2 ^ (X.w - 2)) →
    ((X.headW ++ X.runsW runsL).length + 2) * X.w < 2 ^ (X.w - 2) →
    Runs X.E ph A X.c2 (κ * X.shFN runsL) (fun A' c' => VI A' vWH X.w ∧
      EL A' 1 (X.headW ++ X.runsW runsL) ∧
      VI A' vWP (1 + (X.headW ++ X.runsW runsL).length : ℕ) ∧ c' = (X.blk runsL).2) := by
  by_cases hJ : S.cfg.cJ = 0
  · refine ⟨.skip, trivial, 0, ?_⟩
    intro X hXS hgood hn0 runsL hatt A hsa hel hwp hez hfit
    have hJ0 : X.J = 0 := by
      show X.S.cfg.cJ * lg X.n = 0
      rw [hXS, hJ, zero_mul]
    have hfr : List.finRange X.J = [] := List.eq_nil_of_length_eq_zero (by simp [hJ0])
    have hW : X.runsW runsL = [] := by unfold PCtx.runsW; rw [hfr]; rfl
    have hb : (X.blk runsL).2 = X.c2 := by
      have : fnOrder X.J X.K X.L = [] := by unfold fnOrder; rw [hfr]; rfl
      unfold PCtx.blk; rw [this]; rfl
    rw [zero_mul]
    refine Runs.done ⟨hsa.1.1.1.1.1.2.1, ?_, ?_, hb.symm⟩
    · rw [hW, List.append_nil]; exact hel
    · rw [hW, List.append_nil]; exact hwp
  · refine ⟨RS3_PR8.mainB (RS3_PR8.foOf S), RS3_PR8.mainB_ef _ (RS3_PR8.foOf_ef S),
      1000 + RS3_PR8.κ1Of S, ?_⟩
    intro X hXS hgood hn0 runsL hatt A hsa hel hwp hez hfit
    subst hXS
    have hJ1 : 1 ≤ X.J := by
      show 1 ≤ X.S.cfg.cJ * lg X.n
      exact Nat.mul_pos (Nat.pos_of_ne_zero hJ) (RecoveryStorage3SUM.Variant.Cfg.lg_pos _)
    exact RS3_PR8.Hyps.main ⟨hgood, hn0, hatt, hsa, hfit⟩ hel hwp hez hJ1
