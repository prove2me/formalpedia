-- Prove2me | solution 1 for PalomarZF207.internal_calc_arith_sys
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-11-29T22:05:47.011132+00:00
-- url     : https://prove2.me/submissions/82d9062e-a3b0-4371-8147-b218de7765c6

import Definitions.hex_ad.hex_83.Def_palomar_zf207_history
import Definitions.hex_eb.hex_f3.Def_palomar_zf207_zf
import Definitions.hex_ab.hex_6b.Def_palomar_zf207_calc
import Definitions.hex_13.hex_74.Def_palomar_zf207_internal_prov
import Definitions.hex_25.hex_ed.Def_palomar_zf207_chi_gate
import Theorems.hex_02.hex_64.Thm_PalomarZF207_zf_beta_coding

open PalomarZF207
open PalomarZF207History
open PalomarZF207Calc
open PalomarZF207Internal
open PalomarZF207ChiGate

namespace SolSigma1Complete

attribute [local instance] Classical.propDecidable

/-! ### Part 1: Basic ZF Model Helpers, `ω^V` Arithmetic, Induction, and `NatV` -/

private theorem bound_mono : ∀ (f : Formula) {m n : Nat}, Bound f m → m ≤ n → Bound f n
  | .bot, _, _, _, _ => trivial
  | .mem _ _, _, _, ⟨h1, h2⟩, hle => ⟨Nat.lt_of_lt_of_le h1 hle, Nat.lt_of_lt_of_le h2 hle⟩
  | .eq _ _, _, _, ⟨h1, h2⟩, hle => ⟨Nat.lt_of_lt_of_le h1 hle, Nat.lt_of_lt_of_le h2 hle⟩
  | .and a b, _, _, ⟨h1, h2⟩, hle => ⟨bound_mono a h1 hle, bound_mono b h2 hle⟩
  | .or a b, _, _, ⟨h1, h2⟩, hle => ⟨bound_mono a h1 hle, bound_mono b h2 hle⟩
  | .imp a b, _, _, ⟨h1, h2⟩, hle => ⟨bound_mono a h1 hle, bound_mono b h2 hle⟩
  | .all a, _, _, h1, hle => bound_mono a h1 (Nat.succ_le_succ hle)
  | .ex a, _, _, h1, hle => bound_mono a h1 (Nat.succ_le_succ hle)

private theorem bound_rename :
    ∀ (f : Formula) (m n : Nat) (σ : Nat → Nat),
      Bound f m → (∀ i < m, σ i < n) → Bound (rename σ f) n
  | .bot, _, _, _, _, _ => trivial
  | .mem i j, _, _, _, ⟨hi, hj⟩, h => ⟨h i hi, h j hj⟩
  | .eq i j, _, _, _, ⟨hi, hj⟩, h => ⟨h i hi, h j hj⟩
  | .and a b, m, n, σ, ⟨ha, hb⟩, h => ⟨bound_rename a m n σ ha h, bound_rename b m n σ hb h⟩
  | .or a b, m, n, σ, ⟨ha, hb⟩, h => ⟨bound_rename a m n σ ha h, bound_rename b m n σ hb h⟩
  | .imp a b, m, n, σ, ⟨ha, hb⟩, h => ⟨bound_rename a m n σ ha h, bound_rename b m n σ hb h⟩
  | .all a, m, n, σ, ha, h => by
    apply bound_rename a (m + 1) (n + 1) (lift σ) ha
    intro i hi; cases i with
    | zero => exact Nat.zero_lt_succ n
    | succ k => exact Nat.succ_lt_succ (h k (Nat.lt_of_succ_lt_succ hi))
  | .ex a, m, n, σ, ha, h => by
    apply bound_rename a (m + 1) (n + 1) (lift σ) ha
    intro i hi; cases i with
    | zero => exact Nat.zero_lt_succ n
    | succ k => exact Nat.succ_lt_succ (h k (Nat.lt_of_succ_lt_succ hi))

private theorem eval_rename {V : Type} (E : V → V → Prop) :
    ∀ (f : Formula) (σ : Nat → Nat) (s : Nat → V),
      eval E (rename σ f) s ↔ eval E f (fun i => s (σ i))
  | .bot, _, _ => Iff.rfl
  | .mem _ _, _, _ => Iff.rfl
  | .eq _ _, _, _ => Iff.rfl
  | .and a b, σ, s => by simp [rename, eval, eval_rename E a σ s, eval_rename E b σ s]
  | .or a b, σ, s => by simp [rename, eval, eval_rename E a σ s, eval_rename E b σ s]
  | .imp a b, σ, s => by simp [rename, eval, eval_rename E a σ s, eval_rename E b σ s]
  | .all a, σ, s => by
    simp only [rename, eval]
    constructor
    · intro h x
      have hx := (eval_rename E a (lift σ) (pushValue s x)).mp (h x)
      have hfn : (fun i => pushValue s x (lift σ i)) = pushValue (fun i => s (σ i)) x := by
        funext i; cases i <;> rfl
      rwa [hfn] at hx
    · intro h x
      apply (eval_rename E a (lift σ) (pushValue s x)).mpr
      have hfn : (fun i => pushValue s x (lift σ i)) = pushValue (fun i => s (σ i)) x := by
        funext i; cases i <;> rfl
      rw [hfn]; exact h x
  | .ex a, σ, s => by
    simp only [rename, eval]
    constructor
    · rintro ⟨x, hx⟩
      have hx' := (eval_rename E a (lift σ) (pushValue s x)).mp hx
      have hfn : (fun i => pushValue s x (lift σ i)) = pushValue (fun i => s (σ i)) x := by
        funext i; cases i <;> rfl
      exact ⟨x, hfn ▸ hx'⟩
    · rintro ⟨x, hx⟩
      refine ⟨x, (eval_rename E a (lift σ) (pushValue s x)).mpr ?_⟩
      have hfn : (fun i => pushValue s x (lift σ i)) = pushValue (fun i => s (σ i)) x := by
        funext i; cases i <;> rfl
      rw [hfn]; exact hx

private theorem eval_congr_bound {V : Type} (E : V → V → Prop) :
    ∀ (f : Formula) (n : Nat) (s₁ s₂ : Nat → V),
      Bound f n → (∀ i < n, s₁ i = s₂ i) → (eval E f s₁ ↔ eval E f s₂)
  | .bot, _, _, _, _, _ => Iff.rfl
  | .mem i j, _, _, _, ⟨hi, hj⟩, h => by simp [eval, h i hi, h j hj]
  | .eq i j, _, _, _, ⟨hi, hj⟩, h => by simp [eval, h i hi, h j hj]
  | .and a b, n, s₁, s₂, ⟨ha, hb⟩, h => by
    simp [eval, eval_congr_bound E a n s₁ s₂ ha h, eval_congr_bound E b n s₁ s₂ hb h]
  | .or a b, n, s₁, s₂, ⟨ha, hb⟩, h => by
    simp [eval, eval_congr_bound E a n s₁ s₂ ha h, eval_congr_bound E b n s₁ s₂ hb h]
  | .imp a b, n, s₁, s₂, ⟨ha, hb⟩, h => by
    simp [eval, eval_congr_bound E a n s₁ s₂ ha h, eval_congr_bound E b n s₁ s₂ hb h]
  | .all a, n, s₁, s₂, ha, h => by
    constructor
    · intro h1 x
      exact (eval_congr_bound E a (n + 1) (pushValue s₁ x) (pushValue s₂ x) ha (fun i hi => by
        cases i with | zero => rfl | succ k => exact h k (Nat.lt_of_succ_lt_succ hi))).mp (h1 x)
    · intro h2 x
      exact (eval_congr_bound E a (n + 1) (pushValue s₁ x) (pushValue s₂ x) ha (fun i hi => by
        cases i with | zero => rfl | succ k => exact h k (Nat.lt_of_succ_lt_succ hi))).mpr (h2 x)
  | .ex a, n, s₁, s₂, ha, h => by
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, (eval_congr_bound E a (n + 1) (pushValue s₁ x) (pushValue s₂ x) ha (fun i hi => by
        cases i with | zero => rfl | succ k => exact h k (Nat.lt_of_succ_lt_succ hi))).mp hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, (eval_congr_bound E a (n + 1) (pushValue s₁ x) (pushValue s₂ x) ha (fun i hi => by
        cases i with | zero => rfl | succ k => exact h k (Nat.lt_of_succ_lt_succ hi))).mpr hx⟩

private theorem eval_allPrefix {V : Type} (E : V → V → Prop) :
    ∀ (n : Nat) (f : Formula) (s : Nat → V),
      eval E (allPrefix n f) s → ∀ t : Nat → V, (∀ i, i ≥ n → t i = s (i - n)) → eval E f t
  | 0, f, s, h, t, ht => by
    have heq : t = s := funext (fun i => by simpa using ht i (Nat.zero_le i))
    rwa [heq]
  | n + 1, f, s, h, t, ht => by
    have h1 := eval_allPrefix E n f (pushValue s (t n)) (h (t n)) t
    apply h1
    intro i hi
    by_cases hEq : i = n
    · subst hEq; simp [pushValue]
    · have hgt : i ≥ n + 1 := by omega
      have hsub : i - n = (i - (n + 1)) + 1 := by omega
      rw [hsub]; simp only [pushValue]; exact ht i hgt

/-! #### `Bound` and `eval` lemmas for standard ZF formulas -/

private theorem bound_fNot {p : Formula} {n : Nat} (hp : Bound p n) : Bound (fNot p) n := ⟨hp, trivial⟩
private theorem bound_fIff {p q : Formula} {n : Nat} (hp : Bound p n) (hq : Bound q n) : Bound (fIff p q) n := ⟨⟨hp, hq⟩, ⟨hq, hp⟩⟩
private theorem bound_fEmpty {a n : Nat} (ha : a < n) : Bound (fEmpty a) n := by simp [fEmpty, fNot, Bound]; omega
private theorem bound_fSucc {a b n : Nat} (ha : a < n) (hb : b < n) : Bound (fSucc a b) n := by simp [fSucc, fIff, Bound]; omega
private theorem bound_fPair {a b p n : Nat} (ha : a < n) (hb : b < n) (hp : p < n) : Bound (fPair a b p) n := by simp [fPair, fIff, Bound]; omega
private theorem bound_fOrderedPair {a b p n : Nat} (ha : a < n) (hb : b < n) (hp : p < n) : Bound (fOrderedPair a b p) n :=
  ⟨bound_fPair (by omega) (by omega) (by omega), bound_fPair (by omega) (by omega) (by omega), bound_fPair (by omega) (by omega) (by omega)⟩
private theorem bound_fAt {f x y n : Nat} (hf : f < n) (hx : x < n) (hy : y < n) : Bound (fAt f x y) n :=
  ⟨⟨by omega, by omega⟩, bound_fOrderedPair (by omega) (by omega) (by omega)⟩
private theorem bound_fFunctionOn {f d n : Nat} (hf : f < n) (hd : d < n) : Bound (fFunctionOn f d) n :=
  ⟨⟨⟨by omega, by omega⟩, bound_fAt (by omega) (by omega) (by omega), bound_fAt (by omega) (by omega) (by omega), by omega, by omega⟩,
   ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, bound_fOrderedPair (by omega) (by omega) (by omega)⟩⟩
private theorem bound_fInductive {a n : Nat} (ha : a < n) : Bound (fInductive a) n :=
  ⟨⟨bound_fEmpty (by omega), by omega, by omega⟩, ⟨⟨by omega, by omega⟩, bound_fSucc (by omega) (by omega), by omega, by omega⟩⟩
private theorem bound_fOmega {w n : Nat} (hw : w < n) : Bound (fOmega w) n :=
  ⟨bound_fInductive hw, bound_fInductive (by omega), ⟨by omega, by omega⟩, by omega, by omega⟩
private theorem bound_fNatObject {x n : Nat} (hx : x < n) : Bound (fNatObject x) n :=
  ⟨bound_fOmega (by omega), by omega, by omega⟩
private theorem bound_fAdd {a b c n : Nat} (ha : a < n) (hb : b < n) (hc : c < n) : Bound (fAdd a b c) n :=
  ⟨bound_fNatObject ha, bound_fNatObject hb, bound_fNatObject hc,
   bound_fEmpty (by omega), bound_fSucc (by omega) (by omega), bound_fFunctionOn (by omega) (by omega),
   bound_fAt (by omega) (by omega) (by omega), bound_fAt (by omega) (by omega) (by omega),
   ⟨⟨by omega, by omega⟩, bound_fAt (by omega) (by omega) (by omega), bound_fNatObject (by omega)⟩,
   ⟨⟨by omega, by omega⟩, bound_fSucc (by omega) (by omega), bound_fAt (by omega) (by omega) (by omega),
    bound_fAt (by omega) (by omega) (by omega), bound_fSucc (by omega) (by omega)⟩⟩
private theorem bound_fMul {a b c n : Nat} (ha : a < n) (hb : b < n) (hc : c < n) : Bound (fMul a b c) n :=
  ⟨bound_fNatObject ha, bound_fNatObject hb, bound_fNatObject hc,
   bound_fEmpty (by omega), bound_fSucc (by omega) (by omega), bound_fFunctionOn (by omega) (by omega),
   bound_fAt (by omega) (by omega) (by omega), bound_fAt (by omega) (by omega) (by omega),
   ⟨⟨by omega, by omega⟩, bound_fAt (by omega) (by omega) (by omega), bound_fNatObject (by omega)⟩,
   ⟨⟨by omega, by omega⟩, bound_fSucc (by omega) (by omega), bound_fAt (by omega) (by omega) (by omega),
    bound_fAt (by omega) (by omega) (by omega), bound_fAdd (by omega) (by omega) (by omega)⟩⟩
private theorem bound_fNum : ∀ (k : Nat) {a n : Nat}, a < n → Bound (fNum k a) n
  | 0, _, _, ha => bound_fEmpty ha
  | k + 1, _, _, ha => ⟨bound_fNum k (by omega), bound_fSucc (by omega) (by omega)⟩
private theorem bound_fBeta {c d i x n : Nat} (hc : c < n) (hd : d < n) (hi : i < n) (hx : x < n) : Bound (fBeta c d i x) n :=
  ⟨bound_fNatObject hc, bound_fNatObject hd, bound_fNatObject hi, bound_fNatObject hx,
   bound_fSucc (by omega) (by omega), bound_fMul (by omega) (by omega) (by omega),
   bound_fSucc (by omega) (by omega), bound_fMul (by omega) (by omega) (by omega),
   bound_fAdd (by omega) (by omega) (by omega), by omega, by omega⟩
private theorem bound_fCantor {a b z n : Nat} (ha : a < n) (hb : b < n) (hz : z < n) : Bound (fCantor a b z) n :=
  ⟨bound_fNatObject ha, bound_fNatObject hb, bound_fNatObject hz,
   bound_fNum 2 (by omega), bound_fAdd (by omega) (by omega) (by omega),
   bound_fSucc (by omega) (by omega), bound_fMul (by omega) (by omega) (by omega),
   bound_fMul (by omega) (by omega) (by omega), bound_fMul (by omega) (by omega) (by omega),
   bound_fAdd (by omega) (by omega) (by omega)⟩
private theorem bound_fCalcIc {a b r n : Nat} (ha : a < n) (hb : b < n) (hr : r < n) : Bound (fCalcIc a b r) n :=
  ⟨bound_fCantor (by omega) (by omega) (by omega), bound_fNum 4 (by omega), bound_fMul (by omega) (by omega) (by omega)⟩
private theorem bound_fCalcMc {a b r n : Nat} (ha : a < n) (hb : b < n) (hr : r < n) : Bound (fCalcMc a b r) n :=
  ⟨bound_fCalcIc (by omega) (by omega) (by omega), bound_fSucc (by omega) (by omega)⟩
private theorem bound_fCalcUc {a b r n : Nat} (ha : a < n) (hb : b < n) (hr : r < n) : Bound (fCalcUc a b r) n :=
  ⟨bound_fCantor (by omega) (by omega) (by omega), bound_fNum 4 (by omega), bound_fMul (by omega) (by omega) (by omega),
   bound_fNum 2 (by omega), bound_fAdd (by omega) (by omega) (by omega)⟩
private theorem bound_fCalcEc {a b r n : Nat} (ha : a < n) (hb : b < n) (hr : r < n) : Bound (fCalcEc a b r) n :=
  ⟨bound_fCantor (by omega) (by omega) (by omega), bound_fNum 4 (by omega), bound_fMul (by omega) (by omega) (by omega),
   bound_fNum 3 (by omega), bound_fAdd (by omega) (by omega) (by omega)⟩
private theorem bound_fCalcNc {b r n : Nat} (hb : b < n) (hr : r < n) : Bound (fCalcNc b r) n :=
  ⟨bound_fNum 1 (by omega), bound_fCalcIc (by omega) (by omega) (by omega)⟩
private theorem bound_fCalcGateG {a b c r n : Nat} (ha : a < n) (hb : b < n) (hc : c < n) (hr : r < n) : Bound (fCalcGateG a b c r) n :=
  ⟨bound_fCalcMc (by omega) (by omega) (by omega), bound_fCalcMc (by omega) (by omega) (by omega),
   bound_fCalcIc (by omega) (by omega) (by omega), bound_fCalcUc (by omega) (by omega) (by omega),
   bound_fCalcMc (by omega) (by omega) (by omega), bound_fCalcNc (by omega) (by omega),
   bound_fCalcIc (by omega) (by omega) (by omega), bound_fCalcUc (by omega) (by omega) (by omega),
   bound_fCalcNc (by omega) (by omega), bound_fCalcIc (by omega) (by omega) (by omega),
   bound_fCalcUc (by omega) (by omega) (by omega),
   bound_fCalcIc (by omega) (by omega) (by omega), bound_fCalcUc (by omega) (by omega) (by omega),
   bound_fCalcNc (by omega) (by omega), bound_fCalcIc (by omega) (by omega) (by omega),
   bound_fCalcUc (by omega) (by omega) (by omega), bound_fCalcNc (by omega) (by omega),
   bound_fCalcIc (by omega) (by omega) (by omega), bound_fCalcUc (by omega) (by omega) (by omega),
   bound_fCalcIc (by omega) (by omega) (by omega), bound_fCalcNc (by omega) (by omega),
   bound_fCalcIc (by omega) (by omega) (by omega)⟩
private theorem bound_fCalcAxiom {r n : Nat} (hr : r < n) : Bound (fCalcAxiom r) n := by
  refine ⟨bound_fEmpty hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨bound_fNatObject (by omega), bound_fNatObject (by omega), bound_fNatObject (by omega),
      bound_fNatObject (by omega), ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
      bound_fCalcIc (by omega) (by omega) (by omega), bound_fCalcIc (by omega) (by omega) (by omega),
      bound_fCalcIc (by omega) (by omega) (by omega), bound_fCalcIc (by omega) (by omega) (by omega),
      bound_fCalcIc (by omega) (by omega) (by omega), bound_fCalcIc (by omega) (by omega) (by omega)⟩
  · exact ⟨bound_fNatObject (by omega), bound_fNatObject (by omega),
      bound_fCalcUc (by omega) (by omega) (by omega), bound_fCalcNc (by omega) (by omega),
      bound_fCalcUc (by omega) (by omega) (by omega), bound_fCalcNc (by omega) (by omega),
      bound_fCalcIc (by omega) (by omega) (by omega)⟩
  · exact ⟨bound_fNatObject (by omega), bound_fNatObject (by omega), bound_fNatObject (by omega),
      bound_fCalcUc (by omega) (by omega) (by omega), bound_fCalcUc (by omega) (by omega) (by omega),
      bound_fCalcUc (by omega) (by omega) (by omega), bound_fCalcUc (by omega) (by omega) (by omega),
      bound_fCalcIc (by omega) (by omega) (by omega)⟩
  · exact ⟨bound_fNatObject (by omega), bound_fNatObject (by omega), bound_fNatObject (by omega),
      bound_fCalcMc (by omega) (by omega) (by omega), bound_fCalcEc (by omega) (by omega) (by omega),
      bound_fCalcMc (by omega) (by omega) (by omega), bound_fCalcIc (by omega) (by omega) (by omega),
      bound_fCalcIc (by omega) (by omega) (by omega)⟩
  · exact ⟨bound_fNatObject (by omega), bound_fNatObject (by omega), bound_fNatObject (by omega),
      bound_fCalcEc (by omega) (by omega) (by omega), bound_fCalcMc (by omega) (by omega) (by omega),
      bound_fCalcMc (by omega) (by omega) (by omega), bound_fCalcIc (by omega) (by omega) (by omega),
      bound_fCalcIc (by omega) (by omega) (by omega)⟩
  · exact ⟨bound_fNatObject (by omega), bound_fNatObject (by omega),
      bound_fCalcEc (by omega) (by omega) (by omega), bound_fCalcNc (by omega) (by omega),
      bound_fCalcUc (by omega) (by omega) (by omega), bound_fCalcNc (by omega) (by omega)⟩
  · exact ⟨bound_fNatObject (by omega), bound_fNatObject (by omega), bound_fNatObject (by omega),
      bound_fCalcUc (by omega) (by omega) (by omega), bound_fCalcIc (by omega) (by omega) (by omega),
      bound_fCalcUc (by omega) (by omega) (by omega), bound_fCalcUc (by omega) (by omega) (by omega),
      bound_fCalcIc (by omega) (by omega) (by omega), bound_fCalcIc (by omega) (by omega) (by omega)⟩
  · exact ⟨bound_fNatObject (by omega), bound_fNatObject (by omega), bound_fNatObject (by omega),
      ⟨⟨by omega, by omega⟩, trivial⟩, ⟨⟨by omega, by omega⟩, trivial⟩,
      bound_fCalcEc (by omega) (by omega) (by omega), bound_fCalcUc (by omega) (by omega) (by omega),
      bound_fCalcIc (by omega) (by omega) (by omega), bound_fCalcMc (by omega) (by omega) (by omega),
      bound_fCalcUc (by omega) (by omega) (by omega), bound_fCalcIc (by omega) (by omega) (by omega),
      bound_fCalcGateG (by omega) (by omega) (by omega) (by omega), bound_fCalcUc (by omega) (by omega) (by omega),
      bound_fCalcIc (by omega) (by omega) (by omega), bound_fCalcIc (by omega) (by omega) (by omega),
      bound_fCalcNc (by omega) (by omega)⟩
private theorem bound_fArithProvC1Var : Bound fArithProvC1Var 1 :=
  ⟨bound_fNatObject (by omega), bound_fNatObject (by omega), bound_fNatObject (by omega),
   bound_fNatObject (by omega), bound_fNatObject (by omega), bound_fSucc (by omega) (by omega),
   bound_fBeta (by omega) (by omega) (by omega) (by omega),
   ⟨⟨by omega, by omega⟩, bound_fNatObject (by omega), bound_fBeta (by omega) (by omega) (by omega) (by omega),
    bound_fCalcAxiom (by omega),
    ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, bound_fBeta (by omega) (by omega) (by omega) (by omega),
     bound_fBeta (by omega) (by omega) (by omega) (by omega), bound_fCalcIc (by omega) (by omega) (by omega)⟩,
    ⟨⟨by omega, by omega⟩, bound_fNatObject (by omega), bound_fBeta (by omega) (by omega) (by omega) (by omega),
     bound_fCalcUc (by omega) (by omega) (by omega)⟩⟩⟩

section EvalStd
variable {V : Type} (E : V → V → Prop)

private theorem eval_fIff {p q : Formula} {s : Nat → V} :
    eval E (fIff p q) s ↔ (eval E p s ↔ eval E q s) :=
  ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.mp, h.mpr⟩⟩
private theorem eval_fEmpty {a : Nat} {s : Nat → V} :
    eval E (fEmpty a) s ↔ PalomarZF207History.Empty E (s a) := by
  simp [fEmpty, fNot, eval, pushValue, PalomarZF207History.Empty]
private theorem eval_fSucc {a b : Nat} {s : Nat → V} :
    eval E (fSucc a b) s ↔ Succ E (s a) (s b) := by
  simp [fSucc, eval, eval_fIff, pushValue, Succ]
private theorem eval_fPair {a b p : Nat} {s : Nat → V} :
    eval E (fPair a b p) s ↔ Pair E (s a) (s b) (s p) := by
  simp [fPair, eval, eval_fIff, pushValue, Pair]
private theorem eval_fOrderedPair {a b p : Nat} {s : Nat → V} :
    eval E (fOrderedPair a b p) s ↔ OrderedPair E (s a) (s b) (s p) := by
  simp [fOrderedPair, eval, eval_fPair, pushValue, OrderedPair]
private theorem eval_fAt {f x y : Nat} {s : Nat → V} :
    eval E (fAt f x y) s ↔ At E (s f) (s x) (s y) := by
  simp [fAt, eval, eval_fOrderedPair, pushValue, At]
private theorem eval_fFunctionOn {f d : Nat} {s : Nat → V} :
    eval E (fFunctionOn f d) s ↔ FunctionOn E (s f) (s d) := by
  simp [fFunctionOn, eval, eval_fAt, eval_fOrderedPair, pushValue, FunctionOn]
private theorem eval_fInductive {a : Nat} {s : Nat → V} :
    eval E (fInductive a) s ↔ Inductive E (s a) := by
  simp [fInductive, eval, eval_fEmpty, eval_fSucc, pushValue, Inductive]
private theorem eval_fOmega {w : Nat} {s : Nat → V} :
    eval E (fOmega w) s ↔ Omega E (s w) := by
  simp [fOmega, eval, eval_fInductive, pushValue, Omega]
private theorem eval_fNatObject {x : Nat} {s : Nat → V} :
    eval E (fNatObject x) s ↔ NatObject E (s x) := by
  simp [fNatObject, eval, eval_fOmega, pushValue, NatObject]
private theorem eval_fAdd {a b c : Nat} {s : Nat → V} :
    eval E (fAdd a b c) s ↔ PalomarZF207History.Add E (s a) (s b) (s c) := by
  simp [fAdd, eval, eval_fNatObject, eval_fEmpty, eval_fSucc, eval_fFunctionOn, eval_fAt, pushValue, PalomarZF207History.Add]
private theorem eval_fMul {a b c : Nat} {s : Nat → V} :
    eval E (fMul a b c) s ↔ PalomarZF207History.Mul E (s a) (s b) (s c) := by
  simp [fMul, eval, eval_fNatObject, eval_fEmpty, eval_fSucc, eval_fFunctionOn, eval_fAt, eval_fAdd, pushValue, PalomarZF207History.Mul]
private theorem eval_fNum : ∀ (k : Nat) {a : Nat} {s : Nat → V}, eval E (fNum k a) s ↔ Numeral E k (s a)
  | 0, _, _ => eval_fEmpty E
  | k + 1, _, _ => by simp [fNum, eval, eval_fNum k, eval_fSucc, pushValue, Numeral]
private theorem eval_fCantor {a b z : Nat} {s : Nat → V} :
    eval E (fCantor a b z) s ↔ Cantor E (s a) (s b) (s z) := by
  simp only [fCantor, eval, eval_fNatObject, eval_fNum, eval_fAdd, eval_fSucc, eval_fMul, pushValue, Cantor]
  constructor
  · rintro ⟨ha, hb, hz, two, sum, next, prod, twB, twZ, h2, hadd, hsucc, hmul1, hmul2, hmul3, hadd2⟩
    exact ⟨ha, hb, hz, two, sum, next, prod, twB, twZ, twZ, h2, hadd, hsucc, hmul1, hmul2, hmul3, hadd2, rfl⟩
  · rintro ⟨ha, hb, hz, two, sum, next, prod, twB, twZ, tot, h2, hadd, hsucc, hmul1, hmul2, hmul3, hadd2, hEq⟩
    subst hEq
    exact ⟨ha, hb, hz, two, sum, next, prod, twB, twZ, h2, hadd, hsucc, hmul1, hmul2, hmul3, hadd2⟩
private theorem eval_fCalcIc {a b r : Nat} {s : Nat → V} : eval E (fCalcIc a b r) s ↔ CalcIc E (s a) (s b) (s r) := by
  simp [fCalcIc, eval, eval_fCantor, eval_fNum, eval_fMul, pushValue, CalcIc]
private theorem eval_fCalcMc {a b r : Nat} {s : Nat → V} : eval E (fCalcMc a b r) s ↔ CalcMc E (s a) (s b) (s r) := by
  simp [fCalcMc, eval, eval_fCalcIc, eval_fSucc, pushValue, CalcMc]
private theorem eval_fCalcUc {a b r : Nat} {s : Nat → V} : eval E (fCalcUc a b r) s ↔ CalcUc E (s a) (s b) (s r) := by
  simp [fCalcUc, eval, eval_fCantor, eval_fNum, eval_fMul, eval_fAdd, pushValue, CalcUc]
private theorem eval_fCalcEc {a b r : Nat} {s : Nat → V} : eval E (fCalcEc a b r) s ↔ CalcEc E (s a) (s b) (s r) := by
  simp [fCalcEc, eval, eval_fCantor, eval_fNum, eval_fMul, eval_fAdd, pushValue, CalcEc]
private theorem eval_fCalcNc {b r : Nat} {s : Nat → V} : eval E (fCalcNc b r) s ↔ CalcNc E (s b) (s r) := by
  simp [fCalcNc, eval, eval_fNum, eval_fCalcIc, pushValue, CalcNc]
private theorem eval_fCalcRho8 {r : Nat} {s : Nat → V} : eval E (fCalcRho8 r) s ↔ ∃ a b c u, CalcRho8 E a b c u (s r) := by
  simp [fCalcRho8, eval, eval_fNatObject, eval_fCalcIc, pushValue, CalcRho8]
private theorem eval_fCalcHead1 {r : Nat} {s : Nat → V} : eval E (fCalcHead1 r) s ↔ ∃ x y, CalcHead1 E x y (s r) := by
  simp [fCalcHead1, eval, eval_fNatObject, eval_fCalcUc, eval_fCalcNc, eval_fCalcIc, pushValue, CalcHead1]
private theorem eval_fCalcHead2 {r : Nat} {s : Nat → V} : eval E (fCalcHead2 r) s ↔ ∃ x y z, CalcHead2 E x y z (s r) := by
  simp [fCalcHead2, eval, eval_fNatObject, eval_fCalcUc, eval_fCalcIc, pushValue, CalcHead2]
private theorem eval_fCalcHead3 {r : Nat} {s : Nat → V} : eval E (fCalcHead3 r) s ↔ ∃ x y z, CalcHead3 E x y z (s r) := by
  simp [fCalcHead3, eval, eval_fNatObject, eval_fCalcMc, eval_fCalcEc, eval_fCalcIc, pushValue, CalcHead3]
private theorem eval_fCalcHead4 {r : Nat} {s : Nat → V} : eval E (fCalcHead4 r) s ↔ ∃ x y z, CalcHead4 E x y z (s r) := by
  simp [fCalcHead4, eval, eval_fNatObject, eval_fCalcMc, eval_fCalcEc, eval_fCalcIc, pushValue, CalcHead4]
private theorem eval_fCalcHead5 {r : Nat} {s : Nat → V} : eval E (fCalcHead5 r) s ↔ ∃ x y, CalcHead5 E x y (s r) := by
  simp [fCalcHead5, eval, eval_fNatObject, eval_fCalcEc, eval_fCalcNc, eval_fCalcUc, pushValue, CalcHead5]
private theorem eval_fCalcHead6 {r : Nat} {s : Nat → V} : eval E (fCalcHead6 r) s ↔ ∃ x y z, CalcHead6 E x y z (s r) := by
  simp [fCalcHead6, eval, eval_fNatObject, eval_fCalcUc, eval_fCalcIc, pushValue, CalcHead6]
private theorem eval_fCalcGateG {a b c r : Nat} {s : Nat → V}
    (ha : NatObject E (s a)) (hb : NatObject E (s b)) (hc : NatObject E (s c)) :
    eval E (fCalcGateG a b c r) s ↔ CalcGateG E (s a) (s b) (s c) (s r) := by
  simp only [fCalcGateG, eval, eval_fCalcMc, eval_fCalcIc, eval_fCalcUc, eval_fCalcNc, pushValue, CalcGateG]
  constructor
  · rintro ⟨m1, m2, i1, subBA, m3, n1, i2, u1, stepEx, i3, stepAll, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      i4, u2, n2, i5, u3, hullBody, i6, lhs, i7, rhs, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩
    exact ⟨ha, hb, hc, m1, m2, i1, subBA, m3, n1, i2, u1, stepEx, i3, stepAll, i4, u2, n2, i5, u3, hullBody, i6, lhs, i7, rhs,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩
  · rintro ⟨_, _, _, m1, m2, i1, subBA, m3, n1, i2, u1, stepEx, i3, stepAll, i4, u2, n2, i5, u3, hullBody, i6, lhs, i7, rhs,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩
    exact ⟨m1, m2, i1, subBA, m3, n1, i2, u1, stepEx, i3, stepAll, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      i4, u2, n2, i5, u3, hullBody, i6, lhs, i7, rhs, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩
private theorem eval_fCalcGateF {r : Nat} {s : Nat → V} :
    eval E (fCalcGateF r) s ↔ ∃ a b c, CalcGateF E a b c (s r) := by
  simp only [fCalcGateF, eval, eval_fNatObject, fNot, eval_fCalcEc, eval_fCalcUc, eval_fCalcIc, eval_fCalcMc, eval_fCalcNc, pushValue, CalcGateF]
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hne1, hne2, e1, ue1, delta, m1, um1, vax, g, q, iq, idq,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    rw [eval_fCalcGateG E (by simpa [pushValue] using ha) (by simpa [pushValue] using hb) (by simpa [pushValue] using hc)] at h7
    exact ⟨a, b, c, ha, hb, hc, hne1, hne2, e1, ue1, delta, m1, um1, vax, g, q, iq, idq, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  · rintro ⟨a, b, c, ha, hb, hc, hne1, hne2, e1, ue1, delta, m1, um1, vax, g, q, iq, idq,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    refine ⟨a, b, c, ha, hb, hc, hne1, hne2, e1, ue1, delta, m1, um1, vax, g, q, iq, idq, h1, h2, h3, h4, h5, h6, ?_, h8, h9, h10, h11⟩
    rw [eval_fCalcGateG E (by simpa [pushValue] using ha) (by simpa [pushValue] using hb) (by simpa [pushValue] using hc)]
    exact h7
private theorem eval_fCalcAxiom {r : Nat} {s : Nat → V} :
    eval E (fCalcAxiom r) s ↔ CalcAxiom E (s r) := by
  simp only [fCalcAxiom, eval, eval_fEmpty, eval_fCalcRho8, eval_fCalcHead1, eval_fCalcHead2,
    eval_fCalcHead3, eval_fCalcHead4, eval_fCalcHead5, eval_fCalcHead6, eval_fCalcGateF, CalcAxiom]
private def BetaSem (c d i x : V) : Prop :=
  NatObject E c ∧ NatObject E d ∧ NatObject E i ∧ NatObject E x ∧
  ∃ i1 m1 mod q qm,
    Succ E i i1 ∧ Mul E i1 d m1 ∧ Succ E m1 mod ∧
    Mul E q mod qm ∧ Add E qm x c ∧ E x mod

private theorem eval_fBeta {c d i x : Nat} {s : Nat → V} :
    eval E (fBeta c d i x) s ↔ BetaSem E (s c) (s d) (s i) (s x) := by
  simp [fBeta, eval, eval_fNatObject, eval_fSucc, eval_fMul, eval_fAdd, pushValue, BetaSem]
end EvalStd

/-! #### Internal ZF Model Arithmetic & Induction on `ω^V` -/

section ZFArith
variable {V : Type} (E : V → V → Prop) (hNE : Nonempty V) (hM : Model E)
include hNE hM

private theorem zf_ext {a b : V} (h : ∀ z, E z a ↔ E z b) : a = b := by
  obtain ⟨v0⟩ := hNE
  exact hM fixedExt (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (fun _ => v0) a b
    (fun z hz => (h z).mp hz) (fun z hz => (h z).mpr hz)

private theorem zf_empty_exists : ∃ e : V, PalomarZF207History.Empty E e := by
  obtain ⟨v0⟩ := hNE
  exact hM fixedEmpty (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) (fun _ => v0)

private theorem zf_pair_exists (a b : V) : ∃ p : V, Pair E a b p := by
  obtain ⟨v0⟩ := hNE
  obtain ⟨p, hp⟩ := hM fixedPair (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) (fun _ => v0) a b
  exact ⟨p, fun z => ⟨(hp z).1, (hp z).2⟩⟩

private theorem zf_union_exists (a : V) : ∃ u : V, ∀ z, E z u ↔ ∃ w, E w a ∧ E z w := by
  obtain ⟨v0⟩ := hNE
  obtain ⟨u, hu⟩ := hM fixedUnion (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) (fun _ => v0) a
  exact ⟨u, fun z => ⟨(hu z).1, (hu z).2⟩⟩

private theorem zf_foundation {a : V} (hne : ∃ x, E x a) : ∃ m, E m a ∧ ∀ y, E y m → ¬ E y a := by
  obtain ⟨v0⟩ := hNE
  exact hM fixedFoundation (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))) (fun _ => v0) a hne

private theorem zf_omega_exists : ∃ w : V, Omega E w := by
  obtain ⟨v0⟩ := hNE
  obtain ⟨w, ⟨⟨z, hz1, hz2⟩, hs⟩, hmin⟩ :=
    hM fixedOmega (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) (fun _ => v0)
  refine ⟨w, ⟨⟨z, hz1, hz2⟩, fun x hx => ?_⟩, fun a ⟨⟨za, hza1, hza2⟩, hsa⟩ x hxw => ?_⟩
  · obtain ⟨y, hy1, hy2⟩ := hs x hx
    exact ⟨y, fun t => ⟨(hy1 t).1, (hy1 t).2⟩, hy2⟩
  · exact hmin a ⟨⟨za, hza1, hza2⟩, fun u hu => by
      obtain ⟨v, hv1, hv2⟩ := hsa u hu
      exact ⟨v, fun t => ⟨(hv1 t).mp, (hv1 t).mpr⟩, hv2⟩⟩ x hxw

private theorem zf_sep (n : Nat) (body : Formula) (hbd : Bound body (n + 1)) (params : Nat → V) (A : V) :
    ∃ B : V, ∀ x, E x B ↔ E x A ∧ eval E body (pushValue params x) := by
  have hAx := hM (separationSchema n body) (Or.inr (Or.inl ⟨n, body, hbd, rfl⟩)) (fun i => params (i + n))
  unfold separationSchema at hAx
  have hInst := eval_allPrefix E n _ (fun i => params (i + n)) hAx params
    (fun i hi => by have : i - n + n = i := Nat.sub_add_cancel hi; rw [this])
  obtain ⟨B, hB⟩ := hInst A
  refine ⟨B, fun x => ?_⟩
  have hx := hB x
  have hEq : eval E (rename sepIndex body) (pushValue (pushValue (pushValue params A) B) x) ↔
      eval E body (pushValue params x) := by
    rw [eval_rename]
    apply eval_congr_bound E body (n + 1) _ _ hbd
    intro i hi
    cases i with
    | zero => rfl
    | succ k => simp [sepIndex, pushValue]
  exact ⟨fun h => ⟨(hx.1 h).1, hEq.mp (hx.1 h).2⟩, fun ⟨h1, h2⟩ => hx.2 ⟨h1, hEq.mpr h2⟩⟩

private theorem zf_not_mem_self (a : V) : ¬ E a a := by
  intro haa
  obtain ⟨s, hs⟩ := zf_pair_exists E hNE hM a a
  obtain ⟨m, hms, hmin⟩ := zf_foundation E hNE hM ⟨a, (hs a).mpr (Or.inl rfl)⟩
  have hma : m = a := ((hs m).mp hms).elim id id
  subst hma; exact hmin m haa hms

private theorem zf_not_cycle2 (a b : V) : ¬ (E a b ∧ E b a) := by
  rintro ⟨hab, hba⟩
  obtain ⟨p, hp⟩ := zf_pair_exists E hNE hM a b
  obtain ⟨m, hmp, hmin⟩ := zf_foundation E hNE hM ⟨a, (hp a).mpr (Or.inl rfl)⟩
  rcases (hp m).mp hmp with rfl | rfl
  · exact hmin b hba ((hp b).mpr (Or.inr rfl))
  · exact hmin a hab ((hp a).mpr (Or.inl rfl))

private theorem empty_unique {a b : V} (ha : PalomarZF207History.Empty E a) (hb : PalomarZF207History.Empty E b) : a = b :=
  zf_ext E hNE hM (fun z => ⟨fun h => False.elim (ha z h), fun h => False.elim (hb z h)⟩)

private theorem succ_exists (a : V) : ∃ b : V, Succ E a b := by
  obtain ⟨sa, hsa⟩ := zf_pair_exists E hNE hM a a
  obtain ⟨p, hp⟩ := zf_pair_exists E hNE hM a sa
  obtain ⟨u, hu⟩ := zf_union_exists E hNE hM p
  refine ⟨u, fun z => ?_⟩
  rw [hu z]
  constructor
  · rintro ⟨w, hwp, hzw⟩
    rcases (hp w).mp hwp with rfl | rfl
    · exact Or.inl hzw
    · exact Or.inr (((hsa z).mp hzw).elim id id)
  · rintro (hza | rfl)
    · exact ⟨a, (hp a).mpr (Or.inl rfl), hza⟩
    · exact ⟨sa, (hp sa).mpr (Or.inr rfl), (hsa z).mpr (Or.inl rfl)⟩

private theorem succ_unique {a b c : V} (hb : Succ E a b) (hc : Succ E a c) : b = c :=
  zf_ext E hNE hM (fun z => (hb z).trans (hc z).symm)

private theorem succ_inj {a b c : V} (ha : Succ E a c) (hb : Succ E b c) : a = b := by
  have hac : E a c := (ha a).mpr (Or.inr rfl)
  have hbc : E b c := (hb b).mpr (Or.inr rfl)
  rcases (hb a).mp hac with hab | rfl
  · rcases (ha b).mp hbc with hba | rfl
    · exact False.elim (zf_not_cycle2 E hNE hM a b ⟨hab, hba⟩)
    · rfl
  · rfl

private theorem orderedPair_exists (a b : V) : ∃ p : V, OrderedPair E a b p := by
  obtain ⟨aa, haa⟩ := zf_pair_exists E hNE hM a a
  obtain ⟨ab, hab⟩ := zf_pair_exists E hNE hM a b
  obtain ⟨p, hp⟩ := zf_pair_exists E hNE hM aa ab
  exact ⟨p, aa, ab, haa, hab, hp⟩

private theorem orderedPair_inj {a b c d p : V}
    (h1 : OrderedPair E a b p) (h2 : OrderedPair E c d p) : a = c ∧ b = d := by
  obtain ⟨aa, ab, haa, hab, hp⟩ := h1
  obtain ⟨cc, cd, hcc, hcd, hp'⟩ := h2
  have haa_in : aa = cc ∨ aa = cd := (hp' aa).mp ((hp aa).mpr (Or.inl rfl))
  have hac : a = c := by
    rcases haa_in with rfl | rfl
    · exact ((hcc a).mp ((haa a).mpr (Or.inl rfl))).elim id id
    · exact ((haa c).mp ((hcd c).mpr (Or.inl rfl))).elim Eq.symm Eq.symm
  subst hac
  refine ⟨rfl, ?_⟩
  by_cases hEq : a = b
  · subst hEq
    rcases (hp cd).mp ((hp' cd).mpr (Or.inr rfl)) with rfl | rfl
    · exact ((haa d).mp ((hcd d).mpr (Or.inr rfl))).elim Eq.symm Eq.symm
    · exact ((hab d).mp ((hcd d).mpr (Or.inr rfl))).elim Eq.symm Eq.symm
  · rcases (hp' ab).mp ((hp ab).mpr (Or.inr rfl)) with rfl | rfl
    · exact False.elim (hEq (((hcc b).mp ((hab b).mpr (Or.inr rfl))).elim Eq.symm Eq.symm))
    · exact ((hcd b).mp ((hab b).mpr (Or.inr rfl))).elim (fun h => False.elim (hEq h.symm)) id

private theorem omega_unique {w1 w2 : V} (h1 : Omega E w1) (h2 : Omega E w2) : w1 = w2 :=
  zf_ext E hNE hM (fun x => ⟨h1.2 w2 h2.1 x, h2.2 w1 h1.1 x⟩)

private noncomputable def emptyObj : V := Classical.choose (zf_empty_exists E hNE hM)
private theorem emptyObj_spec : PalomarZF207History.Empty E (emptyObj E hNE hM) := Classical.choose_spec _

private noncomputable def succObj (a : V) : V := Classical.choose (succ_exists E hNE hM a)
private theorem succObj_spec (a : V) : Succ E a (succObj E hNE hM a) := Classical.choose_spec _

private noncomputable def omegaObj : V := Classical.choose (zf_omega_exists E hNE hM)
private theorem omegaObj_spec : Omega E (omegaObj E hNE hM) := Classical.choose_spec _

private theorem natObject_iff_mem_omega {x : V} : NatObject E x ↔ E x (omegaObj E hNE hM) :=
  ⟨fun ⟨w, hw, hxw⟩ => (omega_unique E hNE hM hw (omegaObj_spec E hNE hM)) ▸ hxw,
   fun h => ⟨omegaObj E hNE hM, omegaObj_spec E hNE hM, h⟩⟩

private theorem natObject_empty : NatObject E (emptyObj E hNE hM) := by
  rw [natObject_iff_mem_omega]
  obtain ⟨z, hz, hzw⟩ := (omegaObj_spec E hNE hM).1.1
  rwa [empty_unique E hNE hM (emptyObj_spec E hNE hM) hz]

private theorem natObject_succ {a : V} (ha : NatObject E a) : NatObject E (succObj E hNE hM a) := by
  rw [natObject_iff_mem_omega E hNE hM] at ha ⊢
  obtain ⟨y, hy, hyw⟩ := (omegaObj_spec E hNE hM).1.2 a ha
  rwa [succ_unique E hNE hM (succObj_spec E hNE hM a) hy]

private theorem omega_ind (n : Nat) (body : Formula) (hbd : Bound body (n + 1)) (params : Nat → V)
    (h0 : eval E body (pushValue params (emptyObj E hNE hM)))
    (hStep : ∀ k, NatObject E k → eval E body (pushValue params k) →
      eval E body (pushValue params (succObj E hNE hM k))) :
    ∀ k, NatObject E k → eval E body (pushValue params k) := by
  obtain ⟨A, hA⟩ := zf_sep E hNE hM n body hbd params (omegaObj E hNE hM)
  have hInd : Inductive E A := by
    refine ⟨⟨emptyObj E hNE hM, emptyObj_spec E hNE hM, (hA _).mpr ⟨(natObject_iff_mem_omega E hNE hM).mp (natObject_empty E hNE hM), h0⟩⟩, ?_⟩
    intro x hxA
    obtain ⟨hxw, hxP⟩ := (hA x).mp hxA
    have hxN : NatObject E x := (natObject_iff_mem_omega E hNE hM).mpr hxw
    exact ⟨succObj E hNE hM x, succObj_spec E hNE hM x,
      (hA _).mpr ⟨(natObject_iff_mem_omega E hNE hM).mp (natObject_succ E hNE hM hxN), hStep x hxN hxP⟩⟩
  intro k hk
  exact ((hA k).mp ((omegaObj_spec E hNE hM).2 A hInd k ((natObject_iff_mem_omega E hNE hM).mp hk))).2

private theorem omega_mem_trans : ∀ k, NatObject E k → ∀ i j, E i j → E j k → E i k := by
  let body : Formula := .all (.all (.imp (.mem 1 0) (.imp (.mem 0 2) (.mem 1 2))))
  have hbd : Bound body 1 := by simp [body, Bound]
  have h := omega_ind E hNE hM 0 body hbd (fun _ => emptyObj E hNE hM)
    (fun i j _ hj0 => False.elim (emptyObj_spec E hNE hM j hj0))
    (fun k _ ih i j hij hjk' => by
      rcases (succObj_spec E hNE hM k j).mp hjk' with hjk | rfl
      · exact (succObj_spec E hNE hM k i).mpr (Or.inl (ih i j hij hjk))
      · exact (succObj_spec E hNE hM j i).mpr (Or.inl hij))
  exact h

private theorem omega_trans {k j : V} (hk : NatObject E k) (hjk : E j k) : NatObject E j := by
  let body : Formula := .all (.imp (.mem 0 1) (fNatObject 0))
  have hbd : Bound body 1 := ⟨⟨by omega, by omega⟩, bound_fNatObject (by omega)⟩
  have h := omega_ind E hNE hM 0 body hbd (fun _ => emptyObj E hNE hM)
    (fun x hx0 => False.elim (emptyObj_spec E hNE hM x hx0))
    (fun m hm ih x hxm' => by
      simp only [body, eval, eval_fNatObject, pushValue] at ih ⊢
      rcases (succObj_spec E hNE hM m x).mp hxm' with hxm | rfl
      · exact ih x hxm
      · exact hm)
  exact (by simpa [body, eval, eval_fNatObject, pushValue] using h k hk j hjk)

private theorem omega_zero_le : ∀ k, NatObject E k → E (emptyObj E hNE hM) k ∨ emptyObj E hNE hM = k := by
  let body : Formula := .or (.mem 1 0) (.eq 1 0)
  have hbd : Bound body 2 := ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  exact omega_ind E hNE hM 1 body hbd (fun _ => emptyObj E hNE hM)
    (Or.inr rfl)
    (fun k _ ih => Or.inl ((succObj_spec E hNE hM k _).mpr ih))

private theorem omega_pred_or_zero : ∀ k, NatObject E k →
    PalomarZF207History.Empty E k ∨ ∃ p, NatObject E p ∧ Succ E p k := by
  let body : Formula := .or (fEmpty 0) (.ex (.and (fNatObject 0) (fSucc 0 1)))
  have hbd : Bound body 1 := ⟨bound_fEmpty (by omega), ⟨bound_fNatObject (by omega), bound_fSucc (by omega) (by omega)⟩⟩
  have h := omega_ind E hNE hM 0 body hbd (fun _ => emptyObj E hNE hM)
    (Or.inl (by simpa [eval_fEmpty, pushValue] using emptyObj_spec E hNE hM))
    (fun k hk _ => Or.inr ⟨k, by simp only [eval, eval_fNatObject, eval_fSucc, pushValue]; exact ⟨hk, succObj_spec E hNE hM k⟩⟩)
  intro k hk
  simpa [body, eval, eval_fEmpty, eval_fNatObject, eval_fSucc, pushValue] using h k hk

private theorem omega_trichotomy : ∀ b, NatObject E b → ∀ a, NatObject E a → E a b ∨ a = b ∨ E b a := by
  let body : Formula := .all (.imp (fNatObject 0) (.or (.mem 0 1) (.or (.eq 0 1) (.mem 1 0))))
  have hbd : Bound body 1 := ⟨bound_fNatObject (by omega), ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega⟩
  have h := omega_ind E hNE hM 0 body hbd (fun _ => emptyObj E hNE hM)
    (fun a ha => by
      simp only [eval, eval_fNatObject, pushValue] at ha ⊢
      rcases omega_zero_le E hNE hM a ha with hlt | heq
      · exact Or.inr (Or.inr hlt)
      · exact Or.inr (Or.inl heq.symm))
    (fun b hb ih a ha => by
      simp only [body, eval, eval_fNatObject, pushValue] at ih ha ⊢
      rcases ih a ha with hab | rfl | hba
      · exact Or.inl ((succObj_spec E hNE hM b a).mpr (Or.inl hab))
      · exact Or.inl ((succObj_spec E hNE hM a a).mpr (Or.inr rfl))
      · have hSuccLt : ∀ x, NatObject E x → E b x → E (succObj E hNE hM b) x ∨ succObj E hNE hM b = x := by
          let body2 : Formula := .imp (.mem 1 0) (.or (.mem 2 0) (.eq 2 0))
          have hbd2 : Bound body2 3 := ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
          let ps2 : Nat → V := fun i => match i with | 0 => b | _ => succObj E hNE hM b
          exact omega_ind E hNE hM 2 body2 hbd2 ps2
            (fun hb0 => False.elim (emptyObj_spec E hNE hM b hb0))
            (fun x _ ihx hbx' => by
              simp only [body2, eval, pushValue, ps2] at ihx hbx' ⊢
              rcases (succObj_spec E hNE hM x b).mp hbx' with hbx | rfl
              · exact Or.inl ((succObj_spec E hNE hM x _).mpr (ihx hbx))
              · exact Or.inr rfl)
        rcases hSuccLt a ha hba with hlt | heq
        · exact Or.inr (Or.inr hlt)
        · exact Or.inr (Or.inl heq.symm))
  intro b hb a ha
  have h1 := h b hb
  simp only [body, eval, eval_fNatObject, pushValue] at h1
  exact h1 a ha

private theorem omega_strong_ind (n : Nat) (body : Formula) (hbd : Bound body (n + 1)) (params : Nat → V)
    (hStep : ∀ k, NatObject E k → (∀ j, E j k → eval E body (pushValue params j)) →
      eval E body (pushValue params k)) :
    ∀ k, NatObject E k → eval E body (pushValue params k) := by
  let shift1 : Nat → Nat := fun | 0 => 0 | k + 1 => k + 2
  let qBody : Formula := .all (.imp (.mem 0 1) (rename shift1 body))
  have hbdQ : Bound qBody (n + 1) :=
    ⟨⟨by omega, by omega⟩, bound_rename body (n + 1) (n + 2) shift1 hbd (fun i hi => by
      cases i with | zero => simp [shift1] | succ k => simp [shift1]; omega)⟩
  have hEvalQ : ∀ k, eval E qBody (pushValue params k) ↔ ∀ j, E j k → eval E body (pushValue params j) := by
    intro k; simp only [qBody, eval, eval_rename]
    constructor
    · intro h j hj
      have hfn : (fun i => pushValue (pushValue params k) j (shift1 i)) = pushValue params j := by
        funext i; cases i <;> rfl
      have := h j hj; rwa [hfn] at this
    · intro h j hj
      have hfn : (fun i => pushValue (pushValue params k) j (shift1 i)) = pushValue params j := by
        funext i; cases i <;> rfl
      rw [hfn]; exact h j hj
  have hAll := omega_ind E hNE hM n qBody hbdQ params
    ((hEvalQ _).mpr (fun j hj => False.elim (emptyObj_spec E hNE hM j hj)))
    (fun k hk ih => (hEvalQ _).mpr (fun j hjk' => by
      have ih' := (hEvalQ k).mp ih
      rcases (succObj_spec E hNE hM k j).mp hjk' with hjk | rfl
      · exact ih' j hjk
      · exact hStep j hk ih'))
  intro k hk
  exact (hEvalQ (succObj E hNE hM k)).mp (hAll (succObj E hNE hM k) (natObject_succ E hNE hM hk))
    k ((succObj_spec E hNE hM k k).mpr (Or.inr rfl))

private theorem eval_fArithProvC1Var {s : Nat → V} :
    eval E fArithProvC1Var s ↔ InternalProvC E (s 0) := by
  have hbeta := zf_beta_coding.1 V E hNE hM
  simp only [fArithProvC1Var, eval, eval_fNatObject, eval_fSucc, eval_fBeta, eval_fCalcAxiom,
    eval_fCalcIc, eval_fCalcUc, pushValue]
  constructor
  · rintro ⟨hxN, len, c, d, last, hlenN, hcN, hdN, hlastN, hsucc, hbl, hstep⟩
    obtain ⟨f, hfOn, hfAt⟩ := (hbeta len hlenN).1 c d hcN hdN
    have hfBeta : ∀ i y, E i len → (At E f i y ↔ BetaSem E c d i y) := fun i y hi => by
      have h1 := hfAt i y hi; simpa [eval_fBeta, pushValue] using h1
    refine ⟨len, f, last, ⟨hlenN, ?_, hfOn, ?_, ?_⟩, hsucc, ?_⟩
    · intro hEmp; exact hEmp last ((hsucc last).mpr (Or.inr rfl))
    · intro i y hi hat; exact ((hfBeta i y hi).mp hat).2.2.2.1
    · intro i y hi hat
      obtain ⟨y', _, hy'B, hcase⟩ := hstep i hi
      have hyEq : y = y' := by
        obtain ⟨u, _, huniq⟩ := hfOn.1 i hi
        exact (huniq y hat).trans (huniq y' ((hfBeta i y' hi).mpr hy'B)).symm
      subst hyEq
      rcases hcase with hax | ⟨j, k, a, imp, hji, hki, hbj, hbk, hic⟩ | ⟨j, a, b, hji, haN, hbj, huc⟩
      · exact Or.inl hax
      · have hjlen := omega_mem_trans E hNE hM len hlenN j i hji hi
        have hklen := omega_mem_trans E hNE hM len hlenN k i hki hi
        exact Or.inr (Or.inl ⟨j, k, a, imp, hji, hki, (hfBeta j a hjlen).mpr hbj, hic, (hfBeta k imp hklen).mpr hbk⟩)
      · have hjlen := omega_mem_trans E hNE hM len hlenN j i hji hi
        exact Or.inr (Or.inr ⟨j, a, b, hji, haN, (hfBeta j b hjlen).mpr hbj, huc⟩)
    · exact (hfBeta last (s 0) ((hsucc last).mpr (Or.inr rfl))).mpr hbl
  · rintro ⟨len, f, last, ⟨hlenN, _, hfOn, hfNat, hfRule⟩, hsucc, hatLast⟩
    have hlastLen : E last len := (hsucc last).mpr (Or.inr rfl)
    have hlastN : NatObject E last := omega_trans E hNE hM hlenN hlastLen
    have hxN : NatObject E (s 0) := hfNat last (s 0) hlastLen hatLast
    obtain ⟨c, d, hcN, hdN, hfAt⟩ := (hbeta len hlenN).2 f hfOn hfNat
    have hfBeta : ∀ i y, E i len → (At E f i y ↔ BetaSem E c d i y) := fun i y hi => by
      have h1 := hfAt i y hi; simpa [eval_fBeta, pushValue] using h1
    refine ⟨hxN, len, c, d, last, hlenN, hcN, hdN, hlastN, hsucc, (hfBeta last (s 0) hlastLen).mp hatLast, ?_⟩
    intro i hi
    obtain ⟨y, hyAt, _⟩ := hfOn.1 i hi
    refine ⟨y, hfNat i y hi hyAt, (hfBeta i y hi).mp hyAt, ?_⟩
    rcases hfRule i y hi hyAt with hax | ⟨j, k, a, imp, hji, hki, hja, hic, hkimp⟩ | ⟨j, a, b, hji, haN, hjb, huc⟩
    · exact Or.inl hax
    · have hjlen := omega_mem_trans E hNE hM len hlenN j i hji hi
      have hklen := omega_mem_trans E hNE hM len hlenN k i hki hi
      exact Or.inr (Or.inl ⟨j, k, a, imp, hji, hki, (hfBeta j a hjlen).mp hja, (hfBeta k imp hklen).mp hkimp, hic⟩)
    · have hjlen := omega_mem_trans E hNE hM len hlenN j i hji hi
      exact Or.inr (Or.inr ⟨j, a, b, hji, haN, (hfBeta j b hjlen).mp hjb, huc⟩)

/-! #### Internal `FunctionOn` extension, `Add`, `Mul`, `Cantor`, and `Calc*` on `ω^V` -/

private theorem functionOn_extend {k f : V} (hk : NatObject E k) (hf : FunctionOn E f k) (y : V) :
    ∃ f', FunctionOn E f' (succObj E hNE hM k) ∧
      (∀ i v, E i k → (At E f' i v ↔ At E f i v)) ∧
      At E f' k y := by
  obtain ⟨pk, hpk⟩ := orderedPair_exists E hNE hM k y
  obtain ⟨sp, hsp⟩ := zf_pair_exists E hNE hM pk pk
  obtain ⟨p, hp⟩ := zf_pair_exists E hNE hM f sp
  obtain ⟨f', hf'⟩ := zf_union_exists E hNE hM p
  have hf'Mem : ∀ z, E z f' ↔ E z f ∨ z = pk := by
    intro z; rw [hf' z]
    constructor
    · rintro ⟨w, hwp, hzw⟩
      rcases (hp w).mp hwp with rfl | rfl
      · exact Or.inl hzw
      · exact Or.inr (((hsp z).mp hzw).elim id id)
    · rintro (hzf | rfl)
      · exact ⟨f, (hp f).mpr (Or.inl rfl), hzf⟩
      · exact ⟨sp, (hp sp).mpr (Or.inr rfl), (hsp z).mpr (Or.inl rfl)⟩
  have hAt' : ∀ i v, At E f' i v ↔ At E f i v ∨ (i = k ∧ v = y) := by
    intro i v
    constructor
    · rintro ⟨q, hqf', hqop⟩
      rcases (hf'Mem q).mp hqf' with hqf | rfl
      · exact Or.inl ⟨q, hqf, hqop⟩
      · exact Or.inr (orderedPair_inj E hNE hM hqop hpk)
    · rintro (⟨q, hqf, hqop⟩ | ⟨rfl, rfl⟩)
      · exact ⟨q, (hf'Mem q).mpr (Or.inl hqf), hqop⟩
      · exact ⟨pk, (hf'Mem pk).mpr (Or.inr rfl), hpk⟩
  refine ⟨f', ⟨?_, ?_⟩, ?_, (hAt' k y).mpr (Or.inr ⟨rfl, rfl⟩)⟩
  · intro i hi
    rcases (succObj_spec E hNE hM k i).mp hi with hik | rfl
    · obtain ⟨v, hv, huniq⟩ := hf.1 i hik
      refine ⟨v, (hAt' i v).mpr (Or.inl hv), fun z hz => ?_⟩
      rcases (hAt' i z).mp hz with hzf | ⟨rfl, _⟩
      · exact huniq z hzf
      · exact False.elim (zf_not_mem_self E hNE hM i hik)
    · refine ⟨y, (hAt' i y).mpr (Or.inr ⟨rfl, rfl⟩), fun z hz => ?_⟩
      rcases (hAt' i z).mp hz with ⟨q, hqf, hqop⟩ | ⟨_, rfl⟩
      · obtain ⟨x, _, hxk, hqop2⟩ := hf.2 q hqf
        obtain ⟨rfl, _⟩ := orderedPair_inj E hNE hM hqop hqop2
        exact False.elim (zf_not_mem_self E hNE hM i hxk)
      · rfl
  · intro q hqf'
    rcases (hf'Mem q).mp hqf' with hqf | rfl
    · obtain ⟨x, v, hxk, hqop⟩ := hf.2 q hqf
      exact ⟨x, v, (succObj_spec E hNE hM k x).mpr (Or.inl hxk), hqop⟩
    · exact ⟨k, y, (succObj_spec E hNE hM k k).mpr (Or.inr rfl), hpk⟩
  · intro i v hik
    rw [hAt' i v]
    exact ⟨fun h => h.elim id (fun ⟨rfl, _⟩ => False.elim (zf_not_mem_self E hNE hM i hik)), Or.inl⟩

private theorem add_zero {a : V} (ha : NatObject E a) :
    PalomarZF207History.Add E a (emptyObj E hNE hM) a := by
  have hEmpF : FunctionOn E (emptyObj E hNE hM) (emptyObj E hNE hM) :=
    ⟨fun x hx => False.elim (emptyObj_spec E hNE hM x hx),
     fun p hp => False.elim (emptyObj_spec E hNE hM p hp)⟩
  obtain ⟨f, hfOn, _, hfAt0⟩ := functionOn_extend E hNE hM (natObject_empty E hNE hM) hEmpF a
  refine ⟨ha, natObject_empty E hNE hM, ha, emptyObj E hNE hM, succObj E hNE hM (emptyObj E hNE hM), f,
    emptyObj_spec E hNE hM, succObj_spec E hNE hM _, hfOn, hfAt0, hfAt0, ?_,
    fun i hi => False.elim (emptyObj_spec E hNE hM i hi)⟩
  intro i x hi hat
  have hi0 : i = emptyObj E hNE hM := ((succObj_spec E hNE hM _ i).mp hi).elim
    (fun h => False.elim (emptyObj_spec E hNE hM i h)) id
  subst hi0
  obtain ⟨u, _, huniq⟩ := hfOn.1 _ hi
  have hxa : x = a := (huniq x hat).trans (huniq a hfAt0).symm
  exact hxa ▸ ha

private theorem add_succ_step {a b c : V} (hab : PalomarZF207History.Add E a b c) :
    PalomarZF207History.Add E a (succObj E hNE hM b) (succObj E hNE hM c) := by
  obtain ⟨ha, hb, hc, z, dom, f, hz, hdom, hfOn, hf0, hfb, hfNat, hfStep⟩ := hab
  have hdomEq : dom = succObj E hNE hM b := succ_unique E hNE hM hdom (succObj_spec E hNE hM b)
  subst hdomEq
  obtain ⟨f', hf'On, hf'Old, hf'New⟩ := functionOn_extend E hNE hM (natObject_succ E hNE hM hb) hfOn (succObj E hNE hM c)
  have h0Mem : E z (succObj E hNE hM b) := by
    have hzEq : z = emptyObj E hNE hM := empty_unique E hNE hM hz (emptyObj_spec E hNE hM)
    subst hzEq
    exact (succObj_spec E hNE hM b _).mpr (omega_zero_le E hNE hM b hb)
  have hbMem : E b (succObj E hNE hM b) := (succObj_spec E hNE hM b b).mpr (Or.inr rfl)
  refine ⟨ha, natObject_succ E hNE hM hb, natObject_succ E hNE hM hc,
    z, succObj E hNE hM (succObj E hNE hM b), f',
    hz, succObj_spec E hNE hM _, hf'On, (hf'Old z a h0Mem).mpr hf0, hf'New, ?_, ?_⟩
  · intro i x hi hat
    rcases (succObj_spec E hNE hM _ i).mp hi with hid | rfl
    · exact hfNat i x hid ((hf'Old i x hid).mp hat)
    · obtain ⟨u, _, huniq⟩ := hf'On.1 _ hi
      have hx : x = succObj E hNE hM c := (huniq x hat).trans (huniq _ hf'New).symm
      exact hx ▸ natObject_succ E hNE hM hc
  · intro i hi
    rcases (succObj_spec E hNE hM b i).mp hi with hib | rfl
    · obtain ⟨j, x, y, hij, hix, hjy, hxy⟩ := hfStep i hib
      have hjEq : j = succObj E hNE hM i := succ_unique E hNE hM hij (succObj_spec E hNE hM i)
      have hjMem : E j (succObj E hNE hM b) := by
        subst hjEq
        rcases omega_trichotomy E hNE hM b hb (succObj E hNE hM i) (natObject_succ E hNE hM (omega_trans E hNE hM hb hib)) with hlt | hEq | hgt
        · exact (succObj_spec E hNE hM b _).mpr (Or.inl hlt)
        · exact (succObj_spec E hNE hM b _).mpr (Or.inr hEq)
        · rcases (succObj_spec E hNE hM i b).mp hgt with hbi | hEq2
          · exact False.elim (zf_not_cycle2 E hNE hM i b ⟨hib, hbi⟩)
          · exact False.elim (zf_not_mem_self E hNE hM b (hEq2 ▸ hib))
      exact ⟨j, x, y, hij, (hf'Old i x ((succObj_spec E hNE hM b i).mpr (Or.inl hib))).mpr hix,
        (hf'Old j y hjMem).mpr hjy, hxy⟩
    · exact ⟨succObj E hNE hM i, c, succObj E hNE hM c, succObj_spec E hNE hM i,
        (hf'Old i c hbMem).mpr hfb, hf'New, succObj_spec E hNE hM c⟩

private theorem add_exists {a b : V} (ha : NatObject E a) (hb : NatObject E b) :
    ∃ c, PalomarZF207History.Add E a b c := by
  let body : Formula := .ex (fAdd 2 1 0)
  have hbd : Bound body 2 := bound_fAdd (by omega) (by omega) (by omega)
  have h := omega_ind E hNE hM 1 body hbd (fun _ => a)
    ⟨a, by simpa [eval_fAdd, pushValue] using add_zero E hNE hM ha⟩
    (fun k _ ⟨c, hc⟩ => by
      simp only [body, eval, eval_fAdd, pushValue] at hc ⊢
      exact ⟨succObj E hNE hM c, add_succ_step E hNE hM hc⟩)
  simpa [body, eval, eval_fAdd, pushValue] using h b hb

private theorem add_unique {a b c1 c2 : V}
    (h1 : PalomarZF207History.Add E a b c1) (h2 : PalomarZF207History.Add E a b c2) : c1 = c2 := by
  obtain ⟨_, hb, _, z1, d1, f1, hz1, hd1, hf1On, hf10, hf1b, _, hf1Step⟩ := h1
  obtain ⟨_, _, _, z2, d2, f2, hz2, hd2, hf2On, hf20, hf2b, _, hf2Step⟩ := h2
  have hzEq : z1 = z2 := empty_unique E hNE hM hz1 hz2; subst hzEq
  have hdEq : d1 = d2 := succ_unique E hNE hM hd1 hd2; subst hdEq
  -- By omega_ind on i: E i d1 → ∀ x1 x2, At f1 i x1 → At f2 i x2 → x1 = x2
  let body : Formula := .imp (.mem 0 1) (.all (.all (.imp (fAt 4 2 1) (.imp (fAt 5 2 0) (.eq 1 0)))))
  have hbd : Bound body 4 :=
    ⟨⟨by omega, by omega⟩, ⟨bound_fAt (by omega) (by omega) (by omega), bound_fAt (by omega) (by omega) (by omega), by omega, by omega⟩⟩
  let ps : Nat → V := fun i => match i with | 0 => d1 | 1 => f1 | _ => f2
  have hEq := omega_ind E hNE hM 3 body hbd ps
    (fun hi0 x1 x2 h1x h2x => by
      simp only [eval_fAt, pushValue, ps] at h1x h2x
      have hz0 : z1 = emptyObj E hNE hM := empty_unique E hNE hM hz1 (emptyObj_spec E hNE hM)
      subst hz0
      obtain ⟨u1, _, hu1⟩ := hf1On.1 _ hi0
      obtain ⟨u2, _, hu2⟩ := hf2On.1 _ hi0
      have hx1 : x1 = a := (hu1 x1 h1x).trans (hu1 a hf10).symm
      have hx2 : x2 = a := (hu2 x2 h2x).trans (hu2 a hf20).symm
      exact hx1.trans hx2.symm)
    (fun i hi ih hi' x1 x2 h1x h2x => by
      simp only [body, eval, eval_fAt, pushValue, ps] at ih h1x h2x ⊢
      have hib : E i b := by
        rcases (hd1 (succObj E hNE hM i)).mp hi' with hlt | heq
        · exact omega_mem_trans E hNE hM b hb i (succObj E hNE hM i) ((succObj_spec E hNE hM i i).mpr (Or.inr rfl)) hlt
        · exact heq ▸ (succObj_spec E hNE hM i i).mpr (Or.inr rfl)
      obtain ⟨j1, u1, v1, hij1, hf1u, hf1v, hsv1⟩ := hf1Step i hib
      obtain ⟨j2, u2, v2, hij2, hf2u, hf2v, hsv2⟩ := hf2Step i hib
      have hj1 : j1 = succObj E hNE hM i := succ_unique E hNE hM hij1 (succObj_spec E hNE hM i)
      have hj2 : j2 = succObj E hNE hM i := succ_unique E hNE hM hij2 (succObj_spec E hNE hM i)
      subst hj1; subst hj2
      have huEq : u1 = u2 := ih ((hd1 i).mpr (Or.inl hib)) u1 u2 hf1u hf2u
      subst huEq
      have hvEq : v1 = v2 := succ_unique E hNE hM hsv1 hsv2
      obtain ⟨_, _, hu1⟩ := hf1On.1 _ hi'
      obtain ⟨_, _, hu2⟩ := hf2On.1 _ hi'
      have hx1 : x1 = v1 := (hu1 x1 h1x).trans (hu1 v1 hf1v).symm
      have hx2 : x2 = v2 := (hu2 x2 h2x).trans (hu2 v2 hf2v).symm
      exact hx1.trans (hvEq.trans hx2.symm))
  have hFin := hEq b hb
  simp only [body, eval, eval_fAt, pushValue, ps] at hFin
  exact hFin ((hd1 b).mpr (Or.inr rfl)) c1 c2 hf1b hf2b

private theorem mul_zero {a : V} (ha : NatObject E a) :
    PalomarZF207History.Mul E a (emptyObj E hNE hM) (emptyObj E hNE hM) := by
  have hEmpF : FunctionOn E (emptyObj E hNE hM) (emptyObj E hNE hM) :=
    ⟨fun x hx => False.elim (emptyObj_spec E hNE hM x hx),
     fun p hp => False.elim (emptyObj_spec E hNE hM p hp)⟩
  obtain ⟨f, hfOn, _, hfAt0⟩ := functionOn_extend E hNE hM (natObject_empty E hNE hM) hEmpF (emptyObj E hNE hM)
  refine ⟨ha, natObject_empty E hNE hM, natObject_empty E hNE hM, emptyObj E hNE hM, succObj E hNE hM (emptyObj E hNE hM), f,
    emptyObj_spec E hNE hM, succObj_spec E hNE hM _, hfOn, hfAt0, hfAt0, ?_,
    fun i hi => False.elim (emptyObj_spec E hNE hM i hi)⟩
  intro i x hi hat
  have hi0 : i = emptyObj E hNE hM := ((succObj_spec E hNE hM _ i).mp hi).elim
    (fun h => False.elim (emptyObj_spec E hNE hM i h)) id
  subst hi0
  obtain ⟨u, _, huniq⟩ := hfOn.1 _ hi
  have hx0 : x = emptyObj E hNE hM := (huniq x hat).trans (huniq _ hfAt0).symm
  exact hx0 ▸ natObject_empty E hNE hM

private theorem mul_succ_step {a b p c : V}
    (hm : PalomarZF207History.Mul E a b p) (ha : PalomarZF207History.Add E p a c) :
    PalomarZF207History.Mul E a (succObj E hNE hM b) c := by
  obtain ⟨haN, hbN, hpN, z, dom, f, hz, hdom, hfOn, hf0, hfb, hfNat, hfStep⟩ := hm
  have hcN : NatObject E c := ha.2.2.1
  have hdomEq : dom = succObj E hNE hM b := succ_unique E hNE hM hdom (succObj_spec E hNE hM b)
  subst hdomEq
  obtain ⟨f', hf'On, hf'Old, hf'New⟩ := functionOn_extend E hNE hM (natObject_succ E hNE hM hbN) hfOn c
  have h0Mem : E z (succObj E hNE hM b) := by
    have hzEq : z = emptyObj E hNE hM := empty_unique E hNE hM hz (emptyObj_spec E hNE hM)
    subst hzEq
    exact (succObj_spec E hNE hM b _).mpr (omega_zero_le E hNE hM b hbN)
  have hbMem : E b (succObj E hNE hM b) := (succObj_spec E hNE hM b b).mpr (Or.inr rfl)
  refine ⟨haN, natObject_succ E hNE hM hbN, hcN,
    z, succObj E hNE hM (succObj E hNE hM b), f',
    hz, succObj_spec E hNE hM _, hf'On, (hf'Old z z h0Mem).mpr hf0, hf'New, ?_, ?_⟩
  · intro i x hi hat
    rcases (succObj_spec E hNE hM _ i).mp hi with hid | rfl
    · exact hfNat i x hid ((hf'Old i x hid).mp hat)
    · obtain ⟨u, _, huniq⟩ := hf'On.1 _ hi
      have hx : x = c := (huniq x hat).trans (huniq c hf'New).symm
      exact hx ▸ hcN
  · intro i hi
    rcases (succObj_spec E hNE hM b i).mp hi with hib | rfl
    · obtain ⟨j, x, y, hij, hix, hjy, hxy⟩ := hfStep i hib
      have hjEq : j = succObj E hNE hM i := succ_unique E hNE hM hij (succObj_spec E hNE hM i)
      have hjMem : E j (succObj E hNE hM b) := by
        subst hjEq
        rcases omega_trichotomy E hNE hM b hbN (succObj E hNE hM i) (natObject_succ E hNE hM (omega_trans E hNE hM hbN hib)) with hlt | hEq | hgt
        · exact (succObj_spec E hNE hM b _).mpr (Or.inl hlt)
        · exact (succObj_spec E hNE hM b _).mpr (Or.inr hEq)
        · rcases (succObj_spec E hNE hM i b).mp hgt with hbi | hEq2
          · exact False.elim (zf_not_cycle2 E hNE hM i b ⟨hib, hbi⟩)
          · exact False.elim (zf_not_mem_self E hNE hM b (hEq2 ▸ hib))
      exact ⟨j, x, y, hij, (hf'Old i x ((succObj_spec E hNE hM b i).mpr (Or.inl hib))).mpr hix,
        (hf'Old j y hjMem).mpr hjy, hxy⟩
    · exact ⟨succObj E hNE hM i, p, c, succObj_spec E hNE hM i,
        (hf'Old i p hbMem).mpr hfb, hf'New, ha⟩

private theorem mul_exists {a b : V} (ha : NatObject E a) (hb : NatObject E b) :
    ∃ c, PalomarZF207History.Mul E a b c := by
  let body : Formula := .ex (fMul 2 1 0)
  have hbd : Bound body 2 := bound_fMul (by omega) (by omega) (by omega)
  have h := omega_ind E hNE hM 1 body hbd (fun _ => a)
    ⟨emptyObj E hNE hM, by simpa [eval_fMul, pushValue] using mul_zero E hNE hM ha⟩
    (fun k _ ⟨p, hp⟩ => by
      simp only [body, eval, eval_fMul, pushValue] at hp ⊢
      obtain ⟨c, hc⟩ := add_exists E hNE hM hp.2.2.1 ha
      exact ⟨c, mul_succ_step E hNE hM hp hc⟩)
  simpa [body, eval, eval_fMul, pushValue] using h b hb

private theorem mul_unique {a b c1 c2 : V}
    (h1 : PalomarZF207History.Mul E a b c1) (h2 : PalomarZF207History.Mul E a b c2) : c1 = c2 := by
  obtain ⟨_, hb, _, z1, d1, f1, hz1, hd1, hf1On, hf10, hf1b, _, hf1Step⟩ := h1
  obtain ⟨_, _, _, z2, d2, f2, hz2, hd2, hf2On, hf20, hf2b, _, hf2Step⟩ := h2
  have hzEq : z1 = z2 := empty_unique E hNE hM hz1 hz2; subst hzEq
  have hdEq : d1 = d2 := succ_unique E hNE hM hd1 hd2; subst hdEq
  let body : Formula := .imp (.mem 0 1) (.all (.all (.imp (fAt 4 2 1) (.imp (fAt 5 2 0) (.eq 1 0)))))
  have hbd : Bound body 4 :=
    ⟨⟨by omega, by omega⟩, ⟨bound_fAt (by omega) (by omega) (by omega), bound_fAt (by omega) (by omega) (by omega), by omega, by omega⟩⟩
  let ps : Nat → V := fun i => match i with | 0 => d1 | 1 => f1 | _ => f2
  have hEq := omega_ind E hNE hM 3 body hbd ps
    (fun hi0 x1 x2 h1x h2x => by
      simp only [eval_fAt, pushValue, ps] at h1x h2x
      have hz0 : z1 = emptyObj E hNE hM := empty_unique E hNE hM hz1 (emptyObj_spec E hNE hM)
      subst hz0
      obtain ⟨_, _, hu1⟩ := hf1On.1 _ hi0
      obtain ⟨_, _, hu2⟩ := hf2On.1 _ hi0
      exact ((hu1 x1 h1x).trans (hu1 _ hf10).symm).trans ((hu2 x2 h2x).trans (hu2 _ hf20).symm).symm)
    (fun i hi ih hi' x1 x2 h1x h2x => by
      simp only [body, eval, eval_fAt, pushValue, ps] at ih h1x h2x ⊢
      have hib : E i b := by
        rcases (hd1 (succObj E hNE hM i)).mp hi' with hlt | heq
        · exact omega_mem_trans E hNE hM b hb i (succObj E hNE hM i) ((succObj_spec E hNE hM i i).mpr (Or.inr rfl)) hlt
        · exact heq ▸ (succObj_spec E hNE hM i i).mpr (Or.inr rfl)
      obtain ⟨j1, u1, v1, hij1, hf1u, hf1v, hav1⟩ := hf1Step i hib
      obtain ⟨j2, u2, v2, hij2, hf2u, hf2v, hav2⟩ := hf2Step i hib
      have hj1 : j1 = succObj E hNE hM i := succ_unique E hNE hM hij1 (succObj_spec E hNE hM i)
      have hj2 : j2 = succObj E hNE hM i := succ_unique E hNE hM hij2 (succObj_spec E hNE hM i)
      subst hj1; subst hj2
      have huEq : u1 = u2 := ih ((hd1 i).mpr (Or.inl hib)) u1 u2 hf1u hf2u
      subst huEq
      have hvEq : v1 = v2 := add_unique E hNE hM hav1 hav2
      obtain ⟨_, _, hu1⟩ := hf1On.1 _ hi'
      obtain ⟨_, _, hu2⟩ := hf2On.1 _ hi'
      exact ((hu1 x1 h1x).trans (hu1 v1 hf1v).symm).trans (hvEq.trans ((hu2 x2 h2x).trans (hu2 v2 hf2v).symm).symm))
  have hFin := hEq b hb
  simp only [body, eval, eval_fAt, pushValue, ps] at hFin
  exact hFin ((hd1 b).mpr (Or.inr rfl)) c1 c2 hf1b hf2b

private noncomputable def natObj : Nat → V
  | 0 => emptyObj E hNE hM
  | n + 1 => succObj E hNE hM (natObj n)

private theorem natObj_natObj : ∀ n : Nat, NatObject E (natObj E hNE hM n)
  | 0 => natObject_empty E hNE hM
  | n + 1 => natObject_succ E hNE hM (natObj_natObj n)

private theorem numeral_iff_natObj : ∀ (n : Nat) {x : V}, Numeral E n x ↔ x = natObj E hNE hM n
  | 0, x => ⟨fun h => empty_unique E hNE hM h (emptyObj_spec E hNE hM), fun h => h ▸ emptyObj_spec E hNE hM⟩
  | n + 1, x => ⟨fun ⟨y, hy, hs⟩ => succ_unique E hNE hM hs (((numeral_iff_natObj n).mp hy) ▸ succObj_spec E hNE hM _),
      fun h => ⟨natObj E hNE hM n, (numeral_iff_natObj n).mpr rfl, h ▸ succObj_spec E hNE hM _⟩⟩

/-! #### `NatV` Total Arithmetic Operations & Algebraic Laws -/

private abbrev NatV {V : Type} (E : V → V → Prop) := { x : V // NatObject E x }

private noncomputable def zeroV : NatV E := ⟨emptyObj E hNE hM, natObject_empty E hNE hM⟩
private noncomputable def succV (a : NatV E) : NatV E := ⟨succObj E hNE hM a.val, natObject_succ E hNE hM a.property⟩
private noncomputable def numV : Nat → NatV E
  | 0 => zeroV E hNE hM
  | n + 1 => succV E hNE hM (numV n)

private theorem numV_val (n : Nat) : (numV E hNE hM n).val = natObj E hNE hM n := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg (succObj E hNE hM) ih

private noncomputable def addV (a b : NatV E) : NatV E :=
  ⟨Classical.choose (add_exists E hNE hM a.property b.property),
   (Classical.choose_spec (add_exists E hNE hM a.property b.property)).2.2.1⟩

private theorem addV_spec (a b : NatV E) : PalomarZF207History.Add E a.val b.val (addV E hNE hM a b).val :=
  Classical.choose_spec (add_exists E hNE hM a.property b.property)

private theorem addV_eq_of_add {a b c : NatV E} (h : PalomarZF207History.Add E a.val b.val c.val) :
    addV E hNE hM a b = c :=
  Subtype.ext (add_unique E hNE hM (addV_spec E hNE hM a b) h)

private noncomputable def mulV (a b : NatV E) : NatV E :=
  ⟨Classical.choose (mul_exists E hNE hM a.property b.property),
   (Classical.choose_spec (mul_exists E hNE hM a.property b.property)).2.2.1⟩

private theorem mulV_spec (a b : NatV E) : PalomarZF207History.Mul E a.val b.val (mulV E hNE hM a b).val :=
  Classical.choose_spec (mul_exists E hNE hM a.property b.property)

private theorem mulV_eq_of_mul {a b c : NatV E} (h : PalomarZF207History.Mul E a.val b.val c.val) :
    mulV E hNE hM a b = c :=
  Subtype.ext (mul_unique E hNE hM (mulV_spec E hNE hM a b) h)

private def leV (a b : NatV E) : Prop := E a.val b.val ∨ a = b

private theorem leV_refl (a : NatV E) : leV E a a := Or.inr rfl
private theorem leV_trans {a b c : NatV E} (h1 : leV E a b) (h2 : leV E b c) : leV E a c := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (omega_mem_trans E hNE hM c.val c.property a.val b.val h1 h2)
    · exact Or.inl h1
  · exact h2
private theorem zeroV_le (a : NatV E) : leV E (zeroV E hNE hM) a :=
  (omega_zero_le E hNE hM a.val a.property).elim Or.inl (fun h => Or.inr (Subtype.ext h))

private theorem addV_zero (a : NatV E) : addV E hNE hM a (zeroV E hNE hM) = a :=
  addV_eq_of_add E hNE hM (add_zero E hNE hM a.property)

private theorem addV_succ (a b : NatV E) : addV E hNE hM a (succV E hNE hM b) = succV E hNE hM (addV E hNE hM a b) :=
  addV_eq_of_add E hNE hM (add_succ_step E hNE hM (addV_spec E hNE hM a b))

private theorem mulV_zero (a : NatV E) : mulV E hNE hM a (zeroV E hNE hM) = zeroV E hNE hM :=
  mulV_eq_of_mul E hNE hM (mul_zero E hNE hM a.property)

private theorem mulV_succ (a b : NatV E) : mulV E hNE hM a (succV E hNE hM b) = addV E hNE hM (mulV E hNE hM a b) a :=
  mulV_eq_of_mul E hNE hM (mul_succ_step E hNE hM (mulV_spec E hNE hM a b) (addV_spec E hNE hM (mulV E hNE hM a b) a))

private theorem addV_zero_left (a : NatV E) : addV E hNE hM (zeroV E hNE hM) a = a := by
  let body : Formula := fAdd 1 0 0
  have hbd : Bound body 2 := bound_fAdd (by omega) (by omega) (by omega)
  have h := omega_ind E hNE hM 1 body hbd (fun _ => emptyObj E hNE hM)
    (by simpa [body, eval_fAdd, pushValue] using add_zero E hNE hM (natObject_empty E hNE hM))
    (fun k _ ih => by simp only [body, eval_fAdd, pushValue] at ih ⊢; exact add_succ_step E hNE hM ih)
  have ha := h a.val a.property
  simp only [body, eval_fAdd, pushValue] at ha
  exact addV_eq_of_add E hNE hM ha

private theorem addV_succ_left (a b : NatV E) :
    addV E hNE hM (succV E hNE hM a) b = succV E hNE hM (addV E hNE hM a b) := by
  let body : Formula := .all (.imp (fAdd 2 1 0) (.ex (.and (fSucc 1 0) (fAdd 4 2 0))))
  have hbd : Bound body 3 := ⟨bound_fAdd (by omega) (by omega) (by omega), ⟨bound_fSucc (by omega) (by omega), bound_fAdd (by omega) (by omega) (by omega)⟩⟩
  let ps : Nat → V := fun i => match i with | 0 => a.val | _ => (succV E hNE hM a).val
  have h := omega_ind E hNE hM 2 body hbd ps
    (fun c0 hc0 => by
      simp only [eval_fAdd, pushValue, ps] at hc0
      have heq : c0 = a.val := add_unique E hNE hM hc0 (add_zero E hNE hM a.property)
      subst heq
      refine ⟨succObj E hNE hM a.val, ?_⟩
      simp only [eval, eval_fSucc, eval_fAdd, pushValue, ps]
      exact ⟨succObj_spec E hNE hM a.val, add_zero E hNE hM (succV E hNE hM a).property⟩)
    (fun k hk ih c' hc' => by
      simp only [body, eval, eval_fAdd, eval_fSucc, pushValue, ps] at ih hc' ⊢
      let kv : NatV E := ⟨k, hk⟩
      have hc'Eq : c' = (succV E hNE hM (addV E hNE hM a kv)).val :=
        add_unique E hNE hM hc' (add_succ_step E hNE hM (addV_spec E hNE hM a kv))
      subst hc'Eq
      obtain ⟨d0, hd0s, hd0a⟩ := ih _ (addV_spec E hNE hM a kv)
      have hd0Eq : d0 = (succV E hNE hM (addV E hNE hM a kv)).val :=
        succ_unique E hNE hM hd0s (succObj_spec E hNE hM _)
      rw [hd0Eq] at hd0a
      exact ⟨succObj E hNE hM _, succObj_spec E hNE hM _, add_succ_step E hNE hM hd0a⟩)
  have hb := h b.val b.property
  simp only [body, eval, eval_fAdd, eval_fSucc, pushValue, ps] at hb
  obtain ⟨c', hc's, hc'a⟩ := hb _ (addV_spec E hNE hM a b)
  have hc'Eq : c' = (succV E hNE hM (addV E hNE hM a b)).val := succ_unique E hNE hM hc's (succObj_spec E hNE hM _)
  exact addV_eq_of_add E hNE hM (hc'Eq ▸ hc'a)

private theorem addV_comm (a b : NatV E) : addV E hNE hM a b = addV E hNE hM b a := by
  let body : Formula := .all (.imp (fAdd 2 1 0) (fAdd 1 2 0))
  have hbd : Bound body 2 := ⟨bound_fAdd (by omega) (by omega) (by omega), bound_fAdd (by omega) (by omega) (by omega)⟩
  have h := omega_ind E hNE hM 1 body hbd (fun _ => a.val)
    (fun c0 hc0 => by
      simp only [eval_fAdd, pushValue] at hc0 ⊢
      have heq : c0 = a.val := add_unique E hNE hM hc0 (add_zero E hNE hM a.property)
      subst heq
      have hz := addV_spec E hNE hM (zeroV E hNE hM) a
      rw [addV_zero_left] at hz; exact hz)
    (fun k hk ih c' hc' => by
      simp only [body, eval, eval_fAdd, pushValue] at ih hc' ⊢
      let kv : NatV E := ⟨k, hk⟩
      have hc'Eq : c' = (succV E hNE hM (addV E hNE hM a kv)).val :=
        add_unique E hNE hM hc' (add_succ_step E hNE hM (addV_spec E hNE hM a kv))
      subst hc'Eq
      have hih : addV E hNE hM kv a = addV E hNE hM a kv :=
        addV_eq_of_add E hNE hM (ih _ (addV_spec E hNE hM a kv))
      have hstep : addV E hNE hM (succV E hNE hM kv) a = succV E hNE hM (addV E hNE hM a kv) := by
        rw [addV_succ_left, hih]
      exact hstep ▸ addV_spec E hNE hM (succV E hNE hM kv) a)
  have hb := h b.val b.property
  simp only [body, eval, eval_fAdd, pushValue] at hb
  exact (addV_eq_of_add E hNE hM (hb _ (addV_spec E hNE hM a b))).symm

private theorem addV_assoc (a b c : NatV E) :
    addV E hNE hM (addV E hNE hM a b) c = addV E hNE hM a (addV E hNE hM b c) := by
  let body : Formula := .all (.all (.imp (fAdd 5 2 1) (.imp (fAdd 4 2 0) (fAdd 3 0 1))))
  have hbd : Bound body 4 := ⟨bound_fAdd (by omega) (by omega) (by omega), bound_fAdd (by omega) (by omega) (by omega), bound_fAdd (by omega) (by omega) (by omega)⟩
  let ps : Nat → V := fun i => match i with | 0 => a.val | 1 => b.val | _ => (addV E hNE hM a b).val
  have h := omega_ind E hNE hM 3 body hbd ps
    (fun abc0 bc0 h1 h2 => by
      simp only [eval_fAdd, pushValue, ps] at h1 h2 ⊢
      have heq1 : abc0 = (addV E hNE hM a b).val := add_unique E hNE hM h1 (add_zero E hNE hM (addV E hNE hM a b).property)
      have heq2 : bc0 = b.val := add_unique E hNE hM h2 (add_zero E hNE hM b.property)
      subst heq1; subst heq2; exact addV_spec E hNE hM a b)
    (fun k hk ih abc' bc' h1 h2 => by
      simp only [body, eval, eval_fAdd, pushValue, ps] at ih h1 h2 ⊢
      let kv : NatV E := ⟨k, hk⟩
      have heq1 : abc' = (succV E hNE hM (addV E hNE hM (addV E hNE hM a b) kv)).val :=
        add_unique E hNE hM h1 (add_succ_step E hNE hM (addV_spec E hNE hM _ kv))
      have heq2 : bc' = (succV E hNE hM (addV E hNE hM b kv)).val :=
        add_unique E hNE hM h2 (add_succ_step E hNE hM (addV_spec E hNE hM b kv))
      subst heq1; subst heq2
      exact add_succ_step E hNE hM (ih _ _ (addV_spec E hNE hM _ kv) (addV_spec E hNE hM b kv)))
  have hc := h c.val c.property
  simp only [body, eval, eval_fAdd, pushValue, ps] at hc
  exact (addV_eq_of_add E hNE hM (hc _ _ (addV_spec E hNE hM _ c) (addV_spec E hNE hM b c))).symm

private theorem leV_addV_left (a b : NatV E) : leV E a (addV E hNE hM a b) := by
  let body : Formula := .all (.imp (fAdd 2 1 0) (.or (.mem 2 0) (.eq 2 0)))
  have hbd : Bound body 2 := ⟨bound_fAdd (by omega) (by omega) (by omega), ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  have h := omega_ind E hNE hM 1 body hbd (fun _ => a.val)
    (fun c0 hc0 => by
      simp only [eval_fAdd, pushValue] at hc0
      exact Or.inr (add_unique E hNE hM (add_zero E hNE hM a.property) hc0))
    (fun k hk ih c' hc' => by
      simp only [body, eval, eval_fAdd, pushValue] at ih hc' ⊢
      let kv : NatV E := ⟨k, hk⟩
      have hc'Eq : c' = (succV E hNE hM (addV E hNE hM a kv)).val :=
        add_unique E hNE hM hc' (add_succ_step E hNE hM (addV_spec E hNE hM a kv))
      subst hc'Eq
      exact Or.inl ((succObj_spec E hNE hM _ a.val).mpr (ih _ (addV_spec E hNE hM a kv))))
  have hb := h b.val b.property
  simp only [body, eval, eval_fAdd, pushValue] at hb
  rcases hb _ (addV_spec E hNE hM a b) with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr (Subtype.ext heq)

private theorem leV_addV_right (a b : NatV E) : leV E b (addV E hNE hM a b) := by
  rw [addV_comm]; exact leV_addV_left E hNE hM b a

private theorem mulV_two_eq_add (x : NatV E) :
    mulV E hNE hM (numV E hNE hM 2) x = addV E hNE hM x x := by
  let body : Formula := .all (.imp (fAdd 1 1 0) (fMul 2 1 0))
  have hbd : Bound body 2 := ⟨bound_fAdd (by omega) (by omega) (by omega), bound_fMul (by omega) (by omega) (by omega)⟩
  have h := omega_ind E hNE hM 1 body hbd (fun _ => (numV E hNE hM 2).val)
    (fun xx0 h0 => by
      simp only [eval_fAdd, eval_fMul, pushValue] at h0 ⊢
      have heq : xx0 = (zeroV E hNE hM).val := add_unique E hNE hM h0 (add_zero E hNE hM (zeroV E hNE hM).property)
      subst heq; exact mul_zero E hNE hM (numV E hNE hM 2).property)
    (fun k hk ih xx' hxx' => by
      simp only [body, eval, eval_fAdd, eval_fMul, pushValue] at ih hxx' ⊢
      let kv : NatV E := ⟨k, hk⟩
      have hih : mulV E hNE hM (numV E hNE hM 2) kv = addV E hNE hM kv kv :=
        mulV_eq_of_mul E hNE hM (ih _ (addV_spec E hNE hM kv kv))
      have hEq1 : addV E hNE hM (succV E hNE hM kv) (succV E hNE hM kv) =
          addV E hNE hM (addV E hNE hM kv kv) (numV E hNE hM 2) := by
        rw [addV_succ, addV_succ_left, numV, numV, numV, addV_succ, addV_succ, addV_zero]
      have hEq2 : mulV E hNE hM (numV E hNE hM 2) (succV E hNE hM kv) =
          addV E hNE hM (succV E hNE hM kv) (succV E hNE hM kv) := by
        rw [mulV_succ, hih, hEq1]
      have hxxEq : xx' = (addV E hNE hM (succV E hNE hM kv) (succV E hNE hM kv)).val :=
        add_unique E hNE hM hxx' (addV_spec E hNE hM (succV E hNE hM kv) (succV E hNE hM kv))
      subst hxxEq
      exact hEq2 ▸ mulV_spec E hNE hM (numV E hNE hM 2) (succV E hNE hM kv))
  have hx := h x.val x.property
  simp only [body, eval, eval_fAdd, eval_fMul, pushValue] at hx
  exact mulV_eq_of_mul E hNE hM (hx _ (addV_spec E hNE hM x x))

private theorem mulV_two_inj {x y : NatV E}
    (h : mulV E hNE hM (numV E hNE hM 2) x = mulV E hNE hM (numV E hNE hM 2) y) : x = y := by
  have hMono : ∀ b : NatV E, ∀ a : NatV E, E a.val b.val →
      E (mulV E hNE hM (numV E hNE hM 2) a).val (mulV E hNE hM (numV E hNE hM 2) b).val := by
    let body : Formula := .all (.all (.all (.imp (.mem 2 3) (.imp (fMul 4 2 1) (.imp (fMul 4 3 0) (.mem 1 0))))))
    have hbd : Bound body 2 := ⟨⟨by omega, by omega⟩, bound_fMul (by omega) (by omega) (by omega), bound_fMul (by omega) (by omega) (by omega), by omega, by omega⟩
    have hm := omega_ind E hNE hM 1 body hbd (fun _ => (numV E hNE hM 2).val)
      (fun a _ _ ha0 _ _ => False.elim (emptyObj_spec E hNE hM a ha0))
      (fun k hk ih a u v hak' hu hv => by
        simp only [body, eval, eval_fMul, pushValue] at ih hu hv ⊢
        let kv : NatV E := ⟨k, hk⟩
        have hstep : mulV E hNE hM (numV E hNE hM 2) (succV E hNE hM kv) =
            succV E hNE hM (succV E hNE hM (mulV E hNE hM (numV E hNE hM 2) kv)) := by
          rw [mulV_succ, numV, numV, numV, addV_succ, addV_succ, addV_zero]
        have hvEq : v = (succV E hNE hM (succV E hNE hM (mulV E hNE hM (numV E hNE hM 2) kv))).val :=
          mul_unique E hNE hM hv (hstep ▸ mulV_spec E hNE hM (numV E hNE hM 2) (succV E hNE hM kv))
        subst hvEq
        rcases (succObj_spec E hNE hM k a).mp hak' with hak | rfl
        · have huvk : E u (mulV E hNE hM (numV E hNE hM 2) kv).val := ih a u _ hak hu (mulV_spec E hNE hM _ kv)
          exact (succObj_spec E hNE hM _ u).mpr (Or.inl ((succObj_spec E hNE hM _ u).mpr (Or.inl huvk)))
        · have huvk : u = (mulV E hNE hM (numV E hNE hM 2) kv).val := mul_unique E hNE hM hu (mulV_spec E hNE hM _ kv)
          rw [huvk]
          exact (succObj_spec E hNE hM _ _).mpr (Or.inl ((succObj_spec E hNE hM _ _).mpr (Or.inr rfl))))
    intro b a hab
    have hmb := hm b.val b.property
    simp only [body, eval, eval_fMul, pushValue] at hmb
    exact hmb a.val _ _ hab (mulV_spec E hNE hM _ a) (mulV_spec E hNE hM _ b)
  rcases omega_trichotomy E hNE hM y.val y.property x.val x.property with hlt | heq | hgt
  · exact False.elim (zf_not_mem_self E hNE hM _ (h ▸ hMono y x hlt))
  · exact Subtype.ext heq
  · exact False.elim (zf_not_mem_self E hNE hM _ (h ▸ hMono x y hgt))

private theorem mulV_zero_left (a : NatV E) : mulV E hNE hM (zeroV E hNE hM) a = zeroV E hNE hM := by
  let body : Formula := fMul 1 0 1
  have hbd : Bound body 2 := bound_fMul (by omega) (by omega) (by omega)
  have h := omega_ind E hNE hM 1 body hbd (fun _ => emptyObj E hNE hM)
    (by simpa [body, eval_fMul, pushValue] using mul_zero E hNE hM (natObject_empty E hNE hM))
    (fun k _ ih => by
      simp only [body, eval_fMul, pushValue] at ih ⊢
      exact mul_succ_step E hNE hM ih (add_zero E hNE hM (natObject_empty E hNE hM)))
  have ha := h a.val a.property
  simp only [body, eval_fMul, pushValue] at ha
  exact mulV_eq_of_mul E hNE hM ha

private theorem mulV_succ_left (a b : NatV E) :
    mulV E hNE hM (succV E hNE hM a) b = addV E hNE hM (mulV E hNE hM a b) b := by
  let body : Formula := .all (.all (.imp (fMul 3 2 1) (.imp (fAdd 1 2 0) (fMul 4 2 0))))
  -- 0=ab+b, 1=ab, 2=b, 3=a, 4=succ a
  have hbd : Bound body 3 := ⟨bound_fMul (by omega) (by omega) (by omega), bound_fAdd (by omega) (by omega) (by omega), bound_fMul (by omega) (by omega) (by omega)⟩
  let ps : Nat → V := fun i => match i with | 0 => a.val | _ => (succV E hNE hM a).val
  have h := omega_ind E hNE hM 2 body hbd ps
    (fun ab0 s0 h1 h2 => by
      simp only [eval_fMul, eval_fAdd, pushValue, ps] at h1 h2 ⊢
      have heq1 : ab0 = (zeroV E hNE hM).val := mul_unique E hNE hM h1 (mul_zero E hNE hM a.property)
      subst heq1
      have heq2 : s0 = (zeroV E hNE hM).val := add_unique E hNE hM h2 (add_zero E hNE hM (zeroV E hNE hM).property)
      subst heq2; exact mul_zero E hNE hM (succV E hNE hM a).property)
    (fun k hk ih ab' s' h1 h2 => by
      simp only [body, eval, eval_fMul, eval_fAdd, pushValue, ps] at ih h1 h2 ⊢
      let kv : NatV E := ⟨k, hk⟩
      have hih : mulV E hNE hM (succV E hNE hM a) kv = addV E hNE hM (mulV E hNE hM a kv) kv :=
        mulV_eq_of_mul E hNE hM (ih _ _ (mulV_spec E hNE hM a kv) (addV_spec E hNE hM _ kv))
      have hEq1 : mulV E hNE hM (succV E hNE hM a) (succV E hNE hM kv) =
          addV E hNE hM (mulV E hNE hM a (succV E hNE hM kv)) (succV E hNE hM kv) := by
        rw [mulV_succ, hih, mulV_succ, addV_succ, addV_succ, addV_assoc, addV_assoc]
        congr 2; rw [addV_comm E hNE hM kv a]
      have hab' : ab' = (mulV E hNE hM a (succV E hNE hM kv)).val :=
        mul_unique E hNE hM h1 (mulV_spec E hNE hM a (succV E hNE hM kv))
      subst hab'
      have hs' : s' = (addV E hNE hM (mulV E hNE hM a (succV E hNE hM kv)) (succV E hNE hM kv)).val :=
        add_unique E hNE hM h2 (addV_spec E hNE hM _ (succV E hNE hM kv))
      subst hs'
      exact hEq1 ▸ mulV_spec E hNE hM (succV E hNE hM a) (succV E hNE hM kv))
  have hb := h b.val b.property
  simp only [body, eval, eval_fMul, eval_fAdd, pushValue, ps] at hb
  exact mulV_eq_of_mul E hNE hM (hb _ _ (mulV_spec E hNE hM a b) (addV_spec E hNE hM _ b))

private theorem half_tri_exists (s : NatV E) :
    ∃ t : NatV E, mulV E hNE hM (numV E hNE hM 2) t = mulV E hNE hM s (succV E hNE hM s) ∧ leV E s t := by
  let body : Formula := .ex (.ex (.ex (.and (fNatObject 2) (.and (fSucc 3 0)
    (.and (fMul 3 0 1) (.and (fMul 4 2 1) (.or (.mem 3 2) (.eq 3 2))))))))
  have hbd : Bound body 2 :=
    ⟨bound_fNatObject (by omega), bound_fSucc (by omega) (by omega), bound_fMul (by omega) (by omega) (by omega),
     bound_fMul (by omega) (by omega) (by omega), ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  have h := omega_ind E hNE hM 1 body hbd (fun _ => (numV E hNE hM 2).val)
    (by
      refine ⟨(zeroV E hNE hM).val, (zeroV E hNE hM).val, (succV E hNE hM (zeroV E hNE hM)).val, ?_⟩
      simp only [eval, eval_fNatObject, eval_fSucc, eval_fMul, pushValue]
      refine ⟨(zeroV E hNE hM).property, succObj_spec E hNE hM _, ?_, mul_zero E hNE hM (numV E hNE hM 2).property, Or.inr rfl⟩
      have h0 := mulV_spec E hNE hM (zeroV E hNE hM) (succV E hNE hM (zeroV E hNE hM))
      rw [mulV_zero_left] at h0; exact h0)
    (fun k hk ih => by
      simp only [body, eval, eval_fNatObject, eval_fSucc, eval_fMul, pushValue] at ih ⊢
      obtain ⟨t0, p0, k1, ht0N, hk1s, hmp0, h2tp0, _⟩ := ih
      let kv : NatV E := ⟨k, hk⟩
      let tv : NatV E := ⟨t0, ht0N⟩
      have hk1Eq : k1 = (succV E hNE hM kv).val := succ_unique E hNE hM hk1s (succObj_spec E hNE hM k)
      subst hk1Eq
      have hmul : mulV E hNE hM (numV E hNE hM 2) tv = mulV E hNE hM kv (succV E hNE hM kv) :=
        Subtype.ext ((mul_unique E hNE hM (mulV_spec E hNE hM _ tv) h2tp0).trans
          (mul_unique E hNE hM hmp0 (mulV_spec E hNE hM kv (succV E hNE hM kv))))
      let s1 := succV E hNE hM kv
      let t' := addV E hNE hM tv s1
      have h2t' : mulV E hNE hM (numV E hNE hM 2) t' = mulV E hNE hM s1 (succV E hNE hM s1) := by
        rw [mulV_two_eq_add]
        have h1 : addV E hNE hM t' t' = addV E hNE hM (addV E hNE hM tv tv) (addV E hNE hM s1 s1) := by
          dsimp only [t']
          rw [addV_assoc, ← addV_assoc E hNE hM s1 tv s1, addV_comm E hNE hM s1 tv, addV_assoc E hNE hM tv s1 s1, ← addV_assoc]
        rw [h1, ← mulV_two_eq_add E hNE hM tv, hmul, mulV_succ, mulV_succ_left]
        dsimp only [s1]
        rw [mulV_succ, mulV_succ, addV_succ, addV_succ, addV_succ_left, addV_succ, addV_succ, addV_succ, addV_assoc, addV_assoc, addV_assoc]
      refine ⟨t'.val, (mulV E hNE hM s1 (succV E hNE hM s1)).val, (succV E hNE hM s1).val,
        t'.property, succObj_spec E hNE hM _, mulV_spec E hNE hM s1 _, h2t' ▸ mulV_spec E hNE hM _ t', ?_⟩
      rcases leV_addV_right E hNE hM tv s1 with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr (congrArg Subtype.val heq))
  have hs := h s.val s.property
  simp only [body, eval, eval_fNatObject, eval_fSucc, eval_fMul, pushValue] at hs
  obtain ⟨t0, p0, s1, ht0N, hs1, hmp0, h2tp0, hle⟩ := hs
  have hs1Eq : s1 = (succV E hNE hM s).val := succ_unique E hNE hM hs1 (succObj_spec E hNE hM s.val)
  subst hs1Eq
  refine ⟨⟨t0, ht0N⟩, ?_, hle.elim Or.inl (fun h => Or.inr (Subtype.ext h))⟩
  exact Subtype.ext ((mul_unique E hNE hM (mulV_spec E hNE hM _ ⟨t0, ht0N⟩) h2tp0).trans
    (mul_unique E hNE hM hmp0 (mulV_spec E hNE hM s (succV E hNE hM s))))

private theorem cantor_exists (a b : NatV E) : ∃ z : NatV E, Cantor E a.val b.val z.val := by
  let s := addV E hNE hM a b
  obtain ⟨t, ht, _⟩ := half_tri_exists E hNE hM s
  let z := addV E hNE hM t b
  have h2z : mulV E hNE hM (numV E hNE hM 2) z =
      addV E hNE hM (mulV E hNE hM s (succV E hNE hM s)) (mulV E hNE hM (numV E hNE hM 2) b) := by
    rw [mulV_two_eq_add, mulV_two_eq_add]
    dsimp only [z]
    have h1 : addV E hNE hM (addV E hNE hM t b) (addV E hNE hM t b) =
        addV E hNE hM (addV E hNE hM t t) (addV E hNE hM b b) := by
      rw [addV_assoc, ← addV_assoc E hNE hM b t b, addV_comm E hNE hM b t, addV_assoc E hNE hM t b b, ← addV_assoc]
    rw [h1, ← mulV_two_eq_add E hNE hM t, ht]
  refine ⟨z, a.property, b.property, z.property, (numV E hNE hM 2).val, s.val, (succV E hNE hM s).val,
    (mulV E hNE hM s (succV E hNE hM s)).val, (mulV E hNE hM (numV E hNE hM 2) b).val,
    (mulV E hNE hM (numV E hNE hM 2) z).val, (mulV E hNE hM (numV E hNE hM 2) z).val,
    (numeral_iff_natObj E hNE hM 2).mpr (numV_val E hNE hM 2),
    addV_spec E hNE hM a b, succObj_spec E hNE hM s.val, mulV_spec E hNE hM s _,
    mulV_spec E hNE hM _ b, mulV_spec E hNE hM _ z, h2z ▸ addV_spec E hNE hM _ _, rfl⟩

private theorem cantor_unique {a b z1 z2 : NatV E}
    (h1 : Cantor E a.val b.val z1.val) (h2 : Cantor E a.val b.val z2.val) : z1 = z2 := by
  obtain ⟨_, _, _, tw1, s1, n1, p1, tb1, tz1, tot1, htw1, hs1, hn1, hp1, htb1, htz1, hadd1, heq1⟩ := h1
  obtain ⟨_, _, _, tw2, s2, n2, p2, tb2, tz2, tot2, htw2, hs2, hn2, hp2, htb2, htz2, hadd2, heq2⟩ := h2
  have htw1' : tw1 = (numV E hNE hM 2).val := ((numeral_iff_natObj E hNE hM 2).mp htw1).trans (numV_val E hNE hM 2).symm
  have htw2' : tw2 = (numV E hNE hM 2).val := ((numeral_iff_natObj E hNE hM 2).mp htw2).trans (numV_val E hNE hM 2).symm
  subst htw1'; subst htw2'
  have hsEq : s1 = s2 := add_unique E hNE hM hs1 hs2; subst hsEq
  have hnEq : n1 = n2 := succ_unique E hNE hM hn1 hn2; subst hnEq
  have hpEq : p1 = p2 := mul_unique E hNE hM hp1 hp2; subst hpEq
  have htbEq : tb1 = tb2 := mul_unique E hNE hM htb1 htb2; subst htbEq
  have htotEq : tot1 = tot2 := add_unique E hNE hM hadd1 hadd2
  have htzEq : tz1 = tz2 := heq1.trans (htotEq.trans heq2.symm)
  subst htzEq
  apply mulV_two_inj E hNE hM
  exact Subtype.ext ((mul_unique E hNE hM (mulV_spec E hNE hM _ z1) htz1).trans
    (mul_unique E hNE hM htz2 (mulV_spec E hNE hM _ z2)))

private noncomputable def cantorV (a b : NatV E) : NatV E := Classical.choose (cantor_exists E hNE hM a b)
private theorem cantorV_spec (a b : NatV E) : Cantor E a.val b.val (cantorV E hNE hM a b).val :=
  Classical.choose_spec (cantor_exists E hNE hM a b)

private theorem leV_cantorV_left (a b : NatV E) : leV E a (cantorV E hNE hM a b) := by
  let s := addV E hNE hM a b
  obtain ⟨t, ht, hst⟩ := half_tri_exists E hNE hM s
  let z := addV E hNE hM t b
  have hz : Cantor E a.val b.val z.val := by
    have h2z : mulV E hNE hM (numV E hNE hM 2) z =
        addV E hNE hM (mulV E hNE hM s (succV E hNE hM s)) (mulV E hNE hM (numV E hNE hM 2) b) := by
      rw [mulV_two_eq_add, mulV_two_eq_add]
      dsimp only [z]
      rw [addV_assoc, ← addV_assoc E hNE hM b t b, addV_comm E hNE hM b t, addV_assoc E hNE hM t b b, ← addV_assoc, ← mulV_two_eq_add E hNE hM t, ht]
    exact ⟨a.property, b.property, z.property, (numV E hNE hM 2).val, s.val, (succV E hNE hM s).val,
      (mulV E hNE hM s (succV E hNE hM s)).val, (mulV E hNE hM (numV E hNE hM 2) b).val,
      (mulV E hNE hM (numV E hNE hM 2) z).val, (mulV E hNE hM (numV E hNE hM 2) z).val,
      (numeral_iff_natObj E hNE hM 2).mpr (numV_val E hNE hM 2),
      addV_spec E hNE hM a b, succObj_spec E hNE hM s.val, mulV_spec E hNE hM s _,
      mulV_spec E hNE hM _ b, mulV_spec E hNE hM _ z, h2z ▸ addV_spec E hNE hM _ _, rfl⟩
  have hEq : cantorV E hNE hM a b = z := cantor_unique E hNE hM (cantorV_spec E hNE hM a b) hz
  rw [hEq]
  exact leV_trans E hNE hM (leV_addV_left E hNE hM a b) (leV_trans E hNE hM hst (leV_addV_left E hNE hM t b))

private theorem leV_cantorV_right (a b : NatV E) : leV E b (cantorV E hNE hM a b) := by
  let s := addV E hNE hM a b
  obtain ⟨t, ht, _⟩ := half_tri_exists E hNE hM s
  let z := addV E hNE hM t b
  have hz : Cantor E a.val b.val z.val := by
    have h2z : mulV E hNE hM (numV E hNE hM 2) z =
        addV E hNE hM (mulV E hNE hM s (succV E hNE hM s)) (mulV E hNE hM (numV E hNE hM 2) b) := by
      rw [mulV_two_eq_add, mulV_two_eq_add]
      dsimp only [z]
      rw [addV_assoc, ← addV_assoc E hNE hM b t b, addV_comm E hNE hM b t, addV_assoc E hNE hM t b b, ← addV_assoc, ← mulV_two_eq_add E hNE hM t, ht]
    exact ⟨a.property, b.property, z.property, (numV E hNE hM 2).val, s.val, (succV E hNE hM s).val,
      (mulV E hNE hM s (succV E hNE hM s)).val, (mulV E hNE hM (numV E hNE hM 2) b).val,
      (mulV E hNE hM (numV E hNE hM 2) z).val, (mulV E hNE hM (numV E hNE hM 2) z).val,
      (numeral_iff_natObj E hNE hM 2).mpr (numV_val E hNE hM 2),
      addV_spec E hNE hM a b, succObj_spec E hNE hM s.val, mulV_spec E hNE hM s _,
      mulV_spec E hNE hM _ b, mulV_spec E hNE hM _ z, h2z ▸ addV_spec E hNE hM _ _, rfl⟩
  have hEq : cantorV E hNE hM a b = z := cantor_unique E hNE hM (cantorV_spec E hNE hM a b) hz
  rw [hEq]
  exact leV_addV_right E hNE hM t b

private noncomputable def icV (a b : NatV E) : NatV E :=
  mulV E hNE hM (numV E hNE hM 4) (cantorV E hNE hM a b)
private noncomputable def mcV (a b : NatV E) : NatV E :=
  succV E hNE hM (icV E hNE hM a b)
private noncomputable def ucV (a b : NatV E) : NatV E :=
  addV E hNE hM (mulV E hNE hM (numV E hNE hM 4) (cantorV E hNE hM b a)) (numV E hNE hM 2)
private noncomputable def ecV (a b : NatV E) : NatV E :=
  addV E hNE hM (mulV E hNE hM (numV E hNE hM 4) (cantorV E hNE hM a b)) (numV E hNE hM 3)
private noncomputable def ncV (b : NatV E) : NatV E :=
  icV E hNE hM b (numV E hNE hM 1)

private theorem icV_spec (a b : NatV E) : CalcIc E a.val b.val (icV E hNE hM a b).val :=
  ⟨(cantorV E hNE hM a b).val, (numV E hNE hM 4).val, cantorV_spec E hNE hM a b,
   (numeral_iff_natObj E hNE hM 4).mpr (numV_val E hNE hM 4), mulV_spec E hNE hM _ _⟩
private theorem ucV_spec (a b : NatV E) : CalcUc E a.val b.val (ucV E hNE hM a b).val :=
  ⟨(cantorV E hNE hM b a).val, (numV E hNE hM 4).val, (mulV E hNE hM (numV E hNE hM 4) (cantorV E hNE hM b a)).val,
   (numV E hNE hM 2).val, cantorV_spec E hNE hM b a,
   (numeral_iff_natObj E hNE hM 4).mpr (numV_val E hNE hM 4), mulV_spec E hNE hM _ _,
   (numeral_iff_natObj E hNE hM 2).mpr (numV_val E hNE hM 2), addV_spec E hNE hM _ _⟩
private theorem ecV_spec (a b : NatV E) : CalcEc E a.val b.val (ecV E hNE hM a b).val :=
  ⟨(cantorV E hNE hM a b).val, (numV E hNE hM 4).val, (mulV E hNE hM (numV E hNE hM 4) (cantorV E hNE hM a b)).val,
   (numV E hNE hM 3).val, cantorV_spec E hNE hM a b,
   (numeral_iff_natObj E hNE hM 4).mpr (numV_val E hNE hM 4), mulV_spec E hNE hM _ _,
   (numeral_iff_natObj E hNE hM 3).mpr (numV_val E hNE hM 3), addV_spec E hNE hM _ _⟩
private theorem ncV_spec (b : NatV E) : CalcNc E b.val (ncV E hNE hM b).val :=
  ⟨(numV E hNE hM 1).val, (numeral_iff_natObj E hNE hM 1).mpr (numV_val E hNE hM 1), icV_spec E hNE hM b _⟩

private theorem leV_mul4 (p : NatV E) : leV E p (mulV E hNE hM (numV E hNE hM 4) p) := by
  -- 4 * p = (3 + 1) * p = 3 * p + p ≥ p
  have h4 : numV E hNE hM 4 = succV E hNE hM (numV E hNE hM 3) := rfl
  rw [h4, mulV_succ_left]
  exact leV_addV_right E hNE hM _ p

private theorem leV_icV_left (a b : NatV E) : leV E a (icV E hNE hM a b) :=
  leV_trans E hNE hM (leV_cantorV_left E hNE hM a b) (leV_mul4 E hNE hM _)

private theorem leV_icV_right (a b : NatV E) : leV E b (icV E hNE hM a b) :=
  leV_trans E hNE hM (leV_cantorV_right E hNE hM a b) (leV_mul4 E hNE hM _)

private theorem numV_add (m n : Nat) : numV E hNE hM (m + n) = addV E hNE hM (numV E hNE hM m) (numV E hNE hM n) := by
  induction n with
  | zero => exact (addV_zero E hNE hM _).symm
  | succ k ih =>
    change succV E hNE hM (numV E hNE hM (m + k)) = addV E hNE hM (numV E hNE hM m) (succV E hNE hM (numV E hNE hM k))
    rw [addV_succ, ih]

private theorem numV_mul (m n : Nat) : numV E hNE hM (m * n) = mulV E hNE hM (numV E hNE hM m) (numV E hNE hM n) := by
  induction n with
  | zero => exact (mulV_zero E hNE hM _).symm
  | succ k ih =>
    rw [Nat.mul_succ, numV_add, ih, numV, mulV_succ]

private theorem numV_cantor (m n : Nat) : numV E hNE hM (cantor m n) = cantorV E hNE hM (numV E hNE hM m) (numV E hNE hM n) := by
  have h2c : 2 * cantor m n = (m + n) * (m + n + 1) + 2 * n := by
    unfold cantor
    have heven : 2 ∣ (m + n) * (m + n + 1) := by
      rcases Nat.mod_two_eq_zero_or_one (m + n) with h0 | h1
      · have h2 : 2 * ((m + n) / 2) = m + n := by omega
        exact ⟨((m + n) / 2) * (m + n + 1), by rw [← Nat.mul_assoc, h2]⟩
      · have h2 : 2 * ((m + n + 1) / 2) = m + n + 1 := by omega
        exact ⟨(m + n) * ((m + n + 1) / 2), by rw [Nat.mul_left_comm, h2]⟩
    obtain ⟨q, hq⟩ := heven
    omega
  have hC : Cantor E (numV E hNE hM m).val (numV E hNE hM n).val (numV E hNE hM (cantor m n)).val := by
    refine ⟨(numV E hNE hM m).property, (numV E hNE hM n).property, (numV E hNE hM (cantor m n)).property,
      (numV E hNE hM 2).val, (numV E hNE hM (m + n)).val, (numV E hNE hM (m + n + 1)).val,
      (numV E hNE hM ((m + n) * (m + n + 1))).val, (numV E hNE hM (2 * n)).val,
      (numV E hNE hM (2 * cantor m n)).val, (numV E hNE hM ((m + n) * (m + n + 1) + 2 * n)).val,
      (numeral_iff_natObj E hNE hM 2).mpr (numV_val E hNE hM 2),
      numV_add E hNE hM m n ▸ addV_spec E hNE hM _ _,
      succObj_spec E hNE hM _,
      numV_mul E hNE hM (m + n) (m + n + 1) ▸ mulV_spec E hNE hM _ _,
      numV_mul E hNE hM 2 n ▸ mulV_spec E hNE hM _ _,
      numV_mul E hNE hM 2 (cantor m n) ▸ mulV_spec E hNE hM _ _,
      numV_add E hNE hM ((m + n) * (m + n + 1)) (2 * n) ▸ addV_spec E hNE hM _ _,
      congrArg (fun k => (numV E hNE hM k).val) h2c⟩
  exact (cantor_unique E hNE hM (cantorV_spec E hNE hM _ _) hC).symm

private theorem numV_Ic (a b : Nat) : numV E hNE hM (Ic a b) = icV E hNE hM (numV E hNE hM a) (numV E hNE hM b) := by
  unfold Ic icV; rw [numV_mul, numV_cantor]
private theorem numV_Uc (a b : Nat) : numV E hNE hM (Uc a b) = ucV E hNE hM (numV E hNE hM a) (numV E hNE hM b) := by
  unfold Uc ucV; rw [numV_add, numV_mul, numV_cantor]
private theorem numV_Nc (b : Nat) : numV E hNE hM (Nc b) = ncV E hNE hM (numV E hNE hM b) := by
  unfold Nc ncV; exact numV_Ic E hNE hM b 1

end ZFArith

/-! ### Part 2: Polymorphic Calculus C Logic Engine `CalcSys` -/

private structure CalcSys where
  α : Type
  zero : α
  one : α
  ic : α → α → α
  uc : α → α → α
  ec : α → α → α
  le : α → α → Prop
  prov : α → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  zero_le : ∀ a, le zero a
  le_ic_left : ∀ a b, le a (ic a b)
  le_ic_right : ∀ a b, le b (ic a b)
  truth : prov zero
  mp : ∀ {a b}, prov (ic a b) → prov a → prov b
  gen : ∀ a {b}, prov b → prov (uc a b)
  ax_rho8 : ∀ a b c u, le u a → prov (ic (ic (ic c u) a) (ic (ic a c) (ic b c)))
  ax_h1 : ∀ x y, prov (ic (ic (uc y (ic (uc y x) one)) one) x)
  ax_h2 : ∀ x y z, prov (ic (uc y (uc z x)) (uc z (uc y x)))
  ax_h5 : ∀ x y, prov (ic (uc y (ic (ec x y) one)) one)
  ax_h6 : ∀ x y z, prov (ic (uc y z) (ic (uc y (ic z x)) (uc y x)))

namespace CalcSys

section Core
variable (S : CalcSys)

def nc (b : S.α) : S.α := S.ic b S.one
def andC (a b : S.α) : S.α := S.nc (S.ic a (S.nc b))
def orC (a b : S.α) : S.α := S.ic (S.nc a) b
def iffC (a b : S.α) : S.α := S.andC (S.ic a b) (S.ic b a)
def exC (v b : S.α) : S.α := S.nc (S.uc v (S.nc b))
def Vac (v a : S.α) : Prop := S.prov (S.ic a (S.uc v a))
abbrev ProvCtx (Γ : List S.α) (a : S.α) : Prop := S.prov (Γ.foldr S.ic a)

theorem ax_A (p q r s : S.α) (h : S.le q r) :
    S.prov (S.ic (S.ic (S.ic p q) r) (S.ic (S.ic r p) (S.ic s p))) :=
  S.ax_rho8 r s p q h

theorem m2 (p q r : S.α) : S.prov (S.ic (S.ic (S.ic p q) p) (S.ic r p)) :=
  S.mp (S.mp (S.mp (S.ax_A (S.ic (S.ic (S.ic p q) p) (S.ic r p)) (S.ic p q) (S.ic (S.ic p S.zero) (S.ic p q)) S.zero (S.le_ic_right _ _))
    (S.mp (S.ax_A (S.ic p q) (S.ic p q) (S.ic (S.ic (S.ic p q) p) (S.ic r p)) (S.ic p S.zero) (S.le_trans (S.le_ic_left _ _) (S.le_ic_left _ _)))
      (S.ax_A p q (S.ic p q) r (S.le_ic_right _ _))))
    (S.ax_A p S.zero (S.ic p q) r (S.zero_le _))) S.truth

theorem m3 (p q r : S.α) : S.prov (S.ic (S.ic (S.ic p q) r) (S.ic q r)) :=
  S.mp (S.mp (S.mp (S.ax_A (S.ic (S.ic (S.ic p q) r) (S.ic q r)) (S.ic p q) (S.ic (S.ic r S.zero) (S.ic p q)) S.zero (S.le_ic_right _ _))
    (S.mp (S.ax_A (S.ic p q) (S.ic q r) (S.ic (S.ic (S.ic p q) r) (S.ic q r)) (S.ic r S.zero) (S.le_ic_right _ _))
      (S.mp (S.ax_A (S.ic q r) q (S.ic p q) (S.ic (S.ic p q) r) (S.le_ic_right _ _)) (S.m2 q r p))))
    (S.ax_A r S.zero (S.ic p q) q (S.zero_le _))) S.truth

theorem m4 (p q r : S.α) : S.prov (S.ic p (S.ic (S.ic p q) (S.ic r q))) :=
  S.mp (S.m3 (S.ic q S.zero) p (S.ic (S.ic p q) (S.ic r q))) (S.ax_A q S.zero p r (S.zero_le _))

theorem m5 (p q r s t : S.α) : S.prov (S.ic (S.ic (S.ic p q) (S.ic r s)) (S.ic (S.ic (S.ic q t) s) (S.ic r s))) :=
  S.mp (S.mp (S.mp (S.ax_A (S.ic (S.ic (S.ic p q) (S.ic r s)) (S.ic (S.ic (S.ic q t) s) (S.ic r s))) (S.ic p q) (S.ic (S.ic (S.ic r s) S.zero) (S.ic p q)) S.zero (S.le_ic_right _ _))
    (S.mp (S.ax_A (S.ic p q) (S.ic (S.ic (S.ic q t) s) (S.ic r s)) (S.ic (S.ic (S.ic p q) (S.ic r s)) (S.ic (S.ic (S.ic q t) s) (S.ic r s))) (S.ic (S.ic r s) S.zero) (S.le_ic_right _ _))
      (S.mp (S.ax_A (S.ic (S.ic (S.ic q t) s) (S.ic r s)) q (S.ic p q) (S.ic (S.ic p q) (S.ic r s)) (S.le_ic_right _ _))
        (S.mp (S.ax_A q t (S.ic (S.ic (S.ic q t) s) (S.ic r s)) p (S.le_trans (S.le_trans (S.le_ic_right _ _) (S.le_ic_left _ _)) (S.le_ic_left _ _)))
          (S.m4 (S.ic q t) s r)))))
    (S.ax_A (S.ic r s) S.zero (S.ic p q) (S.ic (S.ic q t) s) (S.zero_le _))) S.truth

theorem m6 (p q r s : S.α) : S.prov (S.ic (S.ic (S.ic p q) (S.ic r s)) (S.ic (S.ic p s) (S.ic r s))) :=
  S.mp (S.m5 (S.ic s S.zero) p (S.ic p s) (S.ic r s) q) (S.ax_A s S.zero p r (S.zero_le _))

theorem m7 (p q r s t : S.α) (h0 : S.le q r) :
    S.prov (S.ic (S.ic (S.ic (S.ic (S.ic p q) r) t) (S.ic s p)) (S.ic (S.ic r p) (S.ic s p))) :=
  S.mp (S.mp (S.m6 (S.ic (S.ic p q) r) t (S.ic (S.ic (S.ic (S.ic p q) r) t) (S.ic s p)) (S.ic (S.ic r p) (S.ic s p)))
    (S.m4 (S.ic (S.ic (S.ic p q) r) t) (S.ic s p) (S.ic r p))) (S.ax_A p q r s h0)

theorem m8 (p q : S.α) : S.prov (S.ic (S.ic p q) (S.ic p q)) :=
  S.mp (S.m7 q S.zero p p q (S.zero_le _)) (S.m3 (S.ic q S.zero) p q)

theorem m9 (p q r s t u : S.α) (h0 : S.le q r) :
    S.prov (S.ic (S.ic (S.ic (S.ic r p) (S.ic t p)) (S.ic (S.ic (S.ic p q) r) s)) (S.ic u (S.ic (S.ic (S.ic p q) r) s))) :=
  S.mp (S.ax_A (S.ic (S.ic (S.ic p q) r) s) (S.ic t p) (S.ic (S.ic r p) (S.ic t p)) u (S.le_ic_right _ _)) (S.m7 p q r t s h0)

theorem m10 (p q r s t : S.α) (h0 : S.le r (S.ic s q)) (h1 : S.le t s) :
    S.prov (S.ic (S.ic (S.ic (S.ic p q) r) (S.ic s q)) (S.ic (S.ic (S.ic q t) s) (S.ic p q))) :=
  S.mp (S.mp (S.m9 (S.ic p q) r (S.ic s q) (S.ic (S.ic (S.ic q t) s) (S.ic p q)) (S.ic (S.ic q t) s)
      (S.ic (S.ic (S.ic S.zero S.zero) S.zero) (S.ic (S.ic S.zero S.zero) (S.ic S.zero S.zero))) h0)
    (S.m9 q t s (S.ic p q) p (S.ic (S.ic (S.ic p q) r) (S.ic s q)) h1)) (S.ax_A S.zero S.zero S.zero S.zero (S.zero_le _))

theorem m11 (p q r s t : S.α) (h0 : S.le t p) :
    S.prov (S.ic (S.ic (S.ic (S.ic p q) r) (S.ic s q)) (S.ic (S.ic (S.ic q t) p) (S.ic s q))) :=
  S.mp (S.m5 (S.ic (S.ic s q) S.zero) (S.ic p q) (S.ic (S.ic q t) p) (S.ic s q) r) (S.m10 s q S.zero p t (S.zero_le _) h0)

theorem m12 (p q r s : S.α) (h0 : S.le r s) :
    S.prov (S.ic (S.ic (S.ic (S.ic p q) r) s) (S.ic (S.ic s q) (S.ic p q))) :=
  S.mp (S.m11 s (S.ic p q) (S.ic p q) (S.ic s q) r h0) (S.m6 s (S.ic p q) p q)

theorem m13 (p q r : S.α) (h0 : S.le q r) : S.prov (S.ic (S.ic (S.ic p q) r) (S.ic (S.ic r p) p)) :=
  S.mp (S.m11 r p p (S.ic r p) q h0) (S.m8 (S.ic r p) p)

theorem m14 (p q : S.α) : S.prov (S.ic p (S.ic (S.ic p q) q)) :=
  S.mp (S.m3 (S.ic q S.zero) p (S.ic (S.ic p q) q)) (S.m13 q S.zero p (S.zero_le _))

theorem m15 (p q r : S.α) : S.prov (S.ic (S.ic p q) (S.ic (S.ic (S.ic p r) q) q)) :=
  S.mp (S.m6 p r (S.ic (S.ic p r) q) q) (S.m14 (S.ic p r) q)

theorem pc_B (p q r : S.α) : S.prov (S.ic (S.ic p q) (S.ic (S.ic q r) (S.ic p r))) :=
  S.mp (S.mp (S.m12 (S.ic p q) (S.ic (S.ic q r) (S.ic p r)) (S.ic (S.ic (S.ic p r) q) q) (S.ic (S.ic (S.ic p r) q) q) (S.le_refl _))
    (S.mp (S.m15 (S.ic p q) (S.ic (S.ic (S.ic p r) q) q) (S.ic (S.ic q r) (S.ic p r))) (S.m15 p q r)))
    (S.m12 p r q q (S.le_refl _))

theorem pc_K (a b : S.α) : S.prov (S.ic a (S.ic b a)) :=
  S.mp (S.m3 (S.ic S.zero b) a (S.ic b a)) (S.m3 S.zero b a)

theorem pc_Peirce (a b : S.α) : S.prov (S.ic (S.ic (S.ic a b) a) a) :=
  S.mp (S.mp (S.pc_B (S.ic (S.ic a b) a) (S.ic S.zero a) a) (S.m2 a b S.zero)) (S.mp (S.m14 S.zero a) S.truth)

theorem pc_I (a : S.α) : S.prov (S.ic a a) := S.mp (S.m3 (S.ic a a) a a) (S.pc_Peirce a a)

theorem pc_Contr (a b : S.α) : S.prov (S.ic (S.ic a (S.ic a b)) (S.ic a b)) :=
  S.mp (S.mp (S.pc_B (S.ic a (S.ic a b)) (S.ic (S.ic (S.ic a b) (S.ic a b)) (S.ic a b)) (S.ic a b))
    (S.m15 a (S.ic a b) b)) (S.mp (S.m14 (S.ic (S.ic a b) (S.ic a b)) (S.ic a b)) (S.m8 a b))

theorem pc_Swap (a b c : S.α) : S.prov (S.ic (S.ic a (S.ic b c)) (S.ic b (S.ic a c))) :=
  S.mp (S.mp (S.pc_B (S.ic a (S.ic b c)) (S.ic (S.ic (S.ic b c) c) (S.ic a c)) (S.ic b (S.ic a c)))
    (S.pc_B a (S.ic b c) c)) (S.mp (S.pc_B b (S.ic (S.ic b c) c) (S.ic a c)) (S.m14 b c))

theorem pc_B' (a b c : S.α) : S.prov (S.ic (S.ic b c) (S.ic (S.ic a b) (S.ic a c))) :=
  S.mp (S.pc_Swap (S.ic a b) (S.ic b c) (S.ic a c)) (S.pc_B a b c)

theorem pc_S (a b c : S.α) : S.prov (S.ic (S.ic a (S.ic b c)) (S.ic (S.ic a b) (S.ic a c))) :=
  S.mp (S.mp (S.pc_B _ _ _)
    (S.mp (S.mp (S.pc_B _ _ _) (S.mp (S.pc_B' a (S.ic b c) (S.ic (S.ic a b) (S.ic a c))) (S.pc_B' a b c)))
      (S.pc_Swap a (S.ic a b) (S.ic a c))))
    (S.mp (S.pc_B' (S.ic a b) (S.ic a (S.ic a c)) (S.ic a c)) (S.pc_Contr a c))

theorem pc_efq (a : S.α) : S.prov (S.ic S.one a) :=
  S.mp (S.mp (S.pc_B S.one (S.nc (S.uc S.zero (S.nc (S.uc S.zero a)))) a) (S.pc_K S.one (S.uc S.zero (S.nc (S.uc S.zero a))))) (S.ax_h1 a S.zero)

theorem pc_B_mp {a b c : S.α} (h1 : S.prov (S.ic a b)) (h2 : S.prov (S.ic b c)) : S.prov (S.ic a c) :=
  S.mp (S.mp (S.pc_B a b c) h1) h2

theorem ctx_lift {Γ : List S.α} {a : S.α} (h : S.prov a) : S.ProvCtx Γ a := by
  induction Γ with | nil => exact h | cons g gs ih => exact S.mp (S.pc_K _ g) ih

theorem pc_lift_imp2 {g x y z : S.α} (h : S.prov (S.ic x (S.ic y z))) :
    S.prov (S.ic (S.ic g x) (S.ic (S.ic g y) (S.ic g z))) :=
  S.pc_B_mp (S.mp (S.pc_B' g x (S.ic y z)) h) (S.pc_S g y z)

theorem ctx_mp_gen (Γ : List S.α) (a b : S.α) :
    S.prov (S.ic (Γ.foldr S.ic (S.ic a b)) (S.ic (Γ.foldr S.ic a) (Γ.foldr S.ic b))) := by
  induction Γ with
  | nil => exact S.pc_I (S.ic a b)
  | cons g gs ih => exact S.pc_lift_imp2 ih

theorem ctx_impE {Γ : List S.α} {a b : S.α} (h1 : S.ProvCtx Γ (S.ic a b)) (h2 : S.ProvCtx Γ a) : S.ProvCtx Γ b :=
  S.mp (S.mp (S.ctx_mp_gen Γ a b) h1) h2

theorem ctx_impI_gen (Γ : List S.α) (a b : S.α) :
    S.prov (S.ic (S.ic a (Γ.foldr S.ic b)) (Γ.foldr S.ic (S.ic a b))) := by
  induction Γ with
  | nil => exact S.pc_I (S.ic a b)
  | cons g gs ih => exact S.pc_B_mp (S.pc_Swap a g (gs.foldr S.ic b)) (S.mp (S.pc_B' g _ _) ih)

theorem ctx_impI {Γ : List S.α} {a b : S.α} (h : S.ProvCtx (a :: Γ) b) : S.ProvCtx Γ (S.ic a b) :=
  S.mp (S.ctx_impI_gen Γ a b) h

theorem ctx_impE_gen (Γ : List S.α) (a b : S.α) :
    S.prov (S.ic (Γ.foldr S.ic (S.ic a b)) (S.ic a (Γ.foldr S.ic b))) := by
  induction Γ with
  | nil => exact S.pc_I (S.ic a b)
  | cons g gs ih => exact S.pc_B_mp (S.mp (S.pc_B' g _ _) ih) (S.pc_Swap g a (gs.foldr S.ic b))

theorem ctx_impE_head {Γ : List S.α} {a b : S.α} (h : S.ProvCtx Γ (S.ic a b)) : S.ProvCtx (a :: Γ) b :=
  S.mp (S.ctx_impE_gen Γ a b) h

theorem ctx_mem {Γ : List S.α} {a : S.α} (h : a ∈ Γ) : S.ProvCtx Γ a := by
  induction Γ with
  | nil => cases h
  | cons g gs ih =>
    cases h with
    | head => exact S.ctx_impE_head (S.ctx_lift (S.pc_I a))
    | tail _ h' => exact S.mp (S.pc_K _ g) (ih h')

theorem ctx_wk {Γ Δ : List S.α} {a : S.α} (hsub : ∀ x, x ∈ Γ → x ∈ Δ) (h : S.ProvCtx Γ a) : S.ProvCtx Δ a := by
  induction Γ generalizing a with
  | nil => exact S.ctx_lift h
  | cons g gs ih =>
    exact S.ctx_impE (ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) (S.ctx_impI h)) (S.ctx_mem (hsub g List.mem_cons_self))

theorem ctx_efq {Γ : List S.α} {a : S.α} (h : S.ProvCtx Γ S.one) : S.ProvCtx Γ a :=
  S.ctx_impE (S.ctx_lift (S.pc_efq a)) h
theorem ctx_byContra {Γ : List S.α} {a : S.α} (h : S.ProvCtx (S.nc a :: Γ) S.one) : S.ProvCtx Γ a :=
  S.ctx_impE (S.ctx_lift (S.pc_Peirce a S.one)) (S.ctx_impI (S.ctx_efq h))
theorem ctx_notI {Γ : List S.α} {a : S.α} (h : S.ProvCtx (a :: Γ) S.one) : S.ProvCtx Γ (S.nc a) := S.ctx_impI h
theorem ctx_notE {Γ : List S.α} {a : S.α} (hn : S.ProvCtx Γ (S.nc a)) (ha : S.ProvCtx Γ a) : S.ProvCtx Γ S.one := S.ctx_impE hn ha
theorem ctx_dne {Γ : List S.α} {a : S.α} (h : S.ProvCtx Γ (S.nc (S.nc a))) : S.ProvCtx Γ a :=
  S.ctx_byContra (S.ctx_notE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h) (S.ctx_mem List.mem_cons_self))
theorem ctx_andI {Γ : List S.α} {a b : S.α} (ha : S.ProvCtx Γ a) (hb : S.ProvCtx Γ b) : S.ProvCtx Γ (S.andC a b) :=
  S.ctx_notI (S.ctx_notE (S.ctx_impE (S.ctx_mem List.mem_cons_self) (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) ha))
    (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) hb))
theorem ctx_andE1 {Γ : List S.α} {a b : S.α} (h : S.ProvCtx Γ (S.andC a b)) : S.ProvCtx Γ a :=
  S.ctx_byContra (S.ctx_notE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h)
    (S.ctx_impI (S.ctx_efq (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)) (S.ctx_mem List.mem_cons_self)))))
theorem ctx_andE2 {Γ : List S.α} {a b : S.α} (h : S.ProvCtx Γ (S.andC a b)) : S.ProvCtx Γ b :=
  S.ctx_byContra (S.ctx_notE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h)
    (S.ctx_impI (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))))
theorem ctx_orE {Γ : List S.α} {a b c : S.α}
    (hor : S.ProvCtx Γ (S.orC a b)) (ha : S.ProvCtx (a :: Γ) c) (hb : S.ProvCtx (b :: Γ) c) : S.ProvCtx Γ c := by
  apply S.ctx_byContra
  have hna : S.ProvCtx (S.nc c :: Γ) (S.nc a) :=
    S.ctx_notI (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (S.ctx_wk (fun x hx => by cases hx with | head => exact List.mem_cons_self | tail _ h => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) ha))
  have hnb : S.ProvCtx (S.nc c :: Γ) (S.nc b) :=
    S.ctx_notI (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (S.ctx_wk (fun x hx => by cases hx with | head => exact List.mem_cons_self | tail _ h => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) hb))
  exact S.ctx_notE hnb (S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) hor) hna)
theorem pc_impI {a b : S.α} (h : S.ProvCtx [a] b) : S.prov (S.ic a b) := h
theorem pc_andE1 {a b : S.α} (h : S.prov (S.andC a b)) : S.prov a := S.ctx_andE1 (Γ := []) h
theorem pc_andE2 {a b : S.α} (h : S.prov (S.andC a b)) : S.prov b := S.ctx_andE2 (Γ := []) h
theorem pc_andI {a b : S.α} (ha : S.prov a) (hb : S.prov b) : S.prov (S.andC a b) := S.ctx_andI (Γ := []) ha hb

theorem uc_imp (v : S.α) {a b : S.α} (h : S.prov (S.ic a b)) : S.prov (S.ic (S.uc v a) (S.uc v b)) :=
  S.mp (S.mp (S.pc_Swap _ _ _) (S.ax_h6 b v a)) (S.gen v h)

theorem ex_imp (v : S.α) {a b : S.α} (h : S.prov (S.ic a b)) : S.prov (S.ic (S.exC v a) (S.exC v b)) := by
  have h1 : S.prov (S.ic (S.nc b) (S.nc a)) :=
    S.pc_impI (S.ctx_notI (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (S.ctx_impE (S.ctx_lift h) (S.ctx_mem List.mem_cons_self))))
  have h2 := S.uc_imp v h1
  exact S.pc_impI (S.ctx_notI (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
    (S.ctx_impE (S.ctx_lift h2) (S.ctx_mem List.mem_cons_self))))

theorem uc_elim_prov (v : S.α) {a : S.α} (h : S.prov (S.uc v a)) : S.prov a := by
  have h1 : S.prov (S.ic (S.nc (S.uc v a)) (S.nc (S.ec S.zero v))) :=
    S.pc_impI (S.ctx_efq (S.ctx_notE (S.ctx_mem List.mem_cons_self) (S.ctx_lift h)))
  have h2 := S.uc_imp v h1
  have h3 : S.prov (S.nc (S.uc v (S.nc (S.uc v a)))) :=
    S.pc_impI (S.ctx_notE (S.ctx_lift (S.ax_h5 S.zero v)) (S.ctx_impE (S.ctx_lift h2) (S.ctx_mem List.mem_cons_self)))
  exact S.mp (S.ax_h1 a v) h3

theorem uc_gen_ctx (v : S.α) {Γ : List S.α} {a : S.α}
    (hvac : ∀ g, g ∈ Γ → S.Vac v g) (h : S.ProvCtx Γ a) : S.ProvCtx Γ (S.uc v a) := by
  induction Γ generalizing a with
  | nil => exact S.gen v h
  | cons g gs ih =>
    have h1 := ih (fun x hx => hvac x (List.mem_cons_of_mem g hx)) (S.ctx_impI h)
    have h2 : S.ProvCtx gs (S.ic (S.uc v g) (S.uc v a)) :=
      S.ctx_impE (S.ctx_lift (S.mp (S.pc_Swap _ _ _) (S.ax_h6 a v g))) h1
    exact S.ctx_impE_head (S.ctx_impI (S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h2)
      (S.ctx_impE (S.ctx_lift (hvac g List.mem_cons_self)) (S.ctx_mem List.mem_cons_self))))

theorem ex_elim_ctx (v : S.α) {Γ : List S.α} {a c : S.α}
    (hvac : ∀ g, g ∈ Γ → S.Vac v g) (hvacC : S.Vac v c)
    (hex : S.ProvCtx Γ (S.exC v a)) (hbody : S.ProvCtx (a :: Γ) c) : S.ProvCtx Γ c := by
  apply S.ctx_byContra
  have hna : S.ProvCtx (S.nc c :: Γ) (S.nc a) :=
    S.ctx_notI (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (S.ctx_wk (fun x hx => by cases hx with | head => exact List.mem_cons_self | tail _ h => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) hbody))
  have hncVac : S.Vac v (S.nc c) := by
    have h1 : S.prov (S.ic (S.nc (S.uc v c)) (S.nc c)) :=
      S.pc_impI (S.ctx_notI (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
        (S.ctx_impE (S.ctx_lift hvacC) (S.ctx_mem List.mem_cons_self))))
    have h3 : S.prov (S.ic (S.nc c) (S.uc v (S.nc (S.uc v c)))) :=
      S.pc_impI (S.ctx_byContra (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
        (S.ctx_impE (S.ctx_lift (S.ax_h1 c v)) (S.ctx_mem List.mem_cons_self))))
    exact S.pc_B_mp h3 (S.uc_imp v h1)
  have huc : S.ProvCtx (S.nc c :: Γ) (S.uc v (S.nc a)) :=
    S.uc_gen_ctx v (fun x hx => by cases hx with | head => exact hncVac | tail _ h => exact hvac x h) hna
  exact S.ctx_notE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) hex) huc

/-! #### Conditional Vacuity `VacUnder E0 v a` (under fixed assumption `E0` with `Vac v E0`) -/

def VacUnder (E0 v a : S.α) : Prop := S.ProvCtx [E0] (S.ic a (S.uc v a))

theorem vacUnder_of_vac {E0 v a : S.α} (h : S.Vac v a) : S.VacUnder E0 v a :=
  S.ctx_lift h

theorem uc_gen_under {E0 v : S.α} (hE0 : S.Vac v E0) {Γ : List S.α} {a : S.α}
    (hvac : ∀ g, g ∈ Γ → S.VacUnder E0 v g) (h : S.ProvCtx (Γ ++ [E0]) a) :
    S.ProvCtx (Γ ++ [E0]) (S.uc v a) := by
  induction Γ generalizing a with
  | nil =>
    exact S.uc_gen_ctx v (fun x hx => by cases hx with | head => exact hE0 | tail _ h => cases h) h
  | cons g gs ih =>
    have h1 := ih (fun x hx => hvac x (List.mem_cons_of_mem g hx)) (S.ctx_impI h)
    have h2 : S.ProvCtx (gs ++ [E0]) (S.ic (S.uc v g) (S.uc v a)) :=
      S.ctx_impE (S.ctx_lift (S.mp (S.pc_Swap _ _ _) (S.ax_h6 a v g))) h1
    have hvg : S.ProvCtx (g :: (gs ++ [E0])) (S.ic g (S.uc v g)) :=
      S.ctx_wk (fun x hx => by
        cases hx with
        | head => exact List.mem_cons_of_mem g (List.mem_append_right gs List.mem_cons_self)
        | tail _ h => cases h) (hvac g List.mem_cons_self)
    exact S.ctx_impE_head (S.ctx_impI (S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h2)
      (S.ctx_impE hvg (S.ctx_mem List.mem_cons_self))))

theorem vacUnder_neg {E0 v a : S.α} (hE0 : S.Vac v E0) (ha : S.VacUnder E0 v a) : S.VacUnder E0 v (S.nc a) := by
  have h1 : S.ProvCtx [E0] (S.ic (S.nc (S.uc v a)) (S.nc a)) :=
    S.ctx_impI (S.ctx_notI (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) ha) (S.ctx_mem List.mem_cons_self))))
  have h2 : S.ProvCtx [E0] (S.ic (S.uc v (S.nc (S.uc v a))) (S.uc v (S.nc a))) :=
    S.ctx_impE (S.ctx_lift (S.mp (S.pc_Swap _ _ _) (S.ax_h6 (S.nc a) v (S.nc (S.uc v a)))))
      (S.uc_gen_ctx v (fun x hx => by cases hx with | head => exact hE0 | tail _ h => cases h) h1)
  have h3 : S.prov (S.ic (S.nc a) (S.uc v (S.nc (S.uc v a)))) :=
    S.pc_impI (S.ctx_byContra (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (S.ctx_impE (S.ctx_lift (S.ax_h1 a v)) (S.ctx_mem List.mem_cons_self))))
  exact S.ctx_impI (S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h2)
    (S.ctx_impE (S.ctx_lift h3) (S.ctx_mem List.mem_cons_self)))

theorem vacUnder_ic {E0 v a b : S.α} (hE0 : S.Vac v E0)
    (ha : S.VacUnder E0 v a) (hb : S.VacUnder E0 v b) : S.VacUnder E0 v (S.ic a b) := by
  have hna := S.vacUnder_neg hE0 ha
  apply S.ctx_impI
  have hcase : S.ProvCtx [S.ic a b, E0] (S.orC (S.nc a) b) :=
    S.ctx_impI (S.ctx_impE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)) (S.ctx_dne (S.ctx_mem List.mem_cons_self)))
  refine S.ctx_orE hcase ?_ ?_
  · have h1 : S.ProvCtx [S.nc a, S.ic a b, E0] (S.uc v (S.nc a)) :=
      S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) hna) (S.ctx_mem List.mem_cons_self)
    have h2 : S.prov (S.ic (S.nc a) (S.ic a b)) :=
      S.pc_impI (S.ctx_impI (S.ctx_efq (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)) (S.ctx_mem List.mem_cons_self))))
    exact S.ctx_impE (S.ctx_lift (S.uc_imp v h2)) h1
  · have h1 : S.ProvCtx [b, S.ic a b, E0] (S.uc v b) :=
      S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) hb) (S.ctx_mem List.mem_cons_self)
    exact S.ctx_impE (S.ctx_lift (S.uc_imp v (S.pc_K b a))) h1

theorem vacUnder_and {E0 v a b : S.α} (hE0 : S.Vac v E0)
    (ha : S.VacUnder E0 v a) (hb : S.VacUnder E0 v b) : S.VacUnder E0 v (S.andC a b) :=
  S.vacUnder_neg hE0 (S.vacUnder_ic hE0 ha (S.vacUnder_neg hE0 hb))

theorem vacUnder_uc {E0 v w a : S.α} (hE0 : S.Vac w E0) (ha : S.VacUnder E0 v a) :
    S.VacUnder E0 v (S.uc w a) := by
  have h1 : S.ProvCtx [E0] (S.ic (S.uc w a) (S.uc w (S.uc v a))) :=
    S.ctx_impE (S.ctx_lift (S.mp (S.pc_Swap _ _ _) (S.ax_h6 (S.uc v a) w a)))
      (S.uc_gen_ctx w (fun x hx => by cases hx with | head => exact hE0 | tail _ h => cases h) ha)
  exact S.ctx_impI (S.ctx_impE (S.ctx_lift (S.ax_h2 a w v))
    (S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h1) (S.ctx_mem List.mem_cons_self)))

theorem vacUnder_ex {E0 v w a : S.α} (hE0v : S.Vac v E0) (hE0w : S.Vac w E0) (ha : S.VacUnder E0 v a) :
    S.VacUnder E0 v (S.exC w a) :=
  S.vacUnder_neg hE0v (S.vacUnder_uc hE0w (S.vacUnder_neg hE0v ha))

theorem vacUnder_of_iff {E0 v a b : S.α} (hE0 : S.Vac v E0)
    (h1 : S.ProvCtx [E0] (S.ic a b)) (h2 : S.ProvCtx [E0] (S.ic b a))
    (ha : S.VacUnder E0 v a) : S.VacUnder E0 v b := by
  have huc : S.ProvCtx [E0] (S.ic (S.uc v a) (S.uc v b)) :=
    S.ctx_impE (S.ctx_lift (S.mp (S.pc_Swap _ _ _) (S.ax_h6 b v a)))
      (S.uc_gen_ctx v (fun x hx => by cases hx with | head => exact hE0 | tail _ h => cases h) h1)
  exact S.ctx_impI (S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) huc)
    (S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) ha)
      (S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h2) (S.ctx_mem List.mem_cons_self))))

theorem ex_elim_under {E0 v : S.α} (hE0 : S.Vac v E0) {Γ : List S.α} {a c : S.α}
    (hvac : ∀ g, g ∈ Γ → S.VacUnder E0 v g) (hvacC : S.VacUnder E0 v c)
    (hex : S.ProvCtx (Γ ++ [E0]) (S.exC v a)) (hbody : S.ProvCtx (a :: (Γ ++ [E0])) c) :
    S.ProvCtx (Γ ++ [E0]) c := by
  apply S.ctx_byContra
  have hna : S.ProvCtx ((S.nc c :: Γ) ++ [E0]) (S.nc a) :=
    S.ctx_notI (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (S.ctx_wk (fun x hx => by cases hx with | head => exact List.mem_cons_self | tail _ h => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) hbody))
  have huc : S.ProvCtx ((S.nc c :: Γ) ++ [E0]) (S.uc v (S.nc a)) :=
    S.uc_gen_under hE0 (fun x hx => by cases hx with | head => exact S.vacUnder_neg hE0 hvacC | tail _ h => exact hvac x h) hna
  exact S.ctx_notE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) hex) huc

theorem ex_imp_under {E0 v : S.α} (hE0 : S.Vac v E0) {Γ : List S.α} {a b : S.α}
    (hvac : ∀ g, g ∈ Γ → S.VacUnder E0 v g) (h : S.ProvCtx (a :: (Γ ++ [E0])) b) :
    S.ProvCtx (Γ ++ [E0]) (S.ic (S.exC v a) (S.exC v b)) := by
  apply S.ctx_impI
  apply S.ctx_notI
  have hna : S.ProvCtx ((S.uc v (S.nc b) :: S.exC v a :: Γ) ++ [E0]) (S.nc a) := by
    have hnb_imp : S.ProvCtx (Γ ++ [E0]) (S.ic (S.nc b) (S.nc a)) :=
      S.ctx_impI (S.ctx_notI (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
        (S.ctx_wk (fun x hx => by cases hx with | head => exact List.mem_cons_self | tail _ h' => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h')) h)))
    have huc_imp : S.ProvCtx (Γ ++ [E0]) (S.ic (S.uc v (S.nc b)) (S.uc v (S.nc a))) :=
      S.ctx_impE (S.ctx_lift (S.mp (S.pc_Swap _ _ _) (S.ax_h6 (S.nc a) v (S.nc b))))
        (S.uc_gen_under hE0 hvac hnb_imp)
    exact S.ctx_efq (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) huc_imp) (S.ctx_mem List.mem_cons_self)))
  have hnb_imp : S.ProvCtx (Γ ++ [E0]) (S.ic (S.nc b) (S.nc a)) :=
    S.ctx_impI (S.ctx_notI (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (S.ctx_wk (fun x hx => by cases hx with | head => exact List.mem_cons_self | tail _ h' => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h')) h)))
  have huc_imp : S.ProvCtx (Γ ++ [E0]) (S.ic (S.uc v (S.nc b)) (S.uc v (S.nc a))) :=
    S.ctx_impE (S.ctx_lift (S.mp (S.pc_Swap _ _ _) (S.ax_h6 (S.nc a) v (S.nc b))))
      (S.uc_gen_under hE0 hvac hnb_imp)
  exact S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
    (S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) huc_imp) (S.ctx_mem List.mem_cons_self))

end Core
end CalcSys

/-! #### Instantiating `CalcSys` on `NatV E` and on `Nat` (`ProvCB`) -/

private noncomputable def calcSysV {V : Type} (E : V → V → Prop) (hNE : Nonempty V) (hM : Model E) : CalcSys where
  α := NatV E
  zero := zeroV E hNE hM
  one := numV E hNE hM 1
  ic := icV E hNE hM
  uc := ucV E hNE hM
  ec := ecV E hNE hM
  le := leV E
  prov a := InternalProvC E a.val
  le_refl := leV_refl E hNE hM
  le_trans := leV_trans E hNE hM
  zero_le := zeroV_le E hNE hM
  le_ic_left := leV_icV_left E hNE hM
  le_ic_right := leV_icV_right E hNE hM
  truth := zf_beta_coding.2.1 V E hNE hM _ (zeroV E hNE hM).property (Or.inl (emptyObj_spec E hNE hM))
  mp := fun {a b} h1 h2 => zf_beta_coding.2.2.1 V E hNE hM a.val b.val _ b.property (icV_spec E hNE hM a b) h1 h2
  gen := fun a {b} h => zf_beta_coding.2.2.2 V E hNE hM a.val b.val _ a.property (ucV E hNE hM a b).property (ucV_spec E hNE hM a b) h
  ax_rho8 := fun a b c u hle => by
    apply zf_beta_coding.2.1 V E hNE hM _ (icV E hNE hM _ _).property
    refine Or.inr (Or.inl ⟨a.val, b.val, c.val, u.val, a.property, b.property, c.property, u.property, ?_,
      (icV E hNE hM c u).val, (icV E hNE hM (icV E hNE hM c u) a).val, (icV E hNE hM a c).val,
      (icV E hNE hM b c).val, (icV E hNE hM (icV E hNE hM a c) (icV E hNE hM b c)).val,
      icV_spec E hNE hM c u, icV_spec E hNE hM _ a, icV_spec E hNE hM a c, icV_spec E hNE hM b c,
      icV_spec E hNE hM _ _, icV_spec E hNE hM _ _⟩)
    exact hle.elim Or.inl (fun h => Or.inr (congrArg Subtype.val h))
  ax_h1 := fun x y => by
    apply zf_beta_coding.2.1 V E hNE hM _ (icV E hNE hM _ _).property
    exact Or.inr (Or.inr (Or.inl ⟨x.val, y.val, x.property, y.property,
      (ucV E hNE hM y x).val, (ncV E hNE hM (ucV E hNE hM y x)).val,
      (ucV E hNE hM y (ncV E hNE hM (ucV E hNE hM y x))).val,
      (ncV E hNE hM (ucV E hNE hM y (ncV E hNE hM (ucV E hNE hM y x)))).val,
      ucV_spec E hNE hM y x, ncV_spec E hNE hM _, ucV_spec E hNE hM y _, ncV_spec E hNE hM _, icV_spec E hNE hM _ x⟩))
  ax_h2 := fun x y z => by
    apply zf_beta_coding.2.1 V E hNE hM _ (icV E hNE hM _ _).property
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x.val, y.val, z.val, x.property, y.property, z.property,
      (ucV E hNE hM z x).val, (ucV E hNE hM y (ucV E hNE hM z x)).val,
      (ucV E hNE hM y x).val, (ucV E hNE hM z (ucV E hNE hM y x)).val,
      ucV_spec E hNE hM z x, ucV_spec E hNE hM y _, ucV_spec E hNE hM y x, ucV_spec E hNE hM z _, icV_spec E hNE hM _ _⟩)))
  ax_h5 := fun x y => by
    apply zf_beta_coding.2.1 V E hNE hM _ (ncV E hNE hM _).property
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x.val, y.val, x.property, y.property,
      (ecV E hNE hM x y).val, (ncV E hNE hM (ecV E hNE hM x y)).val,
      (ucV E hNE hM y (ncV E hNE hM (ecV E hNE hM x y))).val,
      ecV_spec E hNE hM x y, ncV_spec E hNE hM _, ucV_spec E hNE hM y _, ncV_spec E hNE hM _⟩))))))
  ax_h6 := fun x y z => by
    apply zf_beta_coding.2.1 V E hNE hM _ (icV E hNE hM _ _).property
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x.val, y.val, z.val, x.property, y.property, z.property,
      (ucV E hNE hM y z).val, (icV E hNE hM z x).val, (ucV E hNE hM y (icV E hNE hM z x)).val,
      (ucV E hNE hM y x).val, (icV E hNE hM (ucV E hNE hM y (icV E hNE hM z x)) (ucV E hNE hM y x)).val,
      ucV_spec E hNE hM y z, icV_spec E hNE hM z x, ucV_spec E hNE hM y _, ucV_spec E hNE hM y x,
      icV_spec E hNE hM _ _, icV_spec E hNE hM _ _⟩)))))))

private theorem calcIc_unique {V : Type} (E : V → V → Prop) (hNE : Nonempty V) (hM : Model E)
    {a b r1 r2 : V} (h1 : CalcIc E a b r1) (h2 : CalcIc E a b r2) : r1 = r2 := by
  obtain ⟨p1, f1, hc1, hf1, hm1⟩ := h1
  obtain ⟨p2, f2, hc2, hf2, hm2⟩ := h2
  have hpEq : p1 = p2 := congrArg Subtype.val (cantor_unique E hNE hM (a := ⟨a, hc1.1⟩) (b := ⟨b, hc1.2.1⟩) (z1 := ⟨p1, hc1.2.2.1⟩) (z2 := ⟨p2, hc2.2.2.1⟩) hc1 hc2)
  have hfEq : f1 = f2 := ((numeral_iff_natObj E hNE hM 4).mp hf1).trans ((numeral_iff_natObj E hNE hM 4).mp hf2).symm
  subst hpEq; subst hfEq
  exact mul_unique E hNE hM hm1 hm2

private theorem calcUc_unique {V : Type} (E : V → V → Prop) (hNE : Nonempty V) (hM : Model E)
    {a b r1 r2 : V} (h1 : CalcUc E a b r1) (h2 : CalcUc E a b r2) : r1 = r2 := by
  obtain ⟨p1, f1, q1, t1, hc1, hf1, hm1, ht1, ha1⟩ := h1
  obtain ⟨p2, f2, q2, t2, hc2, hf2, hm2, ht2, ha2⟩ := h2
  have hpEq : p1 = p2 := congrArg Subtype.val (cantor_unique E hNE hM (a := ⟨b, hc1.1⟩) (b := ⟨a, hc1.2.1⟩) (z1 := ⟨p1, hc1.2.2.1⟩) (z2 := ⟨p2, hc2.2.2.1⟩) hc1 hc2)
  have hfEq : f1 = f2 := ((numeral_iff_natObj E hNE hM 4).mp hf1).trans ((numeral_iff_natObj E hNE hM 4).mp hf2).symm
  have htEq : t1 = t2 := ((numeral_iff_natObj E hNE hM 2).mp ht1).trans ((numeral_iff_natObj E hNE hM 2).mp ht2).symm
  subst hpEq; subst hfEq; subst htEq
  have hqEq : q1 = q2 := mul_unique E hNE hM hm1 hm2
  subst hqEq
  exact add_unique E hNE hM ha1 ha2

end SolSigma1Complete

theorem solution :
    ∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E →
      (∀ s : Nat → V, eval E PalomarZF207ChiGate.fArithProvC1Var s ↔ PalomarZF207ChiGate.InternalProvC E (s 0)) ∧
      (∀ (n : Nat) (body : Formula), Bound body (n + 1) → ∀ (params : Nat → V),
        (∀ z : V, PalomarZF207History.Empty E z → eval E body (pushValue params z)) →
        (∀ k k' : V, PalomarZF207History.NatObject E k → PalomarZF207History.Succ E k k' →
          eval E body (pushValue params k) → eval E body (pushValue params k')) →
        ∀ k : V, PalomarZF207History.NatObject E k → eval E body (pushValue params k)) ∧
      (∀ (n : Nat) (body : Formula), Bound body (n + 1) → ∀ (params : Nat → V),
        (∀ k : V, PalomarZF207History.NatObject E k →
          (∀ j : V, E j k → eval E body (pushValue params j)) → eval E body (pushValue params k)) →
        ∀ k : V, PalomarZF207History.NatObject E k → eval E body (pushValue params k)) ∧
      ((∀ k j : V, PalomarZF207History.NatObject E k → E j k → PalomarZF207History.NatObject E j) ∧
       (∀ k i j : V, PalomarZF207History.NatObject E k → E i j → E j k → E i k) ∧
       (∀ a b : V, PalomarZF207History.NatObject E a → PalomarZF207History.NatObject E b → E a b ∨ a = b ∨ E b a) ∧
       (∀ k : V, PalomarZF207History.NatObject E k → PalomarZF207History.Empty E k ∨ ∃ p : V, PalomarZF207History.NatObject E p ∧ PalomarZF207History.Succ E p k) ∧
       (∀ a z : V, PalomarZF207History.NatObject E a → PalomarZF207History.Empty E z → E z a ∨ z = a)) ∧
      ((∃ z : V, PalomarZF207History.Empty E z ∧ PalomarZF207History.NatObject E z) ∧
       (∀ z1 z2 : V, PalomarZF207History.Empty E z1 → PalomarZF207History.Empty E z2 → z1 = z2) ∧
       (∀ a : V, PalomarZF207History.NatObject E a → ∃ b : V, PalomarZF207History.Succ E a b ∧ PalomarZF207History.NatObject E b) ∧
       (∀ a b1 b2 : V, PalomarZF207History.Succ E a b1 → PalomarZF207History.Succ E a b2 → b1 = b2) ∧
       (∀ a b : V, PalomarZF207History.NatObject E a → PalomarZF207History.NatObject E b → ∃ c : V, PalomarZF207History.Add E a b c) ∧
       (∀ a b c1 c2 : V, PalomarZF207History.Add E a b c1 → PalomarZF207History.Add E a b c2 → c1 = c2) ∧
       (∀ a z : V, PalomarZF207History.NatObject E a → PalomarZF207History.Empty E z → PalomarZF207History.Add E a z a) ∧
       (∀ a b c b' c' : V, PalomarZF207History.Add E a b c → PalomarZF207History.Succ E b b' → PalomarZF207History.Succ E c c' → PalomarZF207History.Add E a b' c') ∧
       (∀ a b : V, PalomarZF207History.NatObject E a → PalomarZF207History.NatObject E b → ∃ c : V, PalomarZF207History.Mul E a b c) ∧
       (∀ a b c1 c2 : V, PalomarZF207History.Mul E a b c1 → PalomarZF207History.Mul E a b c2 → c1 = c2) ∧
       (∀ a z : V, PalomarZF207History.NatObject E a → PalomarZF207History.Empty E z → PalomarZF207History.Mul E a z z) ∧
       (∀ a b p b' c : V, PalomarZF207History.Mul E a b p → PalomarZF207History.Succ E b b' → PalomarZF207History.Add E p a c → PalomarZF207History.Mul E a b' c) ∧
       (∀ a b : V, PalomarZF207History.NatObject E a → PalomarZF207History.NatObject E b → ∃ z : V, PalomarZF207History.Cantor E a b z) ∧
       (∀ a b z1 z2 : V, PalomarZF207History.Cantor E a b z1 → PalomarZF207History.Cantor E a b z2 → z1 = z2) ∧
       (∀ a b : V, PalomarZF207History.NatObject E a → PalomarZF207History.NatObject E b →
         (∃ r : V, PalomarZF207History.NatObject E r ∧ PalomarZF207Internal.CalcIc E a b r) ∧
         (∃ r : V, PalomarZF207History.NatObject E r ∧ PalomarZF207Internal.CalcUc E a b r) ∧
         (∃ r : V, PalomarZF207History.NatObject E r ∧ PalomarZF207Internal.CalcEc E a b r) ∧
         (∃ r : V, PalomarZF207History.NatObject E r ∧ PalomarZF207Internal.CalcNc E a r)) ∧
       (∀ k f y k' : V, PalomarZF207History.NatObject E k → PalomarZF207History.FunctionOn E f k → PalomarZF207History.Succ E k k' →
         ∃ f' : V, PalomarZF207History.FunctionOn E f' k' ∧ (∀ i v : V, E i k → (PalomarZF207History.At E f' i v ↔ PalomarZF207History.At E f i v)) ∧ PalomarZF207History.At E f' k y) ∧
       (∀ m : Nat, ∃ x : V, PalomarZF207History.NatObject E x ∧ PalomarZF207History.Numeral E m x) ∧
       (∀ m : Nat, ∀ x y : V, PalomarZF207History.Numeral E m x → PalomarZF207History.Numeral E m y → x = y) ∧
       (∀ a b : Nat, ∀ va vb vr : V, PalomarZF207History.Numeral E a va → PalomarZF207History.Numeral E b vb →
         PalomarZF207History.Numeral E (PalomarZF207Calc.Ic a b) vr → PalomarZF207Internal.CalcIc E va vb vr) ∧
       (∀ a b : Nat, ∀ va vb vr : V, PalomarZF207History.Numeral E a va → PalomarZF207History.Numeral E b vb →
         PalomarZF207History.Numeral E (PalomarZF207Calc.Uc a b) vr → PalomarZF207Internal.CalcUc E va vb vr)) ∧
      ((∀ a b ib iab : V, PalomarZF207History.NatObject E a → PalomarZF207History.NatObject E b →
         PalomarZF207Internal.CalcIc E b a ib → PalomarZF207Internal.CalcIc E a ib iab →
         PalomarZF207ChiGate.InternalProvC E iab) ∧
       (∀ a b c ibc iabc iab iac iabac res : V,
         PalomarZF207History.NatObject E a → PalomarZF207History.NatObject E b → PalomarZF207History.NatObject E c →
         PalomarZF207Internal.CalcIc E b c ibc → PalomarZF207Internal.CalcIc E a ibc iabc →
         PalomarZF207Internal.CalcIc E a b iab → PalomarZF207Internal.CalcIc E a c iac →
         PalomarZF207Internal.CalcIc E iab iac iabac → PalomarZF207Internal.CalcIc E iabc iabac res →
         PalomarZF207ChiGate.InternalProvC E res) ∧
       (∀ a b iab iaba res : V,
         PalomarZF207History.NatObject E a → PalomarZF207History.NatObject E b →
         PalomarZF207Internal.CalcIc E a b iab → PalomarZF207Internal.CalcIc E iab a iaba →
         PalomarZF207Internal.CalcIc E iaba a res → PalomarZF207ChiGate.InternalProvC E res) ∧
       (∀ one a res : V, PalomarZF207History.Numeral E 1 one → PalomarZF207History.NatObject E a →
         PalomarZF207Internal.CalcIc E one a res → PalomarZF207ChiGate.InternalProvC E res) ∧
       (∀ v a u : V, PalomarZF207History.NatObject E v → PalomarZF207History.NatObject E a →
         PalomarZF207Internal.CalcUc E v a u → PalomarZF207ChiGate.InternalProvC E u →
         PalomarZF207ChiGate.InternalProvC E a)) := by
  intro V E hNE hM
  let S := SolSigma1Complete.calcSysV E hNE hM
  refine ⟨fun s => SolSigma1Complete.eval_fArithProvC1Var E hNE hM, ?_, ?_, ?_, ?_, ?_⟩
  · intro n body hbd params h0 hstep
    exact SolSigma1Complete.omega_ind E hNE hM n body hbd params
      (h0 _ (SolSigma1Complete.emptyObj_spec E hNE hM))
      (fun k hk => hstep k _ hk (SolSigma1Complete.succObj_spec E hNE hM k))
  · exact SolSigma1Complete.omega_strong_ind E hNE hM
  · refine ⟨fun _ _ hk hj => SolSigma1Complete.omega_trans E hNE hM hk hj,
      fun k i j hk => SolSigma1Complete.omega_mem_trans E hNE hM k hk i j,
      fun a b ha hb => SolSigma1Complete.omega_trichotomy E hNE hM b hb a ha,
      SolSigma1Complete.omega_pred_or_zero E hNE hM,
      fun a z ha hz => by
        have hEq := SolSigma1Complete.empty_unique E hNE hM hz (SolSigma1Complete.emptyObj_spec E hNE hM)
        exact hEq.symm ▸ SolSigma1Complete.omega_zero_le E hNE hM a ha⟩
  · refine ⟨⟨_, SolSigma1Complete.emptyObj_spec E hNE hM, SolSigma1Complete.natObject_empty E hNE hM⟩,
      fun _ _ h1 h2 => SolSigma1Complete.empty_unique E hNE hM h1 h2,
      fun a ha => ⟨_, SolSigma1Complete.succObj_spec E hNE hM a, SolSigma1Complete.natObject_succ E hNE hM ha⟩,
      fun _ _ _ h1 h2 => SolSigma1Complete.succ_unique E hNE hM h1 h2,
      fun _ _ ha hb => SolSigma1Complete.add_exists E hNE hM ha hb,
      fun _ _ _ _ h1 h2 => SolSigma1Complete.add_unique E hNE hM h1 h2,
      fun a z ha hz => by
        have hEq := SolSigma1Complete.empty_unique E hNE hM hz (SolSigma1Complete.emptyObj_spec E hNE hM)
        exact hEq.symm ▸ SolSigma1Complete.add_zero E hNE hM ha,
      fun a b c b' c' hab hb' hc' => by
        have hbEq := SolSigma1Complete.succ_unique E hNE hM hb' (SolSigma1Complete.succObj_spec E hNE hM b)
        have hcEq := SolSigma1Complete.succ_unique E hNE hM hc' (SolSigma1Complete.succObj_spec E hNE hM c)
        rw [hbEq, hcEq]; exact SolSigma1Complete.add_succ_step E hNE hM hab,
      fun _ _ ha hb => SolSigma1Complete.mul_exists E hNE hM ha hb,
      fun _ _ _ _ h1 h2 => SolSigma1Complete.mul_unique E hNE hM h1 h2,
      fun a z ha hz => by
        have hEq := SolSigma1Complete.empty_unique E hNE hM hz (SolSigma1Complete.emptyObj_spec E hNE hM)
        exact hEq.symm ▸ SolSigma1Complete.mul_zero E hNE hM ha,
      fun a b p b' c hmp hb' hpa => by
        have hbEq := SolSigma1Complete.succ_unique E hNE hM hb' (SolSigma1Complete.succObj_spec E hNE hM b)
        rw [hbEq]; exact SolSigma1Complete.mul_succ_step E hNE hM hmp hpa,
      fun a b ha hb => by
        obtain ⟨z, hz⟩ := SolSigma1Complete.cantor_exists E hNE hM ⟨a, ha⟩ ⟨b, hb⟩
        exact ⟨z.val, hz⟩,
      fun a b z1 z2 h1 h2 => congrArg Subtype.val (SolSigma1Complete.cantor_unique E hNE hM (a := ⟨a, h1.1⟩) (b := ⟨b, h1.2.1⟩) (z1 := ⟨z1, h1.2.2.1⟩) (z2 := ⟨z2, h2.2.2.1⟩) h1 h2),
      fun a b ha hb =>
        ⟨⟨_, (SolSigma1Complete.icV E hNE hM ⟨a, ha⟩ ⟨b, hb⟩).property, SolSigma1Complete.icV_spec E hNE hM ⟨a, ha⟩ ⟨b, hb⟩⟩,
         ⟨_, (SolSigma1Complete.ucV E hNE hM ⟨a, ha⟩ ⟨b, hb⟩).property, SolSigma1Complete.ucV_spec E hNE hM ⟨a, ha⟩ ⟨b, hb⟩⟩,
         ⟨_, (SolSigma1Complete.ecV E hNE hM ⟨a, ha⟩ ⟨b, hb⟩).property, SolSigma1Complete.ecV_spec E hNE hM ⟨a, ha⟩ ⟨b, hb⟩⟩,
         ⟨_, (SolSigma1Complete.ncV E hNE hM ⟨a, ha⟩).property, SolSigma1Complete.ncV_spec E hNE hM ⟨a, ha⟩⟩⟩,
      fun k f y k' hk hf hk' => by
        have hkEq := SolSigma1Complete.succ_unique E hNE hM hk' (SolSigma1Complete.succObj_spec E hNE hM k)
        rw [hkEq]; exact SolSigma1Complete.functionOn_extend E hNE hM hk hf y,
      fun m => ⟨SolSigma1Complete.natObj E hNE hM m, SolSigma1Complete.natObj_natObj E hNE hM m,
        (SolSigma1Complete.numeral_iff_natObj E hNE hM m).mpr rfl⟩,
      fun m x y hx hy => ((SolSigma1Complete.numeral_iff_natObj E hNE hM m).mp hx).trans
        ((SolSigma1Complete.numeral_iff_natObj E hNE hM m).mp hy).symm,
      fun a b va vb vr ha hb hr => by
        have hva := ((SolSigma1Complete.numeral_iff_natObj E hNE hM a).mp ha).trans (SolSigma1Complete.numV_val E hNE hM a).symm
        have hvb := ((SolSigma1Complete.numeral_iff_natObj E hNE hM b).mp hb).trans (SolSigma1Complete.numV_val E hNE hM b).symm
        have hvr := ((SolSigma1Complete.numeral_iff_natObj E hNE hM (Ic a b)).mp hr).trans (SolSigma1Complete.numV_val E hNE hM (Ic a b)).symm
        rw [hva, hvb, hvr, SolSigma1Complete.numV_Ic E hNE hM a b]
        exact SolSigma1Complete.icV_spec E hNE hM _ _,
      fun a b va vb vr ha hb hr => by
        have hva := ((SolSigma1Complete.numeral_iff_natObj E hNE hM a).mp ha).trans (SolSigma1Complete.numV_val E hNE hM a).symm
        have hvb := ((SolSigma1Complete.numeral_iff_natObj E hNE hM b).mp hb).trans (SolSigma1Complete.numV_val E hNE hM b).symm
        have hvr := ((SolSigma1Complete.numeral_iff_natObj E hNE hM (Uc a b)).mp hr).trans (SolSigma1Complete.numV_val E hNE hM (Uc a b)).symm
        rw [hva, hvb, hvr, SolSigma1Complete.numV_Uc E hNE hM a b]
        exact SolSigma1Complete.ucV_spec E hNE hM _ _⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b ib iab ha hb hib hiab
      have h1 : ib = (S.ic ⟨b, hb⟩ ⟨a, ha⟩).val := SolSigma1Complete.calcIc_unique E hNE hM hib (SolSigma1Complete.icV_spec E hNE hM ⟨b, hb⟩ ⟨a, ha⟩)
      subst h1
      have h2 : iab = (S.ic ⟨a, ha⟩ (S.ic ⟨b, hb⟩ ⟨a, ha⟩)).val := SolSigma1Complete.calcIc_unique E hNE hM hiab (SolSigma1Complete.icV_spec E hNE hM ⟨a, ha⟩ _)
      rw [h2]; exact S.pc_K ⟨a, ha⟩ ⟨b, hb⟩
    · intro a b c ibc iabc iab iac iabac res ha hb hc h1 h2 h3 h4 h5 h6
      have e1 : ibc = (S.ic ⟨b, hb⟩ ⟨c, hc⟩).val := SolSigma1Complete.calcIc_unique E hNE hM h1 (SolSigma1Complete.icV_spec E hNE hM ⟨b, hb⟩ ⟨c, hc⟩)
      subst e1
      have e2 : iabc = (S.ic ⟨a, ha⟩ (S.ic ⟨b, hb⟩ ⟨c, hc⟩)).val := SolSigma1Complete.calcIc_unique E hNE hM h2 (SolSigma1Complete.icV_spec E hNE hM ⟨a, ha⟩ _)
      subst e2
      have e3 : iab = (S.ic ⟨a, ha⟩ ⟨b, hb⟩).val := SolSigma1Complete.calcIc_unique E hNE hM h3 (SolSigma1Complete.icV_spec E hNE hM ⟨a, ha⟩ ⟨b, hb⟩)
      subst e3
      have e4 : iac = (S.ic ⟨a, ha⟩ ⟨c, hc⟩).val := SolSigma1Complete.calcIc_unique E hNE hM h4 (SolSigma1Complete.icV_spec E hNE hM ⟨a, ha⟩ ⟨c, hc⟩)
      subst e4
      have e5 : iabac = (S.ic (S.ic ⟨a, ha⟩ ⟨b, hb⟩) (S.ic ⟨a, ha⟩ ⟨c, hc⟩)).val := SolSigma1Complete.calcIc_unique E hNE hM h5 (SolSigma1Complete.icV_spec E hNE hM _ _)
      subst e5
      have e6 : res = (S.ic (S.ic ⟨a, ha⟩ (S.ic ⟨b, hb⟩ ⟨c, hc⟩)) (S.ic (S.ic ⟨a, ha⟩ ⟨b, hb⟩) (S.ic ⟨a, ha⟩ ⟨c, hc⟩))).val :=
        SolSigma1Complete.calcIc_unique E hNE hM h6 (SolSigma1Complete.icV_spec E hNE hM _ _)
      rw [e6]; exact S.pc_S ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
    · intro a b iab iaba res ha hb h1 h2 h3
      have e1 : iab = (S.ic ⟨a, ha⟩ ⟨b, hb⟩).val := SolSigma1Complete.calcIc_unique E hNE hM h1 (SolSigma1Complete.icV_spec E hNE hM ⟨a, ha⟩ ⟨b, hb⟩)
      subst e1
      have e2 : iaba = (S.ic (S.ic ⟨a, ha⟩ ⟨b, hb⟩) ⟨a, ha⟩).val := SolSigma1Complete.calcIc_unique E hNE hM h2 (SolSigma1Complete.icV_spec E hNE hM _ ⟨a, ha⟩)
      subst e2
      have e3 : res = (S.ic (S.ic (S.ic ⟨a, ha⟩ ⟨b, hb⟩) ⟨a, ha⟩) ⟨a, ha⟩).val := SolSigma1Complete.calcIc_unique E hNE hM h3 (SolSigma1Complete.icV_spec E hNE hM _ ⟨a, ha⟩)
      rw [e3]; exact S.pc_Peirce ⟨a, ha⟩ ⟨b, hb⟩
    · intro one a res h1 ha hres
      have e1 : one = S.one.val := ((SolSigma1Complete.numeral_iff_natObj E hNE hM 1).mp h1).trans (SolSigma1Complete.numV_val E hNE hM 1).symm
      subst e1
      have e2 : res = (S.ic S.one ⟨a, ha⟩).val := SolSigma1Complete.calcIc_unique E hNE hM hres (SolSigma1Complete.icV_spec E hNE hM S.one ⟨a, ha⟩)
      rw [e2]; exact S.pc_efq ⟨a, ha⟩
    · intro v a u hv ha hu hprov
      have e1 : u = (S.uc ⟨v, hv⟩ ⟨a, ha⟩).val := SolSigma1Complete.calcUc_unique E hNE hM hu (SolSigma1Complete.ucV_spec E hNE hM ⟨v, hv⟩ ⟨a, ha⟩)
      exact S.uc_elim_prov ⟨v, hv⟩ (e1 ▸ hprov)



