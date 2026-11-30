-- Prove2me | solution 2 for PalomarZF207.provC_box_diag
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-11-29T17:12:20.603406+00:00
-- url     : https://prove2.me/submissions/341b8bb3-3e88-461e-9cd2-947b5b3f6091

import Definitions.hex_eb.hex_f3.Def_palomar_zf207_zf
import Definitions.hex_ab.hex_6b.Def_palomar_zf207_calc
import Definitions.hex_25.hex_ed.Def_palomar_zf207_chi_gate
import Theorems.hex_37.hex_2d.Thm_PalomarZF207_henkin_model_of_not_provable_neg

open PalomarZF207 PalomarZF207Calc PalomarZF207ChiGate

namespace ProvCBoxDiagProof

/-! ### Part 1: Semantic Completeness of ZF -/

private theorem nd_dne {Γ : Context} {ψ : Formula}
    (h : ND (.seq Γ (Neg (Neg ψ)))) : ND (.seq Γ ψ) := by
  have h1 : ND (.seq (Neg ψ :: Γ) .bot) :=
    ND.ie (ND.wk (fun _ hx => List.mem_cons_of_mem _ hx) h) (ND.ctx (List.mem_cons_self ..))
  have h2 : ND (.seq (Neg ψ :: Γ) ψ) := ND.exp h1
  exact ND.ie (ND.pc Γ ψ .bot) (ND.ii h2)

theorem zf_semantic_complete (ψ : Formula) (hClosed : Closed ψ)
    (hValid : ∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E → ∀ s : Nat → V, eval E ψ s) :
    Provable ψ := by
  by_cases hnn : Provable (Neg (Neg ψ))
  · rcases hnn with ⟨Γ, hΓ, hd⟩
    exact ⟨Γ, hΓ, nd_dne hd⟩
  · have hClosedNeg : Closed (Neg ψ) := ⟨hClosed, trivial⟩
    rcases henkin_model_of_not_provable_neg (Neg ψ) hClosedNeg hnn with ⟨V, E, hNe, hMod, hSat⟩
    let s : Nat → V := fun _ => Classical.choice hNe
    exact False.elim (hSat s (hValid V E hNe hMod s))

/-! ### Part 2: Bound, Rename, and Eval Helpers -/

theorem bound_mono {f : Formula} {n m : Nat} (hb : Bound f n) (hnm : n ≤ m) : Bound f m := by
  induction f generalizing n m with
  | bot => trivial
  | mem i j => exact ⟨Nat.lt_of_lt_of_le hb.1 hnm, Nat.lt_of_lt_of_le hb.2 hnm⟩
  | eq i j => exact ⟨Nat.lt_of_lt_of_le hb.1 hnm, Nat.lt_of_lt_of_le hb.2 hnm⟩
  | and a b iha ihb => exact ⟨iha hb.1 hnm, ihb hb.2 hnm⟩
  | or a b iha ihb => exact ⟨iha hb.1 hnm, ihb hb.2 hnm⟩
  | imp a b iha ihb => exact ⟨iha hb.1 hnm, ihb hb.2 hnm⟩
  | all a iha => exact iha hb (Nat.add_le_add_right hnm 1)
  | ex a iha => exact iha hb (Nat.add_le_add_right hnm 1)

theorem eval_bound {V : Type} {E : V → V → Prop} {f : Formula} {n : Nat}
    (hb : Bound f n) {s₁ s₂ : Nat → V} (heq : ∀ i < n, s₁ i = s₂ i) :
    eval E f s₁ ↔ eval E f s₂ := by
  induction f generalizing n s₁ s₂ with
  | bot => rfl
  | mem i j => simp only [eval, heq i hb.1, heq j hb.2]
  | eq i j => simp only [eval, heq i hb.1, heq j hb.2]
  | and a b iha ihb => simp only [eval, iha hb.1 heq, ihb hb.2 heq]
  | or a b iha ihb => simp only [eval, iha hb.1 heq, ihb hb.2 heq]
  | imp a b iha ihb => simp only [eval, iha hb.1 heq, ihb hb.2 heq]
  | all a iha =>
    simp only [eval]
    constructor <;> intro h x
    · exact (iha hb (fun i hi => by cases i with | zero => rfl | succ k => exact heq k (Nat.lt_of_succ_lt_succ hi))).mp (h x)
    · exact (iha hb (fun i hi => by cases i with | zero => rfl | succ k => exact heq k (Nat.lt_of_succ_lt_succ hi))).mpr (h x)
  | ex a iha =>
    simp only [eval]
    constructor <;> rintro ⟨x, hx⟩
    · exact ⟨x, (iha hb (fun i hi => by cases i with | zero => rfl | succ k => exact heq k (Nat.lt_of_succ_lt_succ hi))).mp hx⟩
    · exact ⟨x, (iha hb (fun i hi => by cases i with | zero => rfl | succ k => exact heq k (Nat.lt_of_succ_lt_succ hi))).mpr hx⟩

theorem eval_rename {V : Type} {E : V → V → Prop} {σ : Nat → Nat} {f : Formula} {s : Nat → V} :
    eval E (rename σ f) s ↔ eval E f (fun i => s (σ i)) := by
  induction f generalizing σ s with
  | bot => rfl
  | mem i j => rfl
  | eq i j => rfl
  | and a b iha ihb => simp only [rename, eval, iha, ihb]
  | or a b iha ihb => simp only [rename, eval, iha, ihb]
  | imp a b iha ihb => simp only [rename, eval, iha, ihb]
  | all a iha =>
    simp only [rename, eval]
    constructor <;> intro h x
    · have hx := (iha (σ := lift σ) (s := pushValue s x)).mp (h x)
      have heq : (fun i => pushValue s x (lift σ i)) = pushValue (fun i => s (σ i)) x := by
        funext i; cases i <;> rfl
      rwa [heq] at hx
    · have heq : (fun i => pushValue s x (lift σ i)) = pushValue (fun i => s (σ i)) x := by
        funext i; cases i <;> rfl
      exact (iha (σ := lift σ) (s := pushValue s x)).mpr (heq ▸ h x)
  | ex a iha =>
    simp only [rename, eval]
    constructor <;> rintro ⟨x, hx⟩
    · have hx' := (iha (σ := lift σ) (s := pushValue s x)).mp hx
      have heq : (fun i => pushValue s x (lift σ i)) = pushValue (fun i => s (σ i)) x := by
        funext i; cases i <;> rfl
      exact ⟨x, heq ▸ hx'⟩
    · have heq : (fun i => pushValue s x (lift σ i)) = pushValue (fun i => s (σ i)) x := by
        funext i; cases i <;> rfl
      exact ⟨x, (iha (σ := lift σ) (s := pushValue s x)).mpr (heq ▸ hx)⟩

theorem rename_eq_of_bound {f : Formula} {n : Nat} (hb : Bound f n) {σ : Nat → Nat}
    (hσ : ∀ i < n, σ i = i) : rename σ f = f := by
  induction f generalizing n σ with
  | bot => rfl
  | mem i j => simp only [rename, hσ i hb.1, hσ j hb.2]
  | eq i j => simp only [rename, hσ i hb.1, hσ j hb.2]
  | and a b iha ihb => simp only [rename, iha hb.1 hσ, ihb hb.2 hσ]
  | or a b iha ihb => simp only [rename, iha hb.1 hσ, ihb hb.2 hσ]
  | imp a b iha ihb => simp only [rename, iha hb.1 hσ, ihb hb.2 hσ]
  | all a iha =>
    simp only [rename]
    congr 1
    exact iha hb (fun i hi => by cases i with | zero => rfl | succ k => simp [lift, hσ k (Nat.lt_of_succ_lt_succ hi)])
  | ex a iha =>
    simp only [rename]
    congr 1
    exact iha hb (fun i hi => by cases i with | zero => rfl | succ k => simp [lift, hσ k (Nat.lt_of_succ_lt_succ hi)])

theorem freeIn_false_of_bound {f : Formula} {n k : Nat} (hb : Bound f n) (hk : n ≤ k) :
    freeIn k f = false := by
  induction f generalizing n k with
  | bot => rfl
  | mem i j =>
    have hi : k ≠ i := by have := hb.1; omega
    have hj : k ≠ j := by have := hb.2; omega
    simp [freeIn, hi, hj]
  | eq i j =>
    have hi : k ≠ i := by have := hb.1; omega
    have hj : k ≠ j := by have := hb.2; omega
    simp [freeIn, hi, hj]
  | and a b iha ihb => simp [freeIn, iha hb.1 hk, ihb hb.2 hk]
  | or a b iha ihb => simp [freeIn, iha hb.1 hk, ihb hb.2 hk]
  | imp a b iha ihb => simp [freeIn, iha hb.1 hk, ihb hb.2 hk]
  | all a iha => exact iha hb (Nat.add_le_add_right hk 1)
  | ex a iha => exact iha hb (Nat.add_le_add_right hk 1)

theorem freeIn_rename {f : Formula} {σ : Nat → Nat} {j : Nat} :
    freeIn j (rename σ f) = true ↔ ∃ i, freeIn i f = true ∧ σ i = j := by
  induction f generalizing σ j with
  | bot => simp [rename, freeIn]
  | mem a b =>
    simp only [rename, freeIn, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨a, Or.inl rfl, rfl⟩
      · exact ⟨b, Or.inr rfl, rfl⟩
    · rintro ⟨i, rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
  | eq a b =>
    simp only [rename, freeIn, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨a, Or.inl rfl, rfl⟩
      · exact ⟨b, Or.inr rfl, rfl⟩
    · rintro ⟨i, rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
  | and a b iha ihb =>
    simp only [rename, freeIn, Bool.or_eq_true, iha, ihb]
    constructor
    · rintro (⟨i, hi, hσ⟩ | ⟨i, hi, hσ⟩)
      · exact ⟨i, Or.inl hi, hσ⟩
      · exact ⟨i, Or.inr hi, hσ⟩
    · rintro ⟨i, hi | hi, hσ⟩
      · exact Or.inl ⟨i, hi, hσ⟩
      · exact Or.inr ⟨i, hi, hσ⟩
  | or a b iha ihb =>
    simp only [rename, freeIn, Bool.or_eq_true, iha, ihb]
    constructor
    · rintro (⟨i, hi, hσ⟩ | ⟨i, hi, hσ⟩)
      · exact ⟨i, Or.inl hi, hσ⟩
      · exact ⟨i, Or.inr hi, hσ⟩
    · rintro ⟨i, hi | hi, hσ⟩
      · exact Or.inl ⟨i, hi, hσ⟩
      · exact Or.inr ⟨i, hi, hσ⟩
  | imp a b iha ihb =>
    simp only [rename, freeIn, Bool.or_eq_true, iha, ihb]
    constructor
    · rintro (⟨i, hi, hσ⟩ | ⟨i, hi, hσ⟩)
      · exact ⟨i, Or.inl hi, hσ⟩
      · exact ⟨i, Or.inr hi, hσ⟩
    · rintro ⟨i, hi | hi, hσ⟩
      · exact Or.inl ⟨i, hi, hσ⟩
      · exact Or.inr ⟨i, hi, hσ⟩
  | all a iha =>
    simp only [rename, freeIn, iha]
    constructor
    · rintro ⟨i, hi, hσ⟩
      cases i with
      | zero => simp [lift] at hσ
      | succ k =>
        simp only [lift, Nat.succ.injEq] at hσ
        exact ⟨k, hi, hσ⟩
    · rintro ⟨k, hk, hσ⟩
      exact ⟨k + 1, hk, by simp [lift, hσ]⟩
  | ex a iha =>
    simp only [rename, freeIn, iha]
    constructor
    · rintro ⟨i, hi, hσ⟩
      cases i with
      | zero => simp [lift] at hσ
      | succ k =>
        simp only [lift, Nat.succ.injEq] at hσ
        exact ⟨k, hi, hσ⟩
    · rintro ⟨k, hk, hσ⟩
      exact ⟨k + 1, hk, by simp [lift, hσ]⟩

/-! ### Part 3: Bound Lemmas for Standard & Σ₁ Formulas -/

theorem bound_fNot {p n} (hp : Bound p n) : Bound (fNot p) n := ⟨hp, trivial⟩
theorem bound_fIff {p q n} (hp : Bound p n) (hq : Bound q n) : Bound (fIff p q) n := ⟨⟨hp, hq⟩, ⟨hq, hp⟩⟩
theorem bound_fEmpty {a n} (ha : a < n) : Bound (fEmpty a) n := by simp [fEmpty, fNot, Bound]; omega
theorem bound_fSucc {a b n} (ha : a < n) (hb : b < n) : Bound (fSucc a b) n := by simp [fSucc, fIff, Bound]; omega
theorem bound_fPair {a b p n} (ha : a < n) (hb : b < n) (hp : p < n) : Bound (fPair a b p) n := by
  simp [fPair, fIff, Bound]; omega
theorem bound_fOrderedPair {a b p n} (ha : a < n) (hb : b < n) (hp : p < n) : Bound (fOrderedPair a b p) n := by
  exact ⟨bound_fPair (by omega) (by omega) (by omega),
         ⟨bound_fPair (by omega) (by omega) (by omega), bound_fPair (by omega) (by omega) (by omega)⟩⟩
theorem bound_fAt {f x y n} (hf : f < n) (hx : x < n) (hy : y < n) : Bound (fAt f x y) n := by
  exact ⟨⟨by omega, by omega⟩, bound_fOrderedPair (by omega) (by omega) (by omega)⟩
theorem bound_fFunctionOn {f d n} (hf : f < n) (hd : d < n) : Bound (fFunctionOn f d) n := by
  refine ⟨⟨⟨by omega, by omega⟩, ⟨bound_fAt (by omega) (by omega) (by omega),
    ⟨bound_fAt (by omega) (by omega) (by omega), ⟨by omega, by omega⟩⟩⟩⟩,
    ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, bound_fOrderedPair (by omega) (by omega) (by omega)⟩⟩⟩
theorem bound_fInductive {a n} (ha : a < n) : Bound (fInductive a) n := by
  refine ⟨⟨bound_fEmpty (by omega), ⟨by omega, by omega⟩⟩,
    ⟨⟨by omega, by omega⟩, ⟨bound_fSucc (by omega) (by omega), ⟨by omega, by omega⟩⟩⟩⟩
theorem bound_fOmega {w n} (hw : w < n) : Bound (fOmega w) n := by
  exact ⟨bound_fInductive hw, ⟨bound_fInductive (by omega), ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩⟩
theorem bound_fNatObject {x n} (hx : x < n) : Bound (fNatObject x) n := by
  exact ⟨bound_fOmega (by omega), ⟨by omega, by omega⟩⟩
theorem bound_fAdd {a b c n} (ha : a < n) (hb : b < n) (hc : c < n) : Bound (fAdd a b c) n := by
  refine ⟨bound_fNatObject ha, bound_fNatObject hb, bound_fNatObject hc,
    bound_fEmpty (by omega), bound_fSucc (by omega) (by omega),
    bound_fFunctionOn (by omega) (by omega),
    bound_fAt (by omega) (by omega) (by omega),
    bound_fAt (by omega) (by omega) (by omega),
    ⟨⟨by omega, by omega⟩, bound_fAt (by omega) (by omega) (by omega), bound_fNatObject (by omega)⟩,
    ⟨⟨by omega, by omega⟩, bound_fSucc (by omega) (by omega), bound_fAt (by omega) (by omega) (by omega),
      bound_fAt (by omega) (by omega) (by omega), bound_fSucc (by omega) (by omega)⟩⟩
theorem bound_fMul {a b c n} (ha : a < n) (hb : b < n) (hc : c < n) : Bound (fMul a b c) n := by
  refine ⟨bound_fNatObject ha, bound_fNatObject hb, bound_fNatObject hc,
    bound_fEmpty (by omega), bound_fSucc (by omega) (by omega),
    bound_fFunctionOn (by omega) (by omega),
    bound_fAt (by omega) (by omega) (by omega),
    bound_fAt (by omega) (by omega) (by omega),
    ⟨⟨by omega, by omega⟩, bound_fAt (by omega) (by omega) (by omega), bound_fNatObject (by omega)⟩,
    ⟨⟨by omega, by omega⟩, bound_fSucc (by omega) (by omega), bound_fAt (by omega) (by omega) (by omega),
      bound_fAt (by omega) (by omega) (by omega), bound_fAdd (by omega) (by omega) (by omega)⟩⟩
theorem bound_fNum (k : Nat) {a n : Nat} (ha : a < n) : Bound (fNum k a) n := by
  induction k generalizing a n with
  | zero => exact bound_fEmpty ha
  | succ k ih => exact ⟨ih (by omega), bound_fSucc (by omega) (by omega)⟩
theorem bound_fBeta {c d i x n} (hc : c < n) (hd : d < n) (hi : i < n) (hx : x < n) : Bound (fBeta c d i x) n := by
  refine ⟨bound_fNatObject hc, bound_fNatObject hd, bound_fNatObject hi, bound_fNatObject hx,
    bound_fSucc (by omega) (by omega), bound_fMul (by omega) (by omega) (by omega),
    bound_fSucc (by omega) (by omega), bound_fMul (by omega) (by omega) (by omega),
    bound_fAdd (by omega) (by omega) (by omega), ⟨by omega, by omega⟩⟩
theorem bound_fCantor {a b z n} (ha : a < n) (hb : b < n) (hz : z < n) : Bound (fCantor a b z) n := by
  refine ⟨bound_fNatObject ha, bound_fNatObject hb, bound_fNatObject hz,
    bound_fNum 2 (by omega), bound_fAdd (by omega) (by omega) (by omega),
    bound_fSucc (by omega) (by omega), bound_fMul (by omega) (by omega) (by omega),
    bound_fMul (by omega) (by omega) (by omega), bound_fMul (by omega) (by omega) (by omega),
    bound_fAdd (by omega) (by omega) (by omega)⟩
theorem bound_fCalcIc {a b r n} (ha : a < n) (hb : b < n) (hr : r < n) : Bound (fCalcIc a b r) n :=
  ⟨bound_fCantor (by omega) (by omega) (by omega), bound_fNum 4 (by omega), bound_fMul (by omega) (by omega) (by omega)⟩
theorem bound_fCalcMc {a b r n} (ha : a < n) (hb : b < n) (hr : r < n) : Bound (fCalcMc a b r) n :=
  ⟨bound_fCalcIc (by omega) (by omega) (by omega), bound_fSucc (by omega) (by omega)⟩
theorem bound_fCalcUc {a b r n} (ha : a < n) (hb : b < n) (hr : r < n) : Bound (fCalcUc a b r) n :=
  ⟨bound_fCantor (by omega) (by omega) (by omega), bound_fNum 4 (by omega),
   bound_fMul (by omega) (by omega) (by omega), bound_fNum 2 (by omega), bound_fAdd (by omega) (by omega) (by omega)⟩
theorem bound_fCalcEc {a b r n} (ha : a < n) (hb : b < n) (hr : r < n) : Bound (fCalcEc a b r) n :=
  ⟨bound_fCantor (by omega) (by omega) (by omega), bound_fNum 4 (by omega),
   bound_fMul (by omega) (by omega) (by omega), bound_fNum 3 (by omega), bound_fAdd (by omega) (by omega) (by omega)⟩
theorem bound_fCalcNc {b r n} (hb : b < n) (hr : r < n) : Bound (fCalcNc b r) n :=
  ⟨bound_fNum 1 (by omega), bound_fCalcIc (by omega) (by omega) (by omega)⟩
theorem bound_fCalcGateG {a b c r n} (ha : a < n) (hb : b < n) (hc : c < n) (hr : r < n) : Bound (fCalcGateG a b c r) n := by
  refine ⟨bound_fCalcMc (by omega) (by omega) (by omega),
    bound_fCalcMc (by omega) (by omega) (by omega),
    bound_fCalcIc (by omega) (by omega) (by omega),
    bound_fCalcUc (by omega) (by omega) (by omega),
    bound_fCalcMc (by omega) (by omega) (by omega),
    bound_fCalcNc (by omega) (by omega),
    bound_fCalcIc (by omega) (by omega) (by omega),
    bound_fCalcUc (by omega) (by omega) (by omega),
    bound_fCalcNc (by omega) (by omega),
    bound_fCalcIc (by omega) (by omega) (by omega),
    bound_fCalcUc (by omega) (by omega) (by omega),
    bound_fCalcIc (by omega) (by omega) (by omega),
    bound_fCalcUc (by omega) (by omega) (by omega),
    bound_fCalcNc (by omega) (by omega),
    bound_fCalcIc (by omega) (by omega) (by omega),
    bound_fCalcUc (by omega) (by omega) (by omega),
    bound_fCalcNc (by omega) (by omega),
    bound_fCalcIc (by omega) (by omega) (by omega),
    bound_fCalcUc (by omega) (by omega) (by omega),
    bound_fCalcIc (by omega) (by omega) (by omega),
    bound_fCalcNc (by omega) (by omega),
    bound_fCalcIc (by omega) (by omega) (by omega)⟩
theorem bound_fCalcAxiom {r n} (hr : r < n) : Bound (fCalcAxiom r) n := by
  refine ⟨bound_fEmpty hr,
    ⟨bound_fNatObject (by omega), bound_fNatObject (by omega), bound_fNatObject (by omega),
     bound_fNatObject (by omega), ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
     bound_fCalcIc (by omega) (by omega) (by omega), bound_fCalcIc (by omega) (by omega) (by omega),
     bound_fCalcIc (by omega) (by omega) (by omega), bound_fCalcIc (by omega) (by omega) (by omega),
     bound_fCalcIc (by omega) (by omega) (by omega), bound_fCalcIc (by omega) (by omega) (by omega)⟩,
    ⟨bound_fNatObject (by omega), bound_fNatObject (by omega),
     bound_fCalcUc (by omega) (by omega) (by omega), bound_fCalcNc (by omega) (by omega),
     bound_fCalcUc (by omega) (by omega) (by omega), bound_fCalcNc (by omega) (by omega),
     bound_fCalcIc (by omega) (by omega) (by omega)⟩,
    ⟨bound_fNatObject (by omega), bound_fNatObject (by omega), bound_fNatObject (by omega),
     bound_fCalcUc (by omega) (by omega) (by omega), bound_fCalcUc (by omega) (by omega) (by omega),
     bound_fCalcUc (by omega) (by omega) (by omega), bound_fCalcUc (by omega) (by omega) (by omega),
     bound_fCalcIc (by omega) (by omega) (by omega)⟩,
    ⟨bound_fNatObject (by omega), bound_fNatObject (by omega), bound_fNatObject (by omega),
     bound_fCalcMc (by omega) (by omega) (by omega), bound_fCalcEc (by omega) (by omega) (by omega),
     bound_fCalcMc (by omega) (by omega) (by omega), bound_fCalcIc (by omega) (by omega) (by omega),
     bound_fCalcIc (by omega) (by omega) (by omega)⟩,
    ⟨bound_fNatObject (by omega), bound_fNatObject (by omega), bound_fNatObject (by omega),
     bound_fCalcEc (by omega) (by omega) (by omega), bound_fCalcMc (by omega) (by omega) (by omega),
     bound_fCalcMc (by omega) (by omega) (by omega), bound_fCalcIc (by omega) (by omega) (by omega),
     bound_fCalcIc (by omega) (by omega) (by omega)⟩,
    ⟨bound_fNatObject (by omega), bound_fNatObject (by omega),
     bound_fCalcEc (by omega) (by omega) (by omega), bound_fCalcNc (by omega) (by omega),
     bound_fCalcUc (by omega) (by omega) (by omega), bound_fCalcNc (by omega) (by omega)⟩,
    ⟨bound_fNatObject (by omega), bound_fNatObject (by omega), bound_fNatObject (by omega),
     bound_fCalcUc (by omega) (by omega) (by omega), bound_fCalcIc (by omega) (by omega) (by omega),
     bound_fCalcUc (by omega) (by omega) (by omega), bound_fCalcUc (by omega) (by omega) (by omega),
     bound_fCalcIc (by omega) (by omega) (by omega), bound_fCalcIc (by omega) (by omega) (by omega)⟩,
    ⟨bound_fNatObject (by omega), bound_fNatObject (by omega), bound_fNatObject (by omega),
     bound_fNot ⟨by omega, by omega⟩, bound_fNot ⟨by omega, by omega⟩,
     bound_fCalcEc (by omega) (by omega) (by omega), bound_fCalcUc (by omega) (by omega) (by omega),
     bound_fCalcIc (by omega) (by omega) (by omega), bound_fCalcMc (by omega) (by omega) (by omega),
     bound_fCalcUc (by omega) (by omega) (by omega), bound_fCalcIc (by omega) (by omega) (by omega),
     bound_fCalcGateG (by omega) (by omega) (by omega) (by omega),
     bound_fCalcUc (by omega) (by omega) (by omega), bound_fCalcIc (by omega) (by omega) (by omega),
     bound_fCalcIc (by omega) (by omega) (by omega), bound_fCalcNc (by omega) (by omega)⟩⟩

theorem bound_fArithProvC1Var : Bound fArithProvC1Var 1 := by
  refine ⟨bound_fNatObject (by omega),
    bound_fNatObject (by omega), bound_fNatObject (by omega), bound_fNatObject (by omega),
    bound_fNatObject (by omega), bound_fSucc (by omega) (by omega),
    bound_fBeta (by omega) (by omega) (by omega) (by omega),
    ⟨⟨by omega, by omega⟩, bound_fNatObject (by omega),
     bound_fBeta (by omega) (by omega) (by omega) (by omega),
     ⟨bound_fCalcAxiom (by omega),
      ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
       bound_fBeta (by omega) (by omega) (by omega) (by omega),
       bound_fBeta (by omega) (by omega) (by omega) (by omega),
       bound_fCalcIc (by omega) (by omega) (by omega)⟩,
      ⟨⟨by omega, by omega⟩, bound_fNatObject (by omega),
       bound_fBeta (by omega) (by omega) (by omega) (by omega),
       bound_fCalcUc (by omega) (by omega) (by omega)⟩⟩⟩⟩

theorem bound_provCBox (φ : Formula) : Closed (provCBox φ) :=
  ⟨bound_fNum _ (by omega), bound_fArithProvC1Var⟩

/-! ### Part 4: Minimal ZF Model Arithmetic -/

section ZFPreds

variable {V : Type} (E : V → V → Prop)

/-- Predicates matching the ZF formulas. -/
def EmptyP (a : V) : Prop := ∀ x, ¬ E x a
def SuccP (a b : V) : Prop := ∀ x, E x b ↔ E x a ∨ x = a
def PairP (a b p : V) : Prop := ∀ x, E x p ↔ x = a ∨ x = b
def OrderedPairP (a b p : V) : Prop := ∃ s1 s2, PairP E a a s1 ∧ PairP E a b s2 ∧ PairP E s1 s2 p
def AtP (f x y : V) : Prop := ∃ p, E p f ∧ OrderedPairP E x y p
def FunctionOnP (f dom : V) : Prop :=
  (∀ x, E x dom → ∃ y, AtP E f x y ∧ ∀ y', AtP E f x y' → y' = y) ∧
  (∀ p, E p f → ∃ x y, E x dom ∧ OrderedPairP E x y p)
def InductiveP (a : V) : Prop :=
  (∃ e, EmptyP E e ∧ E e a) ∧ (∀ x, E x a → ∃ y, SuccP E x y ∧ E y a)
def OmegaP (w : V) : Prop :=
  InductiveP E w ∧ ∀ a, InductiveP E a → ∀ x, E x w → E x a
def NatObjP (x : V) : Prop := ∃ w, OmegaP E w ∧ E x w

theorem eval_fEmpty {a : Nat} {s : Nat → V} : eval E (fEmpty a) s ↔ EmptyP E (s a) := by
  simp [fEmpty, fNot, eval, pushValue, EmptyP]

theorem eval_fSucc {a b : Nat} {s : Nat → V} : eval E (fSucc a b) s ↔ SuccP E (s a) (s b) := by
  simp [fSucc, fIff, eval, pushValue, SuccP, iff_iff_implies_and_implies]

theorem eval_fPair {a b p : Nat} {s : Nat → V} : eval E (fPair a b p) s ↔ PairP E (s a) (s b) (s p) := by
  simp [fPair, fIff, eval, pushValue, PairP, iff_iff_implies_and_implies]

theorem eval_fOrderedPair {a b p : Nat} {s : Nat → V} :
    eval E (fOrderedPair a b p) s ↔ OrderedPairP E (s a) (s b) (s p) := by
  simp [fOrderedPair, eval, eval_fPair, pushValue, OrderedPairP]

theorem eval_fAt {f x y : Nat} {s : Nat → V} : eval E (fAt f x y) s ↔ AtP E (s f) (s x) (s y) := by
  simp [fAt, eval, eval_fOrderedPair, pushValue, AtP]

theorem eval_fFunctionOn {f d : Nat} {s : Nat → V} :
    eval E (fFunctionOn f d) s ↔ FunctionOnP E (s f) (s d) := by
  simp [fFunctionOn, eval, eval_fAt, eval_fOrderedPair, pushValue, FunctionOnP]

theorem eval_fInductive {a : Nat} {s : Nat → V} : eval E (fInductive a) s ↔ InductiveP E (s a) := by
  simp [fInductive, eval, eval_fEmpty, eval_fSucc, pushValue, InductiveP]

theorem eval_fOmega {w : Nat} {s : Nat → V} : eval E (fOmega w) s ↔ OmegaP E (s w) := by
  simp [fOmega, eval, eval_fInductive, pushValue, OmegaP]

theorem eval_fNatObject {x : Nat} {s : Nat → V} : eval E (fNatObject x) s ↔ NatObjP E (s x) := by
  simp [fNatObject, eval, eval_fOmega, pushValue, NatObjP]

end ZFPreds

section ZFArith

variable {V : Type} (E : V → V → Prop) (hNe : Nonempty V) (hMod : Model E)

private noncomputable def dummyV {V : Type} (hNe : Nonempty V) : V := Classical.choice hNe
private noncomputable def baseS {V : Type} (hNe : Nonempty V) : Nat → V := fun _ => dummyV hNe

theorem eval_allPrefix {n : Nat} {φ : Formula} {s : Nat → V}
    (h : eval E (allPrefix n φ) s) (ps : List V) (hlen : ps.length = n) :
    eval E φ (fun i => if i < n then ps.getD i (dummyV hNe) else s (i - n)) := by
  induction n generalizing φ s ps with
  | zero =>
    have hps : ps = [] := List.eq_nil_of_length_eq_zero hlen
    subst hps
    have heq : (fun i => if i < 0 then ([] : List V).getD i (dummyV hNe) else s (i - 0)) = s := by
      funext i; simp
    simpa [allPrefix, heq] using h
  | succ k ih =>
    cases ps with
    | nil => simp at hlen
    | cons p rest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have h' : eval E (allPrefix k (.all φ)) s := by
        clear ih hlen p rest
        induction k generalizing φ s with
        | zero => exact h
        | succ m ihm => exact fun x => ihm (h x)
      have h1 := ih h' rest hlen
      have h2 := h1 p
      have heq : pushValue (fun i => if i < k then rest.getD i (dummyV hNe) else s (i - k)) p =
          (fun i => if i < k + 1 then (p :: rest).getD i (dummyV hNe) else s (i - (k + 1))) := by
        funext i
        cases i with
        | zero => simp [pushValue]
        | succ j =>
          simp only [pushValue]
          by_cases hj : j < k
          · have hj1 : j + 1 < k + 1 := Nat.add_lt_add_right hj 1
            simp [hj, hj1]
          · have hj1 : ¬ (j + 1 < k + 1) := by omega
            have hsub : j + 1 - (k + 1) = j - k := by omega
            simp [hj, hj1, hsub]
      rwa [heq] at h2

include E hNe hMod

theorem zf_ext {a b : V} (h : ∀ z, E z a ↔ E z b) : a = b := by
  have hax := hMod fixedExt (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (baseS hNe)
  exact hax a b (fun z hz => (h z).mp hz) (fun z hz => (h z).mpr hz)

theorem zf_empty_exists : ∃ e : V, ∀ z, ¬ E z e := by
  have hax := hMod fixedEmpty (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) (baseS hNe)
  exact hax

theorem zf_pair_exists (a b : V) : ∃ p : V, ∀ z, E z p ↔ z = a ∨ z = b := by
  have hax := hMod fixedPair (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) (baseS hNe)
  rcases hax a b with ⟨p, hp⟩
  exact ⟨p, fun z => ⟨(hp z).1, (hp z).2⟩⟩

theorem zf_union_exists (a : V) : ∃ u : V, ∀ z, E z u ↔ ∃ w, E w a ∧ E z w := by
  have hax := hMod fixedUnion (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) (baseS hNe)
  rcases hax a with ⟨u, hu⟩
  exact ⟨u, fun z => ⟨fun hz => let ⟨w, h1, h2⟩ := (hu z).1 hz; ⟨w, h1, h2⟩,
                      fun ⟨w, h1, h2⟩ => (hu z).2 ⟨w, h1, h2⟩⟩⟩

theorem zf_foundation {a : V} (hne : ∃ x, E x a) : ∃ m, E m a ∧ ∀ y, E y m → ¬ E y a := by
  have hax := hMod fixedFoundation (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))) (baseS hNe)
  exact hax a hne

theorem zf_irrefl (a : V) : ¬ E a a := by
  intro haa
  rcases zf_pair_exists E hNe hMod a a with ⟨s, hs⟩
  have hne : ∃ x, E x s := ⟨a, (hs a).mpr (Or.inl rfl)⟩
  rcases zf_foundation E hNe hMod hne with ⟨m, hm, hmin⟩
  have hma : m = a := by rcases (hs m).mp hm with rfl | rfl <;> rfl
  subst hma
  exact hmin m haa ((hs m).mpr (Or.inl rfl))

theorem zf_not_cycle2 (a b : V) : ¬ (E a b ∧ E b a) := by
  rintro ⟨hab, hba⟩
  rcases zf_pair_exists E hNe hMod a b with ⟨p, hp⟩
  rcases zf_foundation E hNe hMod ⟨a, (hp a).mpr (Or.inl rfl)⟩ with ⟨m, hm, hmin⟩
  rcases (hp m).mp hm with rfl | rfl
  · exact hmin b hba ((hp b).mpr (Or.inr rfl))
  · exact hmin a hab ((hp a).mpr (Or.inl rfl))

theorem zf_omega_exists : ∃ w : V, eval E (fOmega 0) (pushValue (baseS hNe) w) := by
  have hax := hMod fixedOmega (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) (baseS hNe)
  exact hax

theorem zf_sep (n : Nat) (body : Formula) (hb : Bound body (n + 1)) (ps : List V) (hlen : ps.length = n) (A : V) :
    ∃ B : V, ∀ x : V, E x B ↔ E x A ∧ eval E body (pushValue (fun i => ps.getD i (dummyV hNe)) x) := by
  have hax := hMod (separationSchema n body) (Or.inr (Or.inl ⟨n, body, hb, rfl⟩)) (baseS hNe)
  have h1 := eval_allPrefix E hNe hax ps hlen
  rcases h1 A with ⟨B, hB⟩
  refine ⟨B, fun x => ?_⟩
  have hBx := hB x
  simp only [sourceIff, eval] at hBx
  have hrw : eval E (rename sepIndex body) (pushValue (pushValue (pushValue (fun i => if i < n then ps.getD i (dummyV hNe) else baseS hNe (i - n)) A) B) x) ↔
      eval E body (pushValue (fun i => ps.getD i (dummyV hNe)) x) := by
    rw [eval_rename]
    apply eval_bound hb
    intro i hi
    cases i with
    | zero => rfl
    | succ k =>
      have hk : k < n := Nat.lt_of_succ_lt_succ hi
      simp [sepIndex, pushValue, hk]
  constructor
  · intro hx; rcases hBx.1 hx with ⟨h1, h2⟩; exact ⟨h1, hrw.mp h2⟩
  · rintro ⟨h1, h2⟩; exact hBx.2 ⟨h1, hrw.mpr h2⟩

theorem empty_unique {a b : V} (ha : EmptyP E a) (hb : EmptyP E b) : a = b :=
  zf_ext E hNe hMod (fun z => ⟨fun h => False.elim (ha z h), fun h => False.elim (hb z h)⟩)

theorem pair_unique {a b p q : V} (hp : PairP E a b p) (hq : PairP E a b q) : p = q :=
  zf_ext E hNe hMod (fun z => (hp z).trans (hq z).symm)

theorem succ_exists (a : V) : ∃ b : V, SuccP E a b := by
  rcases zf_pair_exists E hNe hMod a a with ⟨sa, hsa⟩
  rcases zf_pair_exists E hNe hMod a sa with ⟨p, hp⟩
  rcases zf_union_exists E hNe hMod p with ⟨b, hb⟩
  refine ⟨b, fun x => ?_⟩
  rw [hb x]
  constructor
  · rintro ⟨w, hw, hxw⟩
    rcases (hp w).mp hw with rfl | rfl
    · exact Or.inl hxw
    · rcases (hsa x).mp hxw with rfl | rfl <;> exact Or.inr rfl
  · rintro (hxa | hxa)
    · exact ⟨a, (hp a).mpr (Or.inl rfl), hxa⟩
    · subst hxa; exact ⟨sa, (hp sa).mpr (Or.inr rfl), (hsa x).mpr (Or.inl rfl)⟩

theorem succ_unique {a b c : V} (hb : SuccP E a b) (hc : SuccP E a c) : b = c :=
  zf_ext E hNe hMod (fun z => (hb z).trans (hc z).symm)

theorem succ_inj {a b c : V} (ha : SuccP E a c) (hb : SuccP E b c) : a = b := by
  have hab : E a b ∨ a = b := (hb a).mp ((ha a).mpr (Or.inr rfl))
  have hba : E b a ∨ b = a := (ha b).mp ((hb b).mpr (Or.inr rfl))
  rcases hab with h1 | rfl
  · rcases hba with h2 | rfl
    · exact False.elim (zf_not_cycle2 E hNe hMod a b ⟨h1, h2⟩)
    · rfl
  · rfl

theorem orderedPair_exists (a b : V) : ∃ p : V, OrderedPairP E a b p := by
  rcases zf_pair_exists E hNe hMod a a with ⟨s1, hs1⟩
  rcases zf_pair_exists E hNe hMod a b with ⟨s2, hs2⟩
  rcases zf_pair_exists E hNe hMod s1 s2 with ⟨p, hp⟩
  exact ⟨p, s1, s2, hs1, hs2, hp⟩

theorem orderedPair_inj {a b c d p : V}
    (h1 : OrderedPairP E a b p) (h2 : OrderedPairP E c d p) : a = c ∧ b = d := by
  rcases h1 with ⟨s1, s2, hs1, hs2, hp1⟩
  rcases h2 with ⟨t1, t2, ht1, ht2, hp2⟩
  have hs1_in : s1 = t1 ∨ s1 = t2 := (hp2 s1).mp ((hp1 s1).mpr (Or.inl rfl))
  have ha_eq_c : a = c := by
    rcases hs1_in with rfl | rfl
    · rcases (ht1 a).mp ((hs1 a).mpr (Or.inl rfl)) with rfl | rfl <;> rfl
    · have hc_eq_a : c = a := by
        rcases (hs1 c).mp ((ht2 c).mpr (Or.inl rfl)) with rfl | rfl <;> rfl
      exact hc_eq_a.symm
  subst ha_eq_c
  have ht1_s1 : t1 = s1 := pair_unique E hNe hMod ht1 hs1
  rw [ht1_s1] at ht1 hp2
  refine ⟨rfl, ?_⟩
  by_cases hba : b = a
  · subst hba
    have hs2_s1 : s2 = s1 := pair_unique E hNe hMod hs2 hs1
    rw [hs2_s1] at hs2 hp1
    have ht2_in : t2 = s1 := by
      rcases (hp1 t2).mp ((hp2 t2).mpr (Or.inr rfl)) with h | h <;> exact h
    rw [ht2_in] at ht2
    rcases (hs1 d).mp ((ht2 d).mpr (Or.inr rfl)) with rfl | rfl <;> rfl
  · have hs2_ne : s2 ≠ s1 := by
      intro heq; rw [heq] at hs2
      rcases (hs1 b).mp ((hs2 b).mpr (Or.inr rfl)) with h | h <;> exact hba h
    have hs2_t2 : s2 = t2 := by
      rcases (hp2 s2).mp ((hp1 s2).mpr (Or.inr rfl)) with h | h
      · exact False.elim (hs2_ne h)
      · exact h
    rw [hs2_t2] at hs2
    rcases (ht2 b).mp ((hs2 b).mpr (Or.inr rfl)) with rfl | rfl
    · exact False.elim (hba rfl)
    · rfl

theorem omega_unique {w1 w2 : V} (h1 : OmegaP E w1) (h2 : OmegaP E w2) : w1 = w2 :=
  zf_ext E hNe hMod (fun z => ⟨h1.2 w2 h2.1 z, h2.2 w1 h1.1 z⟩)

noncomputable def emptyObj : V := Classical.choose (zf_empty_exists E hNe hMod)
theorem emptyObj_spec : EmptyP E (emptyObj E hNe hMod) :=
  Classical.choose_spec (zf_empty_exists E hNe hMod)

noncomputable def succObj (a : V) : V := Classical.choose (succ_exists E hNe hMod a)
theorem succObj_spec (a : V) : SuccP E a (succObj E hNe hMod a) :=
  Classical.choose_spec (succ_exists E hNe hMod a)

noncomputable def omegaObj : V := Classical.choose (zf_omega_exists E hNe hMod)
theorem omegaObj_spec : OmegaP E (omegaObj E hNe hMod) := by
  have h := Classical.choose_spec (zf_omega_exists E hNe hMod)
  exact (eval_fOmega E).mp h

noncomputable def natObj : Nat → V
  | 0 => emptyObj E hNe hMod
  | k + 1 => succObj E hNe hMod (natObj k)

theorem natObj_mem_omega (n : Nat) : E (natObj E hNe hMod n) (omegaObj E hNe hMod) := by
  induction n with
  | zero =>
    dsimp only [natObj]
    rcases (omegaObj_spec E hNe hMod).1.1 with ⟨e, he, hew⟩
    have : e = emptyObj E hNe hMod := empty_unique E hNe hMod he (emptyObj_spec E hNe hMod)
    rwa [← this]
  | succ k ih =>
    dsimp only [natObj]
    rcases (omegaObj_spec E hNe hMod).1.2 _ ih with ⟨y, hy, hyw⟩
    have : y = succObj E hNe hMod (natObj E hNe hMod k) :=
      succ_unique E hNe hMod hy (succObj_spec E hNe hMod _)
    rwa [← this]

theorem natObj_natObjP (n : Nat) : NatObjP E (natObj E hNe hMod n) :=
  ⟨omegaObj E hNe hMod, omegaObj_spec E hNe hMod, natObj_mem_omega E hNe hMod n⟩

theorem natObjP_iff {x : V} : NatObjP E x ↔ E x (omegaObj E hNe hMod) := by
  constructor
  · rintro ⟨w, hw, hxw⟩
    have := omega_unique E hNe hMod hw (omegaObj_spec E hNe hMod)
    rwa [← this]
  · intro hx
    exact ⟨omegaObj E hNe hMod, omegaObj_spec E hNe hMod, hx⟩

theorem eval_fNum (k : Nat) {a : Nat} {s : Nat → V} :
    eval E (fNum k a) s ↔ s a = natObj E hNe hMod k := by
  induction k generalizing a s with
  | zero =>
    rw [fNum, eval_fEmpty]
    constructor
    · intro h; exact empty_unique E hNe hMod h (emptyObj_spec E hNe hMod)
    · intro h; rw [h]; exact emptyObj_spec E hNe hMod
  | succ k ih =>
    simp only [fNum, eval, ih, eval_fSucc, pushValue]
    constructor
    · rintro ⟨x, rfl, hs⟩
      exact succ_unique E hNe hMod hs (succObj_spec E hNe hMod _)
    · intro h
      exact ⟨natObj E hNe hMod k, rfl, h ▸ succObj_spec E hNe hMod _⟩

theorem mem_natObj_iff (n : Nat) {x : V} :
    E x (natObj E hNe hMod n) ↔ ∃ k < n, x = natObj E hNe hMod k := by
  induction n with
  | zero =>
    constructor
    · intro h; exact False.elim (emptyObj_spec E hNe hMod x h)
    · rintro ⟨k, hk, _⟩; omega
  | succ m ih =>
    rw [natObj, succObj_spec E hNe hMod]
    constructor
    · rintro (h | rfl)
      · rcases ih.mp h with ⟨k, hk, rfl⟩
        exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
      · exact ⟨m, Nat.lt_succ_self m, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact Or.inl (ih.mpr ⟨k, hlt, rfl⟩)
      · exact Or.inr rfl

theorem natObj_inj {m n : Nat} (h : natObj E hNe hMod m = natObj E hNe hMod n) : m = n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ k =>
      have hk : E (natObj E hNe hMod k) (natObj E hNe hMod (k + 1)) :=
        (succObj_spec E hNe hMod _ _).mpr (Or.inr rfl)
      rw [← h] at hk
      exact False.elim (emptyObj_spec E hNe hMod _ hk)
  | succ m ih =>
    cases n with
    | zero =>
      have hm : E (natObj E hNe hMod m) (natObj E hNe hMod (m + 1)) :=
        (succObj_spec E hNe hMod _ _).mpr (Or.inr rfl)
      rw [h] at hm
      exact False.elim (emptyObj_spec E hNe hMod _ hm)
    | succ k =>
      have hk : SuccP E (natObj E hNe hMod k) (natObj E hNe hMod (m + 1)) := by
        rw [h]; exact succObj_spec E hNe hMod (natObj E hNe hMod k)
      have := succ_inj E hNe hMod (succObj_spec E hNe hMod (natObj E hNe hMod m)) hk
      exact congrArg Nat.succ (ih this)

theorem functionOn_empty : FunctionOnP E (emptyObj E hNe hMod) (natObj E hNe hMod 0) := by
  refine ⟨fun x hx => False.elim (emptyObj_spec E hNe hMod x hx),
          fun p hp => False.elim (emptyObj_spec E hNe hMod p hp)⟩

theorem functionOn_extend {n : Nat} {f : V} (hf : FunctionOnP E f (natObj E hNe hMod n)) (y : V) :
    ∃ f' : V, FunctionOnP E f' (natObj E hNe hMod (n + 1)) ∧
      AtP E f' (natObj E hNe hMod n) y ∧
      ∀ k < n, ∀ z, AtP E f' (natObj E hNe hMod k) z ↔ AtP E f (natObj E hNe hMod k) z := by
  rcases orderedPair_exists E hNe hMod (natObj E hNe hMod n) y with ⟨p0, hp0⟩
  rcases zf_pair_exists E hNe hMod p0 p0 with ⟨sp0, hsp0⟩
  rcases zf_pair_exists E hNe hMod f sp0 with ⟨u0, hu0⟩
  rcases zf_union_exists E hNe hMod u0 with ⟨f', hf'⟩
  have hmem : ∀ q, E q f' ↔ E q f ∨ q = p0 := by
    intro q
    rw [hf' q]
    constructor
    · rintro ⟨w, hw, hqw⟩
      rcases (hu0 w).mp hw with rfl | rfl
      · exact Or.inl hqw
      · rcases (hsp0 q).mp hqw with rfl | rfl <;> exact Or.inr rfl
    · rintro (hqf | hq)
      · exact ⟨f, (hu0 f).mpr (Or.inl rfl), hqf⟩
      · subst hq; exact ⟨sp0, (hu0 sp0).mpr (Or.inr rfl), (hsp0 q).mpr (Or.inl rfl)⟩
  have hat_n : ∀ z, AtP E f' (natObj E hNe hMod n) z ↔ z = y := by
    intro z
    constructor
    · rintro ⟨q, hqf', hqop⟩
      rcases (hmem q).mp hqf' with hqf | rfl
      · rcases hf.2 q hqf with ⟨x, y', hxd, hxop⟩
        have hx_eq := (orderedPair_inj E hNe hMod hqop hxop).1
        rw [← hx_eq] at hxd
        rcases (mem_natObj_iff E hNe hMod n).mp hxd with ⟨k, hkn, heq⟩
        have := natObj_inj E hNe hMod heq
        omega
      · exact (orderedPair_inj E hNe hMod hqop hp0).2
    · rintro rfl
      exact ⟨p0, (hmem p0).mpr (Or.inr rfl), hp0⟩
  have hat_lt : ∀ k < n, ∀ z, AtP E f' (natObj E hNe hMod k) z ↔ AtP E f (natObj E hNe hMod k) z := by
    intro k hk z
    constructor
    · rintro ⟨q, hqf', hqop⟩
      rcases (hmem q).mp hqf' with hqf | rfl
      · exact ⟨q, hqf, hqop⟩
      · have hkn := natObj_inj E hNe hMod (orderedPair_inj E hNe hMod hqop hp0).1
        omega
    · rintro ⟨q, hqf, hqop⟩
      exact ⟨q, (hmem q).mpr (Or.inl hqf), hqop⟩
  refine ⟨f', ⟨?_, ?_⟩, (hat_n y).mpr rfl, hat_lt⟩
  · intro x hx
    rcases (mem_natObj_iff E hNe hMod (n + 1)).mp hx with ⟨k, hkn, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hkn with hlt | rfl
    · rcases hf.1 (natObj E hNe hMod k) ((mem_natObj_iff E hNe hMod n).mpr ⟨k, hlt, rfl⟩) with ⟨v, hv, huniq⟩
      exact ⟨v, (hat_lt k hlt v).mpr hv, fun v' hv' => huniq v' ((hat_lt k hlt v').mp hv')⟩
    · exact ⟨y, (hat_n y).mpr rfl, fun v' hv' => (hat_n v').mp hv'⟩
  · intro q hqf'
    rcases (hmem q).mp hqf' with hqf | rfl
    · rcases hf.2 q hqf with ⟨x, v, hxd, hqop⟩
      exact ⟨x, v, (succObj_spec E hNe hMod _ _).mpr (Or.inl hxd), hqop⟩
    · exact ⟨natObj E hNe hMod n, y, (succObj_spec E hNe hMod _ _).mpr (Or.inr rfl), hp0⟩

theorem eval_fAdd_natObj (m n : Nat) {a b c : Nat} {s : Nat → V}
    (ha : s a = natObj E hNe hMod m) (hb : s b = natObj E hNe hMod n) :
    eval E (fAdd a b c) s ↔ s c = natObj E hNe hMod (m + n) := by
  constructor
  · intro h
    simp only [fAdd, eval, eval_fNatObject, eval_fEmpty, eval_fSucc, eval_fFunctionOn, eval_fAt, pushValue] at h
    rcases h with ⟨_, _, _, e0, b1, f, he0, hb1, hf, hf0, hfc, _, hstep⟩
    have he0' : e0 = natObj E hNe hMod 0 := empty_unique E hNe hMod he0 (emptyObj_spec E hNe hMod)
    have hb1' : b1 = natObj E hNe hMod (n + 1) := succ_unique E hNe hMod (hb ▸ hb1) (succObj_spec E hNe hMod _)
    subst he0'; subst hb1'
    have hval : ∀ k ≤ n, AtP E f (natObj E hNe hMod k) (natObj E hNe hMod (m + k)) := by
      intro k hk
      induction k with
      | zero => simpa [ha] using hf0
      | succ k ih =>
        have hklt : k < n := Nat.lt_of_succ_le hk
        have hmemk : E (natObj E hNe hMod k) (s b) := by
          rw [hb]; exact (mem_natObj_iff E hNe hMod n).mpr ⟨k, hklt, rfl⟩
        rcases hstep (natObj E hNe hMod k) hmemk with ⟨sk, vk, vsk, hsk, hfk, hfsk, hsuccv⟩
        have hsk' : sk = natObj E hNe hMod (k + 1) := succ_unique E hNe hMod hsk (succObj_spec E hNe hMod _)
        subst hsk'
        have hdomk : E (natObj E hNe hMod k) (natObj E hNe hMod (n + 1)) :=
          (mem_natObj_iff E hNe hMod (n + 1)).mpr ⟨k, by omega, rfl⟩
        rcases hf.1 _ hdomk with ⟨u, _, huniq⟩
        have hvk : vk = natObj E hNe hMod (m + k) :=
          (huniq vk hfk).trans (huniq _ (ih (Nat.le_of_lt hklt))).symm
        subst hvk
        have hvsk : vsk = natObj E hNe hMod (m + k + 1) :=
          succ_unique E hNe hMod hsuccv (succObj_spec E hNe hMod _)
        simpa [hvsk, Nat.add_assoc] using hfsk
    have hdomn : E (natObj E hNe hMod n) (natObj E hNe hMod (n + 1)) :=
      (mem_natObj_iff E hNe hMod (n + 1)).mpr ⟨n, Nat.lt_succ_self n, rfl⟩
    rcases hf.1 _ hdomn with ⟨u, _, huniq⟩
    exact (huniq (s c) (hb ▸ hfc)).trans (huniq _ (hval n (Nat.le_refl n))).symm
  · intro hc
    have hbuild : ∀ k : Nat, ∃ f : V, FunctionOnP E f (natObj E hNe hMod (k + 1)) ∧
        ∀ j ≤ k, AtP E f (natObj E hNe hMod j) (natObj E hNe hMod (m + j)) := by
      intro k
      induction k with
      | zero =>
        rcases functionOn_extend E hNe hMod (functionOn_empty E hNe hMod) (natObj E hNe hMod m) with ⟨f, hf, hat, _⟩
        exact ⟨f, hf, fun j hj => by have hj0 : j = 0 := (by omega); rw [hj0]; exact hat⟩
      | succ k ih =>
        rcases ih with ⟨f, hf, hval⟩
        rcases functionOn_extend E hNe hMod hf (natObj E hNe hMod (m + (k + 1))) with ⟨f', hf', hat, hlt⟩
        refine ⟨f', hf', fun j hj => ?_⟩
        rcases Nat.lt_or_eq_of_le hj with hltj | rfl
        · exact (hlt j hltj _).mpr (hval j (Nat.le_of_lt_succ hltj))
        · exact hat
    rcases hbuild n with ⟨f, hf, hval⟩
    simp only [fAdd, eval, eval_fNatObject, eval_fEmpty, eval_fSucc, eval_fFunctionOn, eval_fAt, pushValue]
    refine ⟨ha ▸ natObj_natObjP E hNe hMod m, hb ▸ natObj_natObjP E hNe hMod n, hc ▸ natObj_natObjP E hNe hMod (m + n),
      emptyObj E hNe hMod, natObj E hNe hMod (n + 1), f,
      emptyObj_spec E hNe hMod, hb ▸ succObj_spec E hNe hMod _, hf,
      ha ▸ hval 0 (Nat.zero_le n), hb ▸ hc ▸ hval n (Nat.le_refl n), ?_, ?_⟩
    · intro x y hxd hat
      rcases (mem_natObj_iff E hNe hMod (n + 1)).mp hxd with ⟨j, hjn, rfl⟩
      rcases hf.1 _ hxd with ⟨u, _, huniq⟩
      have hy : y = natObj E hNe hMod (m + j) :=
        (huniq y hat).trans (huniq _ (hval j (Nat.le_of_lt_succ hjn))).symm
      exact hy ▸ natObj_natObjP E hNe hMod (m + j)
    · intro x hx
      rw [hb] at hx
      rcases (mem_natObj_iff E hNe hMod n).mp hx with ⟨j, hjn, rfl⟩
      exact ⟨natObj E hNe hMod (j + 1), natObj E hNe hMod (m + j), natObj E hNe hMod (m + j + 1),
        succObj_spec E hNe hMod _, hval j (Nat.le_of_lt hjn), hval (j + 1) hjn,
        succObj_spec E hNe hMod _⟩

theorem eval_fMul_natObj (m n : Nat) {a b c : Nat} {s : Nat → V}
    (ha : s a = natObj E hNe hMod m) (hb : s b = natObj E hNe hMod n) :
    eval E (fMul a b c) s ↔ s c = natObj E hNe hMod (m * n) := by
  constructor
  · intro h
    simp only [fMul, eval, eval_fNatObject, eval_fEmpty, eval_fSucc, eval_fFunctionOn, eval_fAt, pushValue] at h
    rcases h with ⟨_, _, _, e0, b1, f, he0, hb1, hf, hf0, hfc, _, hstep⟩
    have he0' : e0 = natObj E hNe hMod 0 := empty_unique E hNe hMod he0 (emptyObj_spec E hNe hMod)
    have hb1' : b1 = natObj E hNe hMod (n + 1) := succ_unique E hNe hMod (hb ▸ hb1) (succObj_spec E hNe hMod _)
    subst he0'; subst hb1'
    have hval : ∀ k ≤ n, AtP E f (natObj E hNe hMod k) (natObj E hNe hMod (m * k)) := by
      intro k hk
      induction k with
      | zero => simpa using hf0
      | succ k ih =>
        have hklt : k < n := Nat.lt_of_succ_le hk
        have hmemk : E (natObj E hNe hMod k) (s b) := by
          rw [hb]; exact (mem_natObj_iff E hNe hMod n).mpr ⟨k, hklt, rfl⟩
        rcases hstep (natObj E hNe hMod k) hmemk with ⟨sk, vk, vsk, hsk, hfk, hfsk, hadd⟩
        have hsk' : sk = natObj E hNe hMod (k + 1) := succ_unique E hNe hMod hsk (succObj_spec E hNe hMod _)
        subst hsk'
        have hdomk : E (natObj E hNe hMod k) (natObj E hNe hMod (n + 1)) :=
          (mem_natObj_iff E hNe hMod (n + 1)).mpr ⟨k, by omega, rfl⟩
        rcases hf.1 _ hdomk with ⟨u, _, huniq⟩
        have hvk : vk = natObj E hNe hMod (m * k) :=
          (huniq vk hfk).trans (huniq _ (ih (Nat.le_of_lt hklt))).symm
        subst hvk
        have hvsk : vsk = natObj E hNe hMod (m * k + m) :=
          (eval_fAdd_natObj E hNe hMod (m * k) m (a := 1) (b := a + 7) (c := 0)
            (s := pushValue (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue s (natObj E hNe hMod 0)) (natObj E hNe hMod (n + 1))) f) (natObj E hNe hMod k)) (natObj E hNe hMod (k + 1))) (natObj E hNe hMod (m * k))) vsk)
            rfl (by simpa [pushValue] using ha)).mp hadd
        simpa [hvsk, Nat.mul_succ] using hfsk
    have hdomn : E (natObj E hNe hMod n) (natObj E hNe hMod (n + 1)) :=
      (mem_natObj_iff E hNe hMod (n + 1)).mpr ⟨n, Nat.lt_succ_self n, rfl⟩
    rcases hf.1 _ hdomn with ⟨u, _, huniq⟩
    exact (huniq (s c) (hb ▸ hfc)).trans (huniq _ (hval n (Nat.le_refl n))).symm
  · intro hc
    have hbuild : ∀ k : Nat, ∃ f : V, FunctionOnP E f (natObj E hNe hMod (k + 1)) ∧
        ∀ j ≤ k, AtP E f (natObj E hNe hMod j) (natObj E hNe hMod (m * j)) := by
      intro k
      induction k with
      | zero =>
        rcases functionOn_extend E hNe hMod (functionOn_empty E hNe hMod) (natObj E hNe hMod 0) with ⟨f, hf, hat, _⟩
        exact ⟨f, hf, fun j hj => by have hj0 : j = 0 := (by omega); rw [hj0]; exact hat⟩
      | succ k ih =>
        rcases ih with ⟨f, hf, hval⟩
        rcases functionOn_extend E hNe hMod hf (natObj E hNe hMod (m * (k + 1))) with ⟨f', hf', hat, hlt⟩
        refine ⟨f', hf', fun j hj => ?_⟩
        rcases Nat.lt_or_eq_of_le hj with hltj | rfl
        · exact (hlt j hltj _).mpr (hval j (Nat.le_of_lt_succ hltj))
        · exact hat
    rcases hbuild n with ⟨f, hf, hval⟩
    simp only [fMul, eval, eval_fNatObject, eval_fEmpty, eval_fSucc, eval_fFunctionOn, eval_fAt, pushValue]
    refine ⟨ha ▸ natObj_natObjP E hNe hMod m, hb ▸ natObj_natObjP E hNe hMod n, hc ▸ natObj_natObjP E hNe hMod (m * n),
      emptyObj E hNe hMod, natObj E hNe hMod (n + 1), f,
      emptyObj_spec E hNe hMod, hb ▸ succObj_spec E hNe hMod _, hf,
      hval 0 (Nat.zero_le n), hb ▸ hc ▸ hval n (Nat.le_refl n), ?_, ?_⟩
    · intro x y hxd hat
      rcases (mem_natObj_iff E hNe hMod (n + 1)).mp hxd with ⟨j, hjn, rfl⟩
      rcases hf.1 _ hxd with ⟨u, _, huniq⟩
      have hy : y = natObj E hNe hMod (m * j) :=
        (huniq y hat).trans (huniq _ (hval j (Nat.le_of_lt_succ hjn))).symm
      exact hy ▸ natObj_natObjP E hNe hMod (m * j)
    · intro x hx
      rw [hb] at hx
      rcases (mem_natObj_iff E hNe hMod n).mp hx with ⟨j, hjn, rfl⟩
      refine ⟨natObj E hNe hMod (j + 1), natObj E hNe hMod (m * j), natObj E hNe hMod (m * j + m),
        succObj_spec E hNe hMod _, hval j (Nat.le_of_lt hjn), by simpa [Nat.mul_succ] using hval (j + 1) hjn, ?_⟩
      exact (eval_fAdd_natObj E hNe hMod (m * j) m (a := 1) (b := a + 7) (c := 0)
        (s := pushValue (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue s (emptyObj E hNe hMod)) (natObj E hNe hMod (n + 1))) f) (natObj E hNe hMod j)) (natObj E hNe hMod (j + 1))) (natObj E hNe hMod (m * j))) (natObj E hNe hMod (m * j + m)))
        rfl (by simpa [pushValue] using ha)).mpr rfl

/-! #### Order on ω (for uniqueness of `z` in `fCantor` even if `z` is nonstandard) -/

theorem omega_mem_trans : ∀ x, E x (omegaObj E hNe hMod) → ∀ y, E y x → ∀ u, E u y → E u x := by
  let body : Formula := .all (.imp (.mem 0 1) (.all (.imp (.mem 0 1) (.mem 0 2))))
  have hb : Bound body 1 := ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩
  rcases zf_sep E hNe hMod 0 body hb [] rfl (omegaObj E hNe hMod) with ⟨S, hS⟩
  have hInd : InductiveP E S := by
    refine ⟨⟨emptyObj E hNe hMod, emptyObj_spec E hNe hMod, (hS _).mpr ⟨natObj_mem_omega E hNe hMod 0, ?_⟩⟩, ?_⟩
    · intro y hy; exact False.elim (emptyObj_spec E hNe hMod y hy)
    · intro x hx
      rcases (hS x).mp hx with ⟨hxw, hxt⟩
      refine ⟨succObj E hNe hMod x, succObj_spec E hNe hMod x, (hS _).mpr ⟨?_, ?_⟩⟩
      · rcases (omegaObj_spec E hNe hMod).1.2 x hxw with ⟨y, hy, hyw⟩
        have := succ_unique E hNe hMod hy (succObj_spec E hNe hMod x)
        rwa [← this]
      · intro y hy u hu
        rcases (succObj_spec E hNe hMod x y).mp hy with hyx | hyx
        · exact (succObj_spec E hNe hMod x u).mpr (Or.inl (hxt y hyx u hu))
        · subst hyx; exact (succObj_spec E hNe hMod y u).mpr (Or.inl hu)
  intro x hxw
  exact ((hS x).mp ((omegaObj_spec E hNe hMod).2 S hInd x hxw)).2

theorem omega_succ_mono : ∀ y, E y (omegaObj E hNe hMod) → ∀ i, E i y →
    E (succObj E hNe hMod i) (succObj E hNe hMod y) := by
  let body : Formula := .all (.imp (.mem 0 1) (.ex (.and (fSucc 1 0) (.ex (.and (fSucc 3 0) (.mem 1 0))))))
  have hb : Bound body 1 := ⟨⟨by omega, by omega⟩, ⟨bound_fSucc (by omega) (by omega),
    bound_fSucc (by omega) (by omega), ⟨by omega, by omega⟩⟩⟩
  rcases zf_sep E hNe hMod 0 body hb [] rfl (omegaObj E hNe hMod) with ⟨S, hS⟩
  have hInd : InductiveP E S := by
    refine ⟨⟨emptyObj E hNe hMod, emptyObj_spec E hNe hMod, (hS _).mpr ⟨natObj_mem_omega E hNe hMod 0, ?_⟩⟩, ?_⟩
    · intro i hi; exact False.elim (emptyObj_spec E hNe hMod i hi)
    · intro y hy
      rcases (hS y).mp hy with ⟨hyw, hym⟩
      refine ⟨succObj E hNe hMod y, succObj_spec E hNe hMod y, (hS _).mpr ⟨?_, ?_⟩⟩
      · rcases (omegaObj_spec E hNe hMod).1.2 y hyw with ⟨z, hz, hzw⟩
        have := succ_unique E hNe hMod hz (succObj_spec E hNe hMod y)
        rwa [← this]
      · intro i hi
        refine ⟨succObj E hNe hMod i, (eval_fSucc E).mpr (succObj_spec E hNe hMod i),
                succObj E hNe hMod (succObj E hNe hMod y), (eval_fSucc E).mpr (succObj_spec E hNe hMod _), ?_⟩
        rcases (succObj_spec E hNe hMod y i).mp hi with hiy | rfl
        · rcases hym i hiy with ⟨si, hsi, sy, hsy, hmem⟩
          have hsi' := succ_unique E hNe hMod ((eval_fSucc E).mp hsi) (succObj_spec E hNe hMod i)
          have hsy' := succ_unique E hNe hMod ((eval_fSucc E).mp hsy) (succObj_spec E hNe hMod y)
          subst hsi'; subst hsy'
          exact (succObj_spec E hNe hMod _ _).mpr (Or.inl hmem)
        · exact (succObj_spec E hNe hMod _ _).mpr (Or.inr rfl)
  intro y hyw i hi
  rcases ((hS y).mp ((omegaObj_spec E hNe hMod).2 S hInd y hyw)).2 i hi with ⟨si, hsi, sy, hsy, hmem⟩
  have hsi' := succ_unique E hNe hMod ((eval_fSucc E).mp hsi) (succObj_spec E hNe hMod i)
  have hsy' := succ_unique E hNe hMod ((eval_fSucc E).mp hsy) (succObj_spec E hNe hMod y)
  subst hsi'; subst hsy'
  exact hmem

theorem fAdd_two_eq {a b c : Nat} {s : Nat → V}
    (hb : s b = natObj E hNe hMod 2) (h : eval E (fAdd a b c) s) :
    s c = succObj E hNe hMod (succObj E hNe hMod (s a)) := by
  simp only [fAdd, eval, eval_fNatObject, eval_fEmpty, eval_fSucc, eval_fFunctionOn, eval_fAt, pushValue] at h
  rcases h with ⟨_, _, _, e0, b1, f, he0, hb1, hf, hf0, hfc, _, hstep⟩
  have he0' : e0 = natObj E hNe hMod 0 := empty_unique E hNe hMod he0 (emptyObj_spec E hNe hMod)
  have hb1' : b1 = natObj E hNe hMod 3 := succ_unique E hNe hMod (hb ▸ hb1) (succObj_spec E hNe hMod (natObj E hNe hMod 2))
  subst he0'; subst hb1'
  have hmem0 : E (natObj E hNe hMod 0) (s b) := by
    rw [hb]; exact (mem_natObj_iff E hNe hMod 2).mpr ⟨0, by omega, rfl⟩
  rcases hstep _ hmem0 with ⟨s0, v0, v1, hs0, hf0', hf1, hsv0⟩
  have hs0' : s0 = natObj E hNe hMod 1 := succ_unique E hNe hMod hs0 (succObj_spec E hNe hMod _)
  subst hs0'
  have hv0 : v0 = s a := by
    rcases hf.1 _ ((mem_natObj_iff E hNe hMod 3).mpr ⟨0, by omega, rfl⟩) with ⟨u, _, huniq⟩
    exact (huniq v0 hf0').trans (huniq (s a) hf0).symm
  subst hv0
  have hv1 : v1 = succObj E hNe hMod (s a) := succ_unique E hNe hMod hsv0 (succObj_spec E hNe hMod (s a))
  subst hv1
  have hmem1 : E (natObj E hNe hMod 1) (s b) := by
    rw [hb]; exact (mem_natObj_iff E hNe hMod 2).mpr ⟨1, by omega, rfl⟩
  rcases hstep _ hmem1 with ⟨s1, u1, u2, hs1, hfu1, hfu2, hsu1⟩
  have hs1' : s1 = natObj E hNe hMod 2 := succ_unique E hNe hMod hs1 (succObj_spec E hNe hMod _)
  subst hs1'
  have hu1 : u1 = succObj E hNe hMod (s a) := by
    rcases hf.1 _ ((mem_natObj_iff E hNe hMod 3).mpr ⟨1, by omega, rfl⟩) with ⟨u, _, huniq⟩
    exact (huniq u1 hfu1).trans (huniq _ hf1).symm
  subst hu1
  have hu2 : u2 = succObj E hNe hMod (succObj E hNe hMod (s a)) := succ_unique E hNe hMod hsu1 (succObj_spec E hNe hMod _)
  subst hu2
  rcases hf.1 _ ((mem_natObj_iff E hNe hMod 3).mpr ⟨2, by omega, rfl⟩) with ⟨u, _, huniq⟩
  exact (huniq (s c) (hb ▸ hfc)).trans (huniq _ hfu2).symm

theorem mul_two_le_natObj {a b c : Nat} {s : Nat → V} {k : Nat}
    (ha : s a = natObj E hNe hMod 2) (hc : s c = natObj E hNe hMod k)
    (h : eval E (fMul a b c) s) :
    ∃ r ≤ k, s b = natObj E hNe hMod r := by
  simp only [fMul, eval, eval_fNatObject, eval_fEmpty, eval_fSucc, eval_fFunctionOn, eval_fAt, pushValue] at h
  rcases h with ⟨_, hzw_p, _, e0, z1, f, he0, hz1, hf, hf0, hfc, hrange, hstep⟩
  have hzw : E (s b) (omegaObj E hNe hMod) := (natObjP_iff E hNe hMod).mp hzw_p
  have he0' : e0 = emptyObj E hNe hMod := empty_unique E hNe hMod he0 (emptyObj_spec E hNe hMod)
  have hz1' : z1 = succObj E hNe hMod (s b) := succ_unique E hNe hMod hz1 (succObj_spec E hNe hMod (s b))
  subst he0'; subst hz1'
  let body : Formula := .imp (.mem 0 1) (.all (.imp (fAt 3 1 0) (.or (.eq 1 0) (.mem 1 0))))
  have hb : Bound body 3 := ⟨⟨by omega, by omega⟩, ⟨bound_fAt (by omega) (by omega) (by omega), ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩⟩
  rcases zf_sep E hNe hMod 2 body hb [succObj E hNe hMod (s b), f] rfl (omegaObj E hNe hMod) with ⟨S, hS⟩
  have hInd : InductiveP E S := by
    refine ⟨⟨emptyObj E hNe hMod, emptyObj_spec E hNe hMod, (hS _).mpr ⟨natObj_mem_omega E hNe hMod 0, ?_⟩⟩, ?_⟩
    · intro h0z y hy
      have hy0 : y = emptyObj E hNe hMod := by
        rcases hf.1 _ h0z with ⟨u, _, huniq⟩
        exact (huniq y ((eval_fAt E).mp hy)).trans (huniq _ hf0).symm
      exact Or.inl hy0.symm
    · intro i hi
      rcases (hS i).mp hi with ⟨hiw, hip⟩
      refine ⟨succObj E hNe hMod i, succObj_spec E hNe hMod i, (hS _).mpr ⟨?_, ?_⟩⟩
      · rcases (omegaObj_spec E hNe hMod).1.2 i hiw with ⟨y, hy, hyw⟩
        have := succ_unique E hNe hMod hy (succObj_spec E hNe hMod i)
        rwa [← this]
      · intro hsiz y hy
        have hiz : E i (s b) := by
          rcases (succObj_spec E hNe hMod (s b) _).mp hsiz with h1 | h2
          · exact omega_mem_trans E hNe hMod (s b) hzw (succObj E hNe hMod i) h1 i ((succObj_spec E hNe hMod i i).mpr (Or.inr rfl))
          · rw [← h2]; exact (succObj_spec E hNe hMod i i).mpr (Or.inr rfl)
        rcases hstep i hiz with ⟨si, vi, vsi, hsi, hfvi, hfvsi, hadd⟩
        have hsi' : si = succObj E hNe hMod i := succ_unique E hNe hMod hsi (succObj_spec E hNe hMod i)
        subst hsi'
        have hy_eq : vsi = y := by
          rcases hf.1 _ hsiz with ⟨u, _, huniq⟩
          exact (huniq vsi hfvsi).trans (huniq y ((eval_fAt E).mp hy)).symm
        subst hy_eq
        have hiz1 : E i (succObj E hNe hMod (s b)) := (succObj_spec E hNe hMod (s b) i).mpr (Or.inl hiz)
        have hviw : E vi (omegaObj E hNe hMod) := (natObjP_iff E hNe hMod).mp (hrange i vi hiz1 hfvi)
        have hvsi_eq : vsi = succObj E hNe hMod (succObj E hNe hMod vi) :=
          fAdd_two_eq E hNe hMod (a := 1) (b := a + 7) (c := 0) (by simpa [pushValue] using ha) hadd
        rcases hip hiz1 vi ((eval_fAt E).mpr hfvi) with hEq | hivi
        · have hEq' : i = vi := hEq
          rw [← hEq'] at hvsi_eq
          exact Or.inr (hvsi_eq.symm ▸ (succObj_spec E hNe hMod _ _).mpr (Or.inr rfl))
        · have h1 := omega_succ_mono E hNe hMod vi hviw i hivi
          exact Or.inr (hvsi_eq.symm ▸ (succObj_spec E hNe hMod _ _).mpr (Or.inl h1))
  have hzS := ((hS (s b)).mp ((omegaObj_spec E hNe hMod).2 S hInd (s b) hzw)).2
  have hz_le : s b = natObj E hNe hMod k ∨ E (s b) (natObj E hNe hMod k) :=
    hzS ((succObj_spec E hNe hMod (s b) (s b)).mpr (Or.inr rfl)) (natObj E hNe hMod k) ((eval_fAt E).mpr (hc ▸ hfc))
  rcases hz_le with hEq | hlt
  · exact ⟨k, Nat.le_refl k, hEq⟩
  · rcases (mem_natObj_iff E hNe hMod k).mp hlt with ⟨r, hrk, hEq⟩
    exact ⟨r, Nat.le_of_lt hrk, hEq⟩

omit hNe hMod in
private theorem cantor_two_mul_aux (m n : Nat) : 2 * cantor m n = (m + n) * (m + n + 1) + 2 * n := by
  have heven : ∀ k : Nat, k * (k + 1) % 2 = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hstep : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
        rw [Nat.succ_mul, Nat.mul_add, Nat.mul_add]; omega
      rw [hstep]; omega
  have hmn := heven (m + n)
  unfold cantor
  omega

theorem eval_fCantor_natObj (m n : Nat) {a b z : Nat} {s : Nat → V}
    (ha : s a = natObj E hNe hMod m) (hb : s b = natObj E hNe hMod n) :
    eval E (fCantor a b z) s ↔ s z = natObj E hNe hMod (cantor m n) := by
  constructor
  · intro h
    simp only [fCantor, eval, eval_fNatObject] at h
    rcases h with ⟨_, _, _, v5, v4, v3, v2, v1, v0, h5, h4, h3, h2, h1, h0, hadd⟩
    have hv5 : v5 = natObj E hNe hMod 2 := (eval_fNum E hNe hMod 2).mp h5
    have hv4 : v4 = natObj E hNe hMod (m + n) :=
      (eval_fAdd_natObj E hNe hMod m n (by simpa [pushValue] using ha) (by simpa [pushValue] using hb)).mp h4
    have hv3 : v3 = natObj E hNe hMod (m + n + 1) :=
      succ_unique E hNe hMod (hv4 ▸ (eval_fSucc E).mp h3) (succObj_spec E hNe hMod _)
    have hv2 : v2 = natObj E hNe hMod ((m + n) * (m + n + 1)) :=
      (eval_fMul_natObj E hNe hMod (m + n) (m + n + 1) hv4 hv3).mp h2
    have hv1 : v1 = natObj E hNe hMod (2 * n) :=
      (eval_fMul_natObj E hNe hMod 2 n hv5 (by simpa [pushValue] using hb)).mp h1
    have hv0 : v0 = natObj E hNe hMod ((m + n) * (m + n + 1) + 2 * n) :=
      (eval_fAdd_natObj E hNe hMod ((m + n) * (m + n + 1)) (2 * n) hv2 hv1).mp hadd
    rcases mul_two_le_natObj E hNe hMod hv5 hv0 h0 with ⟨r, _, hr⟩
    have hr' : s z = natObj E hNe hMod r := by simpa [pushValue] using hr
    have hmul := (eval_fMul_natObj E hNe hMod 2 r hv5 (by simpa [pushValue] using hr')).mp h0
    rw [hv0] at hmul
    have h2r : 2 * r = (m + n) * (m + n + 1) + 2 * n := (natObj_inj E hNe hMod hmul).symm
    have hrc : r = cantor m n := by have := cantor_two_mul_aux E m n; omega
    exact hr'.trans (congrArg (natObj E hNe hMod) hrc)
  · intro hz
    simp only [fCantor, eval, eval_fNatObject]
    refine ⟨ha ▸ natObj_natObjP E hNe hMod m, hb ▸ natObj_natObjP E hNe hMod n,
      hz ▸ natObj_natObjP E hNe hMod (cantor m n),
      natObj E hNe hMod 2,
      natObj E hNe hMod (m + n),
      natObj E hNe hMod (m + n + 1),
      natObj E hNe hMod ((m + n) * (m + n + 1)),
      natObj E hNe hMod (2 * n),
      natObj E hNe hMod ((m + n) * (m + n + 1) + 2 * n),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [eval_fNum E hNe hMod 2]; rfl
    · rw [eval_fAdd_natObj E hNe hMod m n]; · rfl
      · simpa [pushValue] using ha
      · simpa [pushValue] using hb
    · rw [eval_fSucc E]; exact succObj_spec E hNe hMod _
    · rw [eval_fMul_natObj E hNe hMod (m + n) (m + n + 1)]; · rfl
      · rfl
      · rfl
    · rw [eval_fMul_natObj E hNe hMod 2 n]; · rfl
      · rfl
      · simpa [pushValue] using hb
    · rw [eval_fMul_natObj E hNe hMod 2 (cantor m n)]
      · exact congrArg (natObj E hNe hMod) (cantor_two_mul_aux E m n).symm
      · rfl
      · simpa [pushValue] using hz
    · rw [eval_fAdd_natObj E hNe hMod ((m + n) * (m + n + 1)) (2 * n)]; · rfl
      · rfl
      · rfl

theorem eval_fCalcIc_natObj (m n : Nat) {a b r : Nat} {s : Nat → V}
    (ha : s a = natObj E hNe hMod m) (hb : s b = natObj E hNe hMod n) :
    eval E (fCalcIc a b r) s ↔ s r = natObj E hNe hMod (Ic m n) := by
  simp only [fCalcIc, eval]
  constructor
  · rintro ⟨c, f4, hc, hf4, hmul⟩
    have hc' := (eval_fCantor_natObj E hNe hMod m n (by simpa [pushValue] using ha) (by simpa [pushValue] using hb)).mp hc
    have hf4' := (eval_fNum E hNe hMod 4).mp hf4
    have hres := (eval_fMul_natObj E hNe hMod 4 (cantor m n) hf4' hc').mp hmul
    simpa [pushValue, Ic] using hres
  · intro hr
    refine ⟨natObj E hNe hMod (cantor m n), natObj E hNe hMod 4, ?_, ?_, ?_⟩
    · rw [eval_fCantor_natObj E hNe hMod m n]; · rfl
      · simpa [pushValue] using ha
      · simpa [pushValue] using hb
    · rw [eval_fNum E hNe hMod 4]; rfl
    · rw [eval_fMul_natObj E hNe hMod 4 (cantor m n)]
      · simpa [pushValue, Ic] using hr
      · rfl
      · rfl

theorem eval_fCalcMc_natObj (m n : Nat) {a b r : Nat} {s : Nat → V}
    (ha : s a = natObj E hNe hMod m) (hb : s b = natObj E hNe hMod n) :
    eval E (fCalcMc a b r) s ↔ s r = natObj E hNe hMod (Mc m n) := by
  simp only [fCalcMc, eval]
  constructor
  · rintro ⟨v, hv, hs⟩
    have hv' := (eval_fCalcIc_natObj E hNe hMod m n (by simpa [pushValue] using ha) (by simpa [pushValue] using hb)).mp hv
    have hs' := succ_unique E hNe hMod (hv' ▸ (eval_fSucc E).mp hs) (succObj_spec E hNe hMod _)
    simpa [pushValue, Mc, Ic, natObj] using hs'
  · intro hr
    refine ⟨natObj E hNe hMod (Ic m n), ?_, ?_⟩
    · rw [eval_fCalcIc_natObj E hNe hMod m n]; · rfl
      · simpa [pushValue] using ha
      · simpa [pushValue] using hb
    · rw [eval_fSucc E]
      have : pushValue s (natObj E hNe hMod (Ic m n)) (r + 1) = succObj E hNe hMod (natObj E hNe hMod (Ic m n)) := by
        simpa [pushValue, Mc, Ic, natObj] using hr
      rw [this]; exact succObj_spec E hNe hMod _

theorem eval_fCalcUc_natObj (m n : Nat) {a b r : Nat} {s : Nat → V}
    (ha : s a = natObj E hNe hMod m) (hb : s b = natObj E hNe hMod n) :
    eval E (fCalcUc a b r) s ↔ s r = natObj E hNe hMod (Uc m n) := by
  simp only [fCalcUc, eval]
  constructor
  · rintro ⟨c, f4, m4, f2, hc, hf4, hmul, hf2, hadd⟩
    have hc' := (eval_fCantor_natObj E hNe hMod n m (by simpa [pushValue] using hb) (by simpa [pushValue] using ha)).mp hc
    have hf4' := (eval_fNum E hNe hMod 4).mp hf4
    have hm4' := (eval_fMul_natObj E hNe hMod 4 (cantor n m) hf4' hc').mp hmul
    have hf2' := (eval_fNum E hNe hMod 2).mp hf2
    have hres := (eval_fAdd_natObj E hNe hMod (4 * cantor n m) 2 hm4' hf2').mp hadd
    simpa [pushValue, Uc] using hres
  · intro hr
    refine ⟨natObj E hNe hMod (cantor n m), natObj E hNe hMod 4,
      natObj E hNe hMod (4 * cantor n m), natObj E hNe hMod 2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [eval_fCantor_natObj E hNe hMod n m]; · rfl
      · simpa [pushValue] using hb
      · simpa [pushValue] using ha
    · rw [eval_fNum E hNe hMod 4]; rfl
    · rw [eval_fMul_natObj E hNe hMod 4 (cantor n m)]; · rfl
      · rfl
      · rfl
    · rw [eval_fNum E hNe hMod 2]; rfl
    · rw [eval_fAdd_natObj E hNe hMod (4 * cantor n m) 2]
      · simpa [pushValue, Uc] using hr
      · rfl
      · rfl

theorem eval_fCalcNc_natObj (m : Nat) {b r : Nat} {s : Nat → V}
    (hb : s b = natObj E hNe hMod m) :
    eval E (fCalcNc b r) s ↔ s r = natObj E hNe hMod (Nc m) := by
  simp only [fCalcNc, eval]
  constructor
  · rintro ⟨f1, hf1, hic⟩
    have hf1' := (eval_fNum E hNe hMod 1).mp hf1
    have hres := (eval_fCalcIc_natObj E hNe hMod m 1 (by simpa [pushValue] using hb) hf1').mp hic
    simpa [pushValue, Nc] using hres
  · intro hr
    refine ⟨natObj E hNe hMod 1, ?_, ?_⟩
    · rw [eval_fNum E hNe hMod 1]; rfl
    · rw [eval_fCalcIc_natObj E hNe hMod m 1]
      · simpa [pushValue, Nc] using hr
      · simpa [pushValue] using hb
      · rfl

end ZFArith

/-! ### Part 5: `chi_rename`, `CExpr`, and the 2-State Recurrence for `chi0 (kappa G)` -/

theorem firstFreshAux_eq_of_mem_iff :
    ∀ (fuel cur : Nat) (u1 u2 : List Nat),
      (∀ x, x ∈ u1 ↔ x ∈ u2) →
      firstFreshAux fuel cur u1 = firstFreshAux fuel cur u2 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _; rfl
  | succ fuel ih =>
    intro cur u1 u2 hmem
    simp only [firstFreshAux]
    have hcon : u1.contains cur = u2.contains cur := by
      simp [hmem cur]
    rw [hcon]
    split
    · exact ih (cur + 1) u1 u2 hmem
    · rfl

theorem exists_not_mem_range (cur : Nat) (u : List Nat) :
    ∃ k ≤ u.length, cur + k ∉ u := by
  apply Classical.byContradiction
  intro h
  have hall : ∀ k ≤ u.length, cur + k ∈ u := by
    intro k hk
    apply Classical.byContradiction
    intro hnk
    exact h ⟨k, hk, hnk⟩
  have hsub : ∀ (m : Nat) (l : List Nat), (∀ k < m, cur + k ∈ l) → m ≤ l.length := by
    intro m
    induction m with
    | zero => intro _ _; exact Nat.zero_le _
    | succ m ihm =>
      intro l hl
      have hlast : cur + m ∈ l := hl m (Nat.lt_succ_self m)
      have hsub' : ∀ k < m, cur + k ∈ l.erase (cur + m) := by
        intro k hk
        have hne : cur + k ≠ cur + m := by omega
        exact (List.mem_erase_of_ne hne).mpr (hl k (Nat.lt_succ_of_lt hk))
      have hlen_er : (l.erase (cur + m)).length + 1 = l.length := by
        rw [List.length_erase_of_mem hlast]
        have : 0 < l.length := List.length_pos_of_mem hlast
        omega
      have := ihm (l.erase (cur + m)) hsub'
      omega
  have := hsub (u.length + 1) u (fun k hk => hall k (Nat.le_of_lt_succ hk))
  omega

theorem firstFreshAux_eq_of_ge {fuel1 fuel2 cur : Nat} {u : List Nat} {k : Nat}
    (hk1 : k < fuel1) (hk2 : k < fuel2) (hnot : cur + k ∉ u) :
    firstFreshAux fuel1 cur u = firstFreshAux fuel2 cur u := by
  induction k generalizing fuel1 fuel2 cur with
  | zero =>
    cases fuel1 with | zero => omega | succ f1 =>
    cases fuel2 with | zero => omega | succ f2 =>
    have hnot' : cur ∉ u := by simpa using hnot
    simp [firstFreshAux, hnot']
  | succ k ih =>
    cases fuel1 with | zero => omega | succ f1 =>
    cases fuel2 with | zero => omega | succ f2 =>
    simp only [firstFreshAux]
    split
    · exact ih (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2) (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hnot)
    · rfl

theorem firstFresh_eq_of_mem_iff {u1 u2 : List Nat} (hmem : ∀ x, x ∈ u1 ↔ x ∈ u2) :
    firstFresh u1 = firstFresh u2 := by
  unfold firstFresh
  rw [firstFreshAux_eq_of_mem_iff (u1.length + 1) 10 u1 u2 hmem]
  rcases exists_not_mem_range 10 u2 with ⟨k, hk, hnot⟩
  rcases exists_not_mem_range 10 u1 with ⟨k1, hk1, hnot1⟩
  have hnot1' : 10 + k1 ∉ u2 := fun hm => hnot1 ((hmem _).mpr hm)
  by_cases hle : k ≤ k1
  · exact firstFreshAux_eq_of_ge (by omega) (by omega) hnot
  · exact firstFreshAux_eq_of_ge (by omega) (by omega) hnot1'

theorem mem_liveLabels_iff {env : List Nat} {f : Formula} {x : Nat} :
    x ∈ liveLabels env f ↔ ∃ i < env.length, freeIn i f = true ∧ env.getD i 0 = x := by
  unfold liveLabels
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, hopt⟩
    split at hopt
    · rename_i hf
      simp only [Option.some.injEq] at hopt
      exact ⟨i, hi, hf, hopt⟩
    · cases hopt
  · rintro ⟨i, hi, hf, heq⟩
    exact ⟨i, hi, by rw [if_pos hf, heq]⟩

theorem chi_rename {f : Formula} {σ : Nat → Nat} {env1 env2 : List Nat}
    (h : ∀ i, freeIn i f = true → i < env2.length ∧ σ i < env1.length ∧ env1.getD (σ i) 0 = env2.getD i 0) :
    chi env1 (rename σ f) = chi env2 f := by
  induction f generalizing σ env1 env2 with
  | bot => rfl
  | mem i j =>
    have hi := h i (by simp [freeIn])
    have hj := h j (by simp [freeIn])
    simp only [rename, chi, hi.2.2, hj.2.2]
  | eq i j =>
    have hi := h i (by simp [freeIn])
    have hj := h j (by simp [freeIn])
    simp only [rename, chi, hi.2.2, hj.2.2]
  | and a b iha ihb =>
    simp only [rename, chi]
    rw [iha (fun i hi => h i (by simp [freeIn, hi])), ihb (fun i hi => h i (by simp [freeIn, hi]))]
  | or a b iha ihb =>
    simp only [rename, chi]
    rw [iha (fun i hi => h i (by simp [freeIn, hi])), ihb (fun i hi => h i (by simp [freeIn, hi]))]
  | imp a b iha ihb =>
    simp only [rename, chi]
    rw [iha (fun i hi => h i (by simp [freeIn, hi])), ihb (fun i hi => h i (by simp [freeIn, hi]))]
  | all a iha =>
    simp only [rename, chi]
    have hlive : ∀ x, x ∈ liveLabels env1 (.all (rename (lift σ) a)) ↔ x ∈ liveLabels env2 (.all a) := by
      intro x
      simp only [mem_liveLabels_iff]
      constructor
      · rintro ⟨j, hj, hfj, heq⟩
        have hfj' : freeIn (j + 1) (rename (lift σ) a) = true := hfj
        rcases freeIn_rename.mp hfj' with ⟨i, hi, hlift⟩
        cases i with
        | zero => simp [lift] at hlift
        | succ k =>
          simp only [lift, Nat.succ.injEq] at hlift
          subst hlift
          have hk := h k hi
          exact ⟨k, hk.1, hi, hk.2.2.symm.trans heq⟩
      · rintro ⟨k, _, hk, heq⟩
        have hkk := h k hk
        refine ⟨σ k, hkk.2.1, ?_, hkk.2.2.trans heq⟩
        exact freeIn_rename.mpr ⟨k + 1, hk, by simp [lift]⟩
    have hv : firstFresh (liveLabels env1 (.all (rename (lift σ) a))) = firstFresh (liveLabels env2 (.all a)) :=
      firstFresh_eq_of_mem_iff hlive
    rw [hv]
    congr 1
    apply iha
    intro i hi
    cases i with
    | zero => simp [lift]
    | succ k =>
      have hk := h k hi
      exact ⟨Nat.add_lt_add_right hk.1 1, Nat.add_lt_add_right hk.2.1 1, by simpa [lift] using hk.2.2⟩
  | ex a iha =>
    simp only [rename, chi]
    have hlive : ∀ x, x ∈ liveLabels env1 (.ex (rename (lift σ) a)) ↔ x ∈ liveLabels env2 (.ex a) := by
      intro x
      simp only [mem_liveLabels_iff]
      constructor
      · rintro ⟨j, hj, hfj, heq⟩
        have hfj' : freeIn (j + 1) (rename (lift σ) a) = true := hfj
        rcases freeIn_rename.mp hfj' with ⟨i, hi, hlift⟩
        cases i with
        | zero => simp [lift] at hlift
        | succ k =>
          simp only [lift, Nat.succ.injEq] at hlift
          subst hlift
          have hk := h k hi
          exact ⟨k, hk.1, hi, hk.2.2.symm.trans heq⟩
      · rintro ⟨k, _, hk, heq⟩
        have hkk := h k hk
        refine ⟨σ k, hkk.2.1, ?_, hkk.2.2.trans heq⟩
        exact freeIn_rename.mpr ⟨k + 1, hk, by simp [lift]⟩
    have hv : firstFresh (liveLabels env1 (.ex (rename (lift σ) a))) = firstFresh (liveLabels env2 (.ex a)) :=
      firstFresh_eq_of_mem_iff hlive
    rw [hv]
    congr 1
    apply iha
    intro i hi
    cases i with
    | zero => simp [lift]
    | succ k =>
      have hk := h k hi
      exact ⟨Nat.add_lt_add_right hk.1 1, Nat.add_lt_add_right hk.2.1 1, by simpa [lift] using hk.2.2⟩

theorem rename_fSing (σ : Nat → Nat) (x s : Nat) : rename σ (fSing x s) = fSing (σ x) (σ s) := by
  simp [fSing, fIff, rename, lift]
theorem rename_fTag (σ : Nat → Nat) (e x t : Nat) : rename σ (fTag e x t) = fTag (σ e) (σ x) (σ t) := by
  simp [fTag, rename_fSing, fIff, rename, lift]
theorem rename_fMemE (σ : Nat → Nat) (e x a : Nat) : rename σ (fMemE e x a) = fMemE (σ e) (σ x) (σ a) := by
  simp [fMemE, rename_fTag, rename, lift]
theorem rename_fPairE (σ : Nat → Nat) (e a b p : Nat) : rename σ (fPairE e a b p) = fPairE (σ e) (σ a) (σ b) (σ p) := by
  simp [fPairE, rename_fMemE, fIff, rename, lift]
theorem rename_fOPE (σ : Nat → Nat) (e a b p : Nat) : rename σ (fOPE e a b p) = fOPE (σ e) (σ a) (σ b) (σ p) := by
  simp [fOPE, rename_fPairE, rename, lift]
theorem rename_fInRelE (σ : Nat → Nat) (e r a b : Nat) : rename σ (fInRelE e r a b) = fInRelE (σ e) (σ r) (σ a) (σ b) := by
  simp [fInRelE, rename_fOPE, rename_fMemE, rename, lift]
theorem rename_fIsBisim (σ : Nat → Nat) (e r : Nat) : rename σ (fIsBisim e r) = fIsBisim (σ e) (σ r) := by
  simp [fIsBisim, rename_fInRelE, rename_fMemE, rename, lift]
theorem rename_fEqE (σ : Nat → Nat) (e a b : Nat) : rename σ (fEqE e a b) = fEqE (σ e) (σ a) (σ b) := by
  simp [fEqE, rename_fIsBisim, rename_fInRelE, rename, lift]
theorem rename_fMemNe (σ : Nat → Nat) (e a b : Nat) : rename σ (fMemNe e a b) = fMemNe (σ e) (σ a) (σ b) := by
  simp [fMemNe, rename_fEqE, rename_fMemE, rename, lift]
theorem rename_fIsTransE (σ : Nat → Nat) (e t : Nat) : rename σ (fIsTransE e t) = fIsTransE (σ e) (σ t) := by
  simp [fIsTransE, rename_fMemE, rename, lift]
theorem rename_fDomE (σ : Nat → Nat) (e x : Nat) : rename σ (fDomE e x) = fDomE (σ e) (σ x) := by
  simp [fDomE, rename_fIsTransE, rename_fMemE, fNot, rename, lift]

theorem rename_J_trans (σ : Nat → Nat) (e : Nat) (φ : Formula) :
    rename σ (J_trans e φ) = J_trans (σ e) (rename σ φ) := by
  induction φ generalizing σ e with
  | bot => rfl
  | mem i j => exact rename_fMemNe σ e i j
  | eq i j => exact rename_fEqE σ e i j
  | and a b iha ihb => simp [J_trans, rename, iha, ihb]
  | or a b iha ihb => simp [J_trans, rename, iha, ihb]
  | imp a b iha ihb => simp [J_trans, rename, iha, ihb]
  | all a iha =>
    simp only [J_trans, rename, rename_fDomE, iha]
    simp [lift]
  | ex a iha =>
    simp only [J_trans, rename, rename_fDomE, iha]
    simp [lift]

theorem bound_fSing {x s n} (hx : x < n) (hs : s < n) : Bound (fSing x s) n := by simp [fSing, fIff, Bound]; omega
theorem bound_fTag {e x t n} (he : e < n) (hx : x < n) (ht : t < n) : Bound (fTag e x t) n := by
  refine ⟨bound_fSing (by omega) (by omega), ?_⟩; simp [fIff, Bound]; omega
theorem bound_fMemE {e x a n} (he : e < n) (hx : x < n) (ha : a < n) : Bound (fMemE e x a) n :=
  ⟨bound_fTag (by omega) (by omega) (by omega), ⟨by omega, by omega⟩⟩
theorem bound_fPairE {e a b p n} (he : e < n) (ha : a < n) (hb : b < n) (hp : p < n) : Bound (fPairE e a b p) n :=
  bound_fIff (bound_fMemE (by omega) (by omega) (by omega)) ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
theorem bound_fOPE {e a b p n} (he : e < n) (ha : a < n) (hb : b < n) (hp : p < n) : Bound (fOPE e a b p) n :=
  ⟨bound_fPairE (by omega) (by omega) (by omega) (by omega),
   bound_fPairE (by omega) (by omega) (by omega) (by omega),
   bound_fPairE (by omega) (by omega) (by omega) (by omega)⟩
theorem bound_fInRelE {e r a b n} (he : e < n) (hr : r < n) (ha : a < n) (hb : b < n) : Bound (fInRelE e r a b) n :=
  ⟨bound_fOPE (by omega) (by omega) (by omega) (by omega), bound_fMemE (by omega) (by omega) (by omega)⟩
theorem bound_fIsBisim {e r n} (he : e < n) (hr : r < n) : Bound (fIsBisim e r) n :=
  ⟨bound_fInRelE (by omega) (by omega) (by omega) (by omega),
   ⟨⟨bound_fMemE (by omega) (by omega) (by omega), bound_fMemE (by omega) (by omega) (by omega),
     bound_fInRelE (by omega) (by omega) (by omega) (by omega)⟩,
    ⟨bound_fMemE (by omega) (by omega) (by omega), bound_fMemE (by omega) (by omega) (by omega),
     bound_fInRelE (by omega) (by omega) (by omega) (by omega)⟩⟩⟩
theorem bound_fEqE {e a b n} (he : e < n) (ha : a < n) (hb : b < n) : Bound (fEqE e a b) n :=
  ⟨bound_fIsBisim (by omega) (by omega), bound_fInRelE (by omega) (by omega) (by omega) (by omega)⟩
theorem bound_fMemNe {e a b n} (he : e < n) (ha : a < n) (hb : b < n) : Bound (fMemNe e a b) n :=
  ⟨bound_fEqE (by omega) (by omega) (by omega), bound_fMemE (by omega) (by omega) (by omega)⟩
theorem bound_fIsTransE {e t n} (he : e < n) (ht : t < n) : Bound (fIsTransE e t) n :=
  ⟨bound_fMemE (by omega) (by omega) (by omega),
   bound_fMemE (by omega) (by omega) (by omega),
   bound_fMemE (by omega) (by omega) (by omega)⟩
theorem bound_fDomE {e x n} (he : e < n) (hx : x < n) : Bound (fDomE e x) n :=
  ⟨bound_fIsTransE (by omega) (by omega), bound_fMemE (by omega) (by omega) (by omega),
   ⟨⟨bound_fMemE (by omega) (by omega) (by omega), bound_fMemE (by omega) (by omega) (by omega)⟩,
    ⟨bound_fMemE (by omega) (by omega) (by omega), bound_fMemE (by omega) (by omega) (by omega),
     ⟨bound_fMemE (by omega) (by omega) (by omega), bound_fNot (bound_fMemE (by omega) (by omega) (by omega))⟩⟩⟩⟩

theorem bound_J_trans {φ : Formula} {e n : Nat} (hb : Bound φ n) (he : e < n) : Bound (J_trans e φ) n := by
  induction φ generalizing e n with
  | bot => trivial
  | mem i j => exact bound_fMemNe he hb.1 hb.2
  | eq i j => exact bound_fEqE he hb.1 hb.2
  | and a b iha ihb => exact ⟨iha hb.1 he, ihb hb.2 he⟩
  | or a b iha ihb => exact ⟨iha hb.1 he, ihb hb.2 he⟩
  | imp a b iha ihb => exact ⟨iha hb.1 he, ihb hb.2 he⟩
  | all a iha => exact ⟨bound_fDomE (by omega) (by omega), iha hb (by omega)⟩
  | ex a iha => exact ⟨bound_fDomE (by omega) (by omega), iha hb (by omega)⟩

theorem chi_J_trans_skip {φ : Formula} (hb : Bound φ 1) (a b : Nat) :
    chi [a, b, 10] (J_trans 2 φ) = chi [a, 10] (J_trans 1 φ) := by
  let σ : Nat → Nat := fun i => if i = 0 then 0 else i + 1
  have hren_phi : rename σ φ = φ := rename_eq_of_bound hb (fun i hi => by have h0 : i = 0 := (by omega); subst h0; rfl)
  have hren_J : rename σ (J_trans 1 φ) = J_trans 2 φ := by
    rw [rename_J_trans, hren_phi]; rfl
  rw [← hren_J]
  apply chi_rename
  intro i hi
  have hbd : Bound (J_trans 1 φ) 2 := bound_J_trans (bound_mono hb (by omega)) (by omega)
  have hi2 : i < 2 := by
    apply Classical.byContradiction
    intro hge
    have := freeIn_false_of_bound hbd (Nat.le_of_not_lt hge)
    rw [this] at hi; cases hi
  have hi01 : i = 0 ∨ i = 1 := by omega
  rcases hi01 with rfl | rfl
  · exact ⟨by simp, by simp [σ], rfl⟩
  · exact ⟨by simp, by simp [σ], rfl⟩

theorem chi_fDomE_skip (a b : Nat) :
    chi [a, b, 10] (fDomE 2 0) = chi [a, 10] (fDomE 1 0) := by
  let σ : Nat → Nat := fun i => if i = 0 then 0 else i + 1
  have hren : rename σ (fDomE 1 0) = fDomE 2 0 := by rw [rename_fDomE]; rfl
  rw [← hren]
  apply chi_rename
  intro i hi
  have hbd : Bound (fDomE 1 0) 2 := bound_fDomE (by omega) (by omega)
  have hi2 : i < 2 := by
    apply Classical.byContradiction
    intro hge
    have := freeIn_false_of_bound hbd (Nat.le_of_not_lt hge)
    rw [this] at hi; cases hi
  have hi01 : i = 0 ∨ i = 1 := by omega
  rcases hi01 with rfl | rfl
  · exact ⟨by simp, by simp [σ], rfl⟩
  · exact ⟨by simp, by simp [σ], rfl⟩

theorem freeIn_fDomE_e (e x : Nat) : freeIn e (fDomE e x) = true := by
  simp [fDomE, fIsTransE, fMemE, fTag, fSing, fIff, fNot, freeIn]

theorem freeIn_fMemNe_left (e a b : Nat) : freeIn a (fMemNe e a b) = true := by
  simp [fMemNe, fEqE, fInRelE, fOPE, fPairE, fMemE, fTag, fSing, fIff, freeIn]

theorem freeIn_fMemNe_right (e a b : Nat) : freeIn b (fMemNe e a b) = true := by
  simp [fMemNe, fEqE, fInRelE, fOPE, fPairE, fMemE, fTag, fSing, fIff, freeIn]

theorem freeIn_fEqE_left (e a b : Nat) : freeIn a (fEqE e a b) = true := by
  simp [fEqE, fInRelE, fOPE, fPairE, fMemE, fTag, fSing, fIff, freeIn]

theorem freeIn_fEqE_right (e a b : Nat) : freeIn b (fEqE e a b) = true := by
  simp [fEqE, fInRelE, fOPE, fPairE, fMemE, fTag, fSing, fIff, freeIn]

theorem freeIn_J_trans_of_freeIn {φ : Formula} {e k : Nat} (h : freeIn k φ = true) :
    freeIn k (J_trans e φ) = true := by
  induction φ generalizing e k with
  | bot => cases h
  | mem i j =>
    simp only [freeIn, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl
    · exact freeIn_fMemNe_left e k j
    · exact freeIn_fMemNe_right e i k
  | eq i j =>
    simp only [freeIn, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl
    · exact freeIn_fEqE_left e k j
    · exact freeIn_fEqE_right e i k
  | and a b iha ihb =>
    simp only [freeIn, Bool.or_eq_true] at h
    rcases h with ha | hb
    · simp [J_trans, freeIn, iha ha]
    · simp [J_trans, freeIn, ihb hb]
  | or a b iha ihb =>
    simp only [freeIn, Bool.or_eq_true] at h
    rcases h with ha | hb
    · simp [J_trans, freeIn, iha ha]
    · simp [J_trans, freeIn, ihb hb]
  | imp a b iha ihb =>
    simp only [freeIn, Bool.or_eq_true] at h
    rcases h with ha | hb
    · simp [J_trans, freeIn, iha ha]
    · simp [J_trans, freeIn, ihb hb]
  | all a iha =>
    simp only [J_trans, freeIn, Bool.or_eq_true]
    exact Or.inr (iha h)
  | ex a iha =>
    simp only [J_trans, freeIn, Bool.or_eq_true]
    exact Or.inr (iha h)

/-! ### Part 6: Zero-Reduction Code Expressions (`CExpr`) & Diagonal Function -/

inductive CExpr where
  | lit : Nat → CExpr
  | ic : CExpr → CExpr → CExpr
  | mc : CExpr → CExpr → CExpr
  | uc : CExpr → CExpr → CExpr
  | nc : CExpr → CExpr

def CExpr.eval : CExpr → Nat
  | .lit k => k
  | .ic a b => Ic a.eval b.eval
  | .mc a b => Mc a.eval b.eval
  | .uc a b => Uc a.eval b.eval
  | .nc a => Nc a.eval

def CExpr.andC (a b : CExpr) : CExpr := .nc (.ic a (.nc b))
def CExpr.orC (a b : CExpr) : CExpr := .ic (.nc a) b
def CExpr.iffC (a b : CExpr) : CExpr := CExpr.andC (.ic a b) (.ic b a)
def CExpr.exC (v : Nat) (b : CExpr) : CExpr := .nc (.uc (.lit v) (.nc b))

def chiEqExpr (a b : Nat) : CExpr :=
  CExpr.andC (.uc (.lit 1) (CExpr.iffC (.mc (.lit 1) (.lit a)) (.mc (.lit 1) (.lit b))))
             (.uc (.lit 1) (CExpr.iffC (.mc (.lit a) (.lit 1)) (.mc (.lit b) (.lit 1))))

def chiMemExpr (a b : Nat) : CExpr :=
  CExpr.exC 2 (CExpr.exC 3 (CExpr.andC (chiEqExpr a 2) (CExpr.andC (chiEqExpr b 3) (.mc (.lit 2) (.lit 3)))))

def chiExpr (env : List Nat) : Formula → CExpr
  | .bot => .lit 1
  | .mem i j => chiMemExpr (env.getD i 0) (env.getD j 0)
  | .eq i j => chiEqExpr (env.getD i 0) (env.getD j 0)
  | .and a b => CExpr.andC (chiExpr env a) (chiExpr env b)
  | .or a b => CExpr.orC (chiExpr env a) (chiExpr env b)
  | .imp a b => .ic (chiExpr env a) (chiExpr env b)
  | .all a =>
    let v := firstFresh (liveLabels env (.all a))
    .uc (.lit v) (chiExpr (v :: env) a)
  | .ex a =>
    let v := firstFresh (liveLabels env (.ex a))
    CExpr.exC v (chiExpr (v :: env) a)

theorem eval_chiExpr (env : List Nat) (f : Formula) : (chiExpr env f).eval = chi env f := by
  induction f generalizing env with
  | bot => rfl
  | mem i j => rfl
  | eq i j => rfl
  | and a b iha ihb => simp [chiExpr, chi, CExpr.andC, CExpr.eval, AndC, iha, ihb]
  | or a b iha ihb => simp [chiExpr, chi, CExpr.orC, CExpr.eval, OrC, iha, ihb]
  | imp a b iha ihb => simp [chiExpr, chi, CExpr.eval, iha, ihb]
  | all a iha => simp [chiExpr, chi, CExpr.eval, iha]
  | ex a iha => simp [chiExpr, chi, CExpr.exC, CExpr.eval, ExC, iha]

def fCExpr : CExpr → Nat → Formula
  | .lit k, r => fNum k r
  | .ic a b, r => .ex (.ex (.and (fCExpr a 1) (.and (fCExpr b 0) (fCalcIc 1 0 (r + 2)))))
  | .mc a b, r => .ex (.ex (.and (fCExpr a 1) (.and (fCExpr b 0) (fCalcMc 1 0 (r + 2)))))
  | .uc a b, r => .ex (.ex (.and (fCExpr a 1) (.and (fCExpr b 0) (fCalcUc 1 0 (r + 2)))))
  | .nc a, r => .ex (.and (fCExpr a 0) (fCalcNc 0 (r + 1)))

theorem bound_fCExpr (e : CExpr) {r n : Nat} (hr : r < n) : Bound (fCExpr e r) n := by
  induction e generalizing r n with
  | lit k => exact bound_fNum k hr
  | ic a b iha ihb => exact ⟨iha (by omega), ihb (by omega), bound_fCalcIc (by omega) (by omega) (by omega)⟩
  | mc a b iha ihb => exact ⟨iha (by omega), ihb (by omega), bound_fCalcMc (by omega) (by omega) (by omega)⟩
  | uc a b iha ihb => exact ⟨iha (by omega), ihb (by omega), bound_fCalcUc (by omega) (by omega) (by omega)⟩
  | nc a iha => exact ⟨iha (by omega), bound_fCalcNc (by omega) (by omega)⟩

theorem eval_fCExpr {V : Type} (E : V → V → Prop) (hNe : Nonempty V) (hMod : Model E)
    (e : CExpr) {r : Nat} {s : Nat → V} :
    eval E (fCExpr e r) s ↔ s r = natObj E hNe hMod e.eval := by
  induction e generalizing r s with
  | lit k => exact eval_fNum E hNe hMod k
  | ic a b iha ihb =>
    simp only [fCExpr, eval, iha, ihb, CExpr.eval]
    constructor
    · rintro ⟨va, vb, rfl, rfl, hic⟩
      have := (eval_fCalcIc_natObj E hNe hMod a.eval b.eval (a := 1) (b := 0) (r := r + 2) rfl rfl).mp hic
      simpa [pushValue] using this
    · intro hr
      refine ⟨natObj E hNe hMod a.eval, natObj E hNe hMod b.eval, rfl, rfl, ?_⟩
      rw [eval_fCalcIc_natObj E hNe hMod a.eval b.eval]
      · simpa [pushValue] using hr
      · rfl
      · rfl
  | mc a b iha ihb =>
    simp only [fCExpr, eval, iha, ihb, CExpr.eval]
    constructor
    · rintro ⟨va, vb, rfl, rfl, hmc⟩
      have := (eval_fCalcMc_natObj E hNe hMod a.eval b.eval (a := 1) (b := 0) (r := r + 2) rfl rfl).mp hmc
      simpa [pushValue] using this
    · intro hr
      refine ⟨natObj E hNe hMod a.eval, natObj E hNe hMod b.eval, rfl, rfl, ?_⟩
      rw [eval_fCalcMc_natObj E hNe hMod a.eval b.eval]
      · simpa [pushValue] using hr
      · rfl
      · rfl
  | uc a b iha ihb =>
    simp only [fCExpr, eval, iha, ihb, CExpr.eval]
    constructor
    · rintro ⟨va, vb, rfl, rfl, huc⟩
      have := (eval_fCalcUc_natObj E hNe hMod a.eval b.eval (a := 1) (b := 0) (r := r + 2) rfl rfl).mp huc
      simpa [pushValue] using this
    · intro hr
      refine ⟨natObj E hNe hMod a.eval, natObj E hNe hMod b.eval, rfl, rfl, ?_⟩
      rw [eval_fCalcUc_natObj E hNe hMod a.eval b.eval]
      · simpa [pushValue] using hr
      · rfl
      · rfl
  | nc a iha =>
    simp only [fCExpr, eval, iha, CExpr.eval]
    constructor
    · rintro ⟨va, rfl, hnc⟩
      have := (eval_fCalcNc_natObj E hNe hMod a.eval (b := 0) (r := r + 1) rfl).mp hnc
      simpa [pushValue] using this
    · intro hr
      refine ⟨natObj E hNe hMod a.eval, rfl, ?_⟩
      rw [eval_fCalcNc_natObj E hNe hMod a.eval]
      · simpa [pushValue] using hr
      · rfl

/-! #### The 7 Constant Code Expressions & 2-State Recurrence -/

def ceEmpty10 : CExpr := chiExpr [10] (fEmpty 0)
def ceDom11 : CExpr := chiExpr [11, 10] (fDomE 1 0)
def ceDom12 : CExpr := chiExpr [12, 10] (fDomE 1 0)
def ceZero11 : CExpr := chiExpr [11, 10] (J_trans 1 (fEmpty 0))
def ceZero12 : CExpr := chiExpr [12, 10] (J_trans 1 (fEmpty 0))
def ceSucc12_11 : CExpr := chiExpr [12, 11, 10] (J_trans 2 (fSucc 0 1))
def ceSucc11_12 : CExpr := chiExpr [11, 12, 10] (J_trans 2 (fSucc 0 1))

def numC0 (n : Nat) : Nat := chi [11, 10] (J_trans 1 (fNum n 0))
def numC1 (n : Nat) : Nat := chi [12, 10] (J_trans 1 (fNum n 0))

theorem numC0_zero : numC0 0 = ceZero11.eval := (eval_chiExpr [11, 10] (J_trans 1 (fEmpty 0))).symm
theorem numC1_zero : numC1 0 = ceZero12.eval := (eval_chiExpr [12, 10] (J_trans 1 (fEmpty 0))).symm

theorem numC0_succ (n : Nat) :
    numC0 (n + 1) = ExC 12 (AndC ceDom12.eval (AndC (numC1 n) ceSucc12_11.eval)) := by
  unfold numC0
  simp only [fNum, J_trans, chi]
  have hfree0 : freeIn 0 (.ex (.and (fDomE 2 0) (.and (J_trans 2 (fNum n 0)) (J_trans 2 (fSucc 0 1))))) = true := by
    simp only [freeIn, Bool.or_eq_true]
    exact Or.inr (Or.inr (freeIn_J_trans_of_freeIn (by decide)))
  have hfree1 : freeIn 1 (.ex (.and (fDomE 2 0) (.and (J_trans 2 (fNum n 0)) (J_trans 2 (fSucc 0 1))))) = true := by
    simp only [freeIn, Bool.or_eq_true]
    exact Or.inl (freeIn_fDomE_e 2 0)
  have hlive : liveLabels [11, 10] (.ex (.and (fDomE 2 0) (.and (J_trans 2 (fNum n 0)) (J_trans 2 (fSucc 0 1))))) = [11, 10] := by
    simp [liveLabels, List.range_succ, hfree0, hfree1]
  have hv : firstFresh (liveLabels [11, 10] (.ex (.and (fDomE 2 0) (.and (J_trans 2 (fNum n 0)) (J_trans 2 (fSucc 0 1)))))) = 12 := by
    rw [hlive]; decide
  rw [hv]
  rw [chi_fDomE_skip 12 11, chi_J_trans_skip (bound_fNum n (by omega)) 12 11]
  simp only [ceDom12, ceSucc12_11, eval_chiExpr, numC1]

theorem numC1_succ (n : Nat) :
    numC1 (n + 1) = ExC 11 (AndC ceDom11.eval (AndC (numC0 n) ceSucc11_12.eval)) := by
  unfold numC1
  simp only [fNum, J_trans, chi]
  have hfree0 : freeIn 0 (.ex (.and (fDomE 2 0) (.and (J_trans 2 (fNum n 0)) (J_trans 2 (fSucc 0 1))))) = true := by
    simp only [freeIn, Bool.or_eq_true]
    exact Or.inr (Or.inr (freeIn_J_trans_of_freeIn (by decide)))
  have hfree1 : freeIn 1 (.ex (.and (fDomE 2 0) (.and (J_trans 2 (fNum n 0)) (J_trans 2 (fSucc 0 1))))) = true := by
    simp only [freeIn, Bool.or_eq_true]
    exact Or.inl (freeIn_fDomE_e 2 0)
  have hlive : liveLabels [12, 10] (.ex (.and (fDomE 2 0) (.and (J_trans 2 (fNum n 0)) (J_trans 2 (fSucc 0 1))))) = [12, 10] := by
    simp [liveLabels, List.range_succ, hfree0, hfree1]
  have hv : firstFresh (liveLabels [12, 10] (.ex (.and (fDomE 2 0) (.and (J_trans 2 (fNum n 0)) (J_trans 2 (fSucc 0 1)))))) = 11 := by
    rw [hlive]; decide
  rw [hv]
  rw [chi_fDomE_skip 11 12, chi_J_trans_skip (bound_fNum n (by omega)) 11 12]
  simp only [ceDom11, ceSucc11_12, eval_chiExpr, numC0]

def diagFn (c : Nat) : Nat :=
  Uc 10 (Ic ceEmpty10.eval (ExC 11 (AndC ceDom11.eval (AndC (numC0 c) c))))

theorem chi0_kappa_ex_numForm (c : Nat) (θ : Formula) :
    chi0 (kappa (.ex (.and (numForm c) θ))) =
      Uc 10 (Ic ceEmpty10.eval (ExC 11 (AndC ceDom11.eval (AndC (numC0 c) (chi [11, 10] (J_trans 1 θ)))))) := by
  unfold chi0 kappa
  simp only [J_trans, chi]
  have hv0 : firstFresh (liveLabels [] (.all (.imp (fEmpty 0) (.ex (.and (fDomE 1 0) (.and (J_trans 1 (numForm c)) (J_trans 1 θ))))))) = 10 := rfl
  rw [hv0]
  have hfree0 : freeIn 0 (.ex (.and (fDomE 1 0) (.and (J_trans 1 (numForm c)) (J_trans 1 θ)))) = true := by
    simp only [freeIn, Bool.or_eq_true]
    exact Or.inl (freeIn_fDomE_e 1 0)
  have hlive1 : liveLabels [10] (.ex (.and (fDomE 1 0) (.and (J_trans 1 (numForm c)) (J_trans 1 θ)))) = [10] := by
    simp [liveLabels, List.range_succ, hfree0]
  have hv1 : firstFresh (liveLabels [10] (.ex (.and (fDomE 1 0) (.and (J_trans 1 (numForm c)) (J_trans 1 θ))))) = 11 := by
    rw [hlive1]; decide
  rw [hv1]
  simp only [ceEmpty10, ceDom11, eval_chiExpr, numC0, numForm]

/-! ### Part 7: Parametric ZF Diagonal Formula `fDiagFnP` & Fixed Point -/

def fCalcAndC (a b res : Nat) : Formula :=
  .ex (.ex (.and (fCalcNc (b + 2) 1) (.and (fCalcIc (a + 2) 1 0) (fCalcNc 0 (res + 2)))))

def fCalcExC (v b res : Nat) : Formula :=
  .ex (.ex (.and (fCalcNc (b + 2) 1) (.and (fCalcUc (v + 2) 1 0) (fCalcNc 0 (res + 2)))))

theorem bound_fCalcAndC {a b r n} (ha : a < n) (hb : b < n) (hr : r < n) : Bound (fCalcAndC a b r) n :=
  ⟨bound_fCalcNc (by omega) (by omega), bound_fCalcIc (by omega) (by omega) (by omega), bound_fCalcNc (by omega) (by omega)⟩

theorem bound_fCalcExC {v b r n} (hv : v < n) (hb : b < n) (hr : r < n) : Bound (fCalcExC v b r) n :=
  ⟨bound_fCalcNc (by omega) (by omega), bound_fCalcUc (by omega) (by omega) (by omega), bound_fCalcNc (by omega) (by omega)⟩

theorem eval_fCalcAndC_natObj {V : Type} (E : V → V → Prop) (hNe : Nonempty V) (hMod : Model E)
    (m n : Nat) {a b r : Nat} {s : Nat → V}
    (ha : s a = natObj E hNe hMod m) (hb : s b = natObj E hNe hMod n) :
    eval E (fCalcAndC a b r) s ↔ s r = natObj E hNe hMod (AndC m n) := by
  simp only [fCalcAndC, eval]
  constructor
  · rintro ⟨nb, iab, hnb, hiab, hres⟩
    have hnb' := (eval_fCalcNc_natObj E hNe hMod n (by simpa [pushValue] using hb)).mp hnb
    have hiab' := (eval_fCalcIc_natObj E hNe hMod m (Nc n) (by simpa [pushValue] using ha) hnb').mp hiab
    have hres' := (eval_fCalcNc_natObj E hNe hMod (Ic m (Nc n)) hiab').mp hres
    simpa [pushValue, AndC] using hres'
  · intro hr
    refine ⟨natObj E hNe hMod (Nc n), natObj E hNe hMod (Ic m (Nc n)), ?_, ?_, ?_⟩
    · rw [eval_fCalcNc_natObj E hNe hMod n]; · rfl
      · simpa [pushValue] using hb
    · rw [eval_fCalcIc_natObj E hNe hMod m (Nc n)]; · rfl
      · simpa [pushValue] using ha
      · rfl
    · rw [eval_fCalcNc_natObj E hNe hMod (Ic m (Nc n))]
      · simpa [pushValue, AndC] using hr
      · rfl

theorem eval_fCalcExC_natObj {V : Type} (E : V → V → Prop) (hNe : Nonempty V) (hMod : Model E)
    (v m : Nat) {iv b r : Nat} {s : Nat → V}
    (hv : s iv = natObj E hNe hMod v) (hb : s b = natObj E hNe hMod m) :
    eval E (fCalcExC iv b r) s ↔ s r = natObj E hNe hMod (ExC v m) := by
  simp only [fCalcExC, eval]
  constructor
  · rintro ⟨nb, uvb, hnb, huvb, hres⟩
    have hnb' := (eval_fCalcNc_natObj E hNe hMod m (by simpa [pushValue] using hb)).mp hnb
    have huvb' := (eval_fCalcUc_natObj E hNe hMod v (Nc m) (by simpa [pushValue] using hv) hnb').mp huvb
    have hres' := (eval_fCalcNc_natObj E hNe hMod (Uc v (Nc m)) huvb').mp hres
    simpa [pushValue, ExC] using hres'
  · intro hr
    refine ⟨natObj E hNe hMod (Nc m), natObj E hNe hMod (Uc v (Nc m)), ?_, ?_, ?_⟩
    · rw [eval_fCalcNc_natObj E hNe hMod m]; · rfl
      · simpa [pushValue] using hb
    · rw [eval_fCalcUc_natObj E hNe hMod v (Nc m)]; · rfl
      · simpa [pushValue] using hv
      · rfl
    · rw [eval_fCalcNc_natObj E hNe hMod (Uc v (Nc m))]
      · simpa [pushValue, ExC] using hr
      · rfl

def fCalcAndC_constL (ce : CExpr) (b r : Nat) : Formula :=
  .ex (.and (fCExpr ce 0) (fCalcAndC 0 (b + 1) (r + 1)))

def fCalcAndC_constR (a : Nat) (ce : CExpr) (r : Nat) : Formula :=
  .ex (.and (fCExpr ce 0) (fCalcAndC (a + 1) 0 (r + 1)))

def fCalcExC_lit (v b r : Nat) : Formula :=
  .ex (.and (fNum v 0) (fCalcExC 0 (b + 1) (r + 1)))

def fCalcIc_constL (ce : CExpr) (b r : Nat) : Formula :=
  .ex (.and (fCExpr ce 0) (fCalcIc 0 (b + 1) (r + 1)))

def fCalcUc_lit (v b r : Nat) : Formula :=
  .ex (.and (fNum v 0) (fCalcUc 0 (b + 1) (r + 1)))

theorem bound_fCalcAndC_constL (ce : CExpr) {b r n} (hb : b < n) (hr : r < n) : Bound (fCalcAndC_constL ce b r) n :=
  ⟨bound_fCExpr ce (by omega), bound_fCalcAndC (by omega) (by omega) (by omega)⟩

theorem bound_fCalcAndC_constR {a n} (ce : CExpr) {r} (ha : a < n) (hr : r < n) : Bound (fCalcAndC_constR a ce r) n :=
  ⟨bound_fCExpr ce (by omega), bound_fCalcAndC (by omega) (by omega) (by omega)⟩

theorem bound_fCalcExC_lit (v : Nat) {b r n} (hb : b < n) (hr : r < n) : Bound (fCalcExC_lit v b r) n :=
  ⟨bound_fNum v (by omega), bound_fCalcExC (by omega) (by omega) (by omega)⟩

theorem bound_fCalcIc_constL (ce : CExpr) {b r n} (hb : b < n) (hr : r < n) : Bound (fCalcIc_constL ce b r) n :=
  ⟨bound_fCExpr ce (by omega), bound_fCalcIc (by omega) (by omega) (by omega)⟩

theorem bound_fCalcUc_lit (v : Nat) {b r n} (hb : b < n) (hr : r < n) : Bound (fCalcUc_lit v b r) n :=
  ⟨bound_fNum v (by omega), bound_fCalcUc (by omega) (by omega) (by omega)⟩

theorem eval_fCalcAndC_constL {V : Type} (E : V → V → Prop) (hNe : Nonempty V) (hMod : Model E)
    (ce : CExpr) (m : Nat) {b r : Nat} {s : Nat → V} (hb : s b = natObj E hNe hMod m) :
    eval E (fCalcAndC_constL ce b r) s ↔ s r = natObj E hNe hMod (AndC ce.eval m) := by
  simp only [fCalcAndC_constL, eval]
  constructor
  · rintro ⟨x, hx, ha⟩
    have hx' := (eval_fCExpr E hNe hMod ce).mp hx
    have hres := (eval_fCalcAndC_natObj E hNe hMod ce.eval m hx' (by simpa [pushValue] using hb)).mp ha
    simpa [pushValue] using hres
  · intro hr
    refine ⟨natObj E hNe hMod ce.eval, ?_, ?_⟩
    · rw [eval_fCExpr E hNe hMod ce]; rfl
    · rw [eval_fCalcAndC_natObj E hNe hMod ce.eval m]
      · simpa [pushValue] using hr
      · rfl
      · simpa [pushValue] using hb

theorem eval_fCalcAndC_constR {V : Type} (E : V → V → Prop) (hNe : Nonempty V) (hMod : Model E)
    (ce : CExpr) (m : Nat) {a r : Nat} {s : Nat → V} (ha : s a = natObj E hNe hMod m) :
    eval E (fCalcAndC_constR a ce r) s ↔ s r = natObj E hNe hMod (AndC m ce.eval) := by
  simp only [fCalcAndC_constR, eval]
  constructor
  · rintro ⟨x, hx, hand⟩
    have hx' := (eval_fCExpr E hNe hMod ce).mp hx
    have hres := (eval_fCalcAndC_natObj E hNe hMod m ce.eval (by simpa [pushValue] using ha) hx').mp hand
    simpa [pushValue] using hres
  · intro hr
    refine ⟨natObj E hNe hMod ce.eval, ?_, ?_⟩
    · rw [eval_fCExpr E hNe hMod ce]; rfl
    · rw [eval_fCalcAndC_natObj E hNe hMod m ce.eval]
      · simpa [pushValue] using hr
      · simpa [pushValue] using ha
      · rfl

theorem eval_fCalcExC_lit {V : Type} (E : V → V → Prop) (hNe : Nonempty V) (hMod : Model E)
    (v m : Nat) {b r : Nat} {s : Nat → V} (hb : s b = natObj E hNe hMod m) :
    eval E (fCalcExC_lit v b r) s ↔ s r = natObj E hNe hMod (ExC v m) := by
  simp only [fCalcExC_lit, eval]
  constructor
  · rintro ⟨x, hx, hex⟩
    have hx' := (eval_fNum E hNe hMod v).mp hx
    have hres := (eval_fCalcExC_natObj E hNe hMod v m hx' (by simpa [pushValue] using hb)).mp hex
    simpa [pushValue] using hres
  · intro hr
    refine ⟨natObj E hNe hMod v, ?_, ?_⟩
    · rw [eval_fNum E hNe hMod v]; rfl
    · rw [eval_fCalcExC_natObj E hNe hMod v m]
      · simpa [pushValue] using hr
      · rfl
      · simpa [pushValue] using hb

theorem eval_fCalcIc_constL {V : Type} (E : V → V → Prop) (hNe : Nonempty V) (hMod : Model E)
    (ce : CExpr) (m : Nat) {b r : Nat} {s : Nat → V} (hb : s b = natObj E hNe hMod m) :
    eval E (fCalcIc_constL ce b r) s ↔ s r = natObj E hNe hMod (Ic ce.eval m) := by
  simp only [fCalcIc_constL, eval]
  constructor
  · rintro ⟨x, hx, hic⟩
    have hx' := (eval_fCExpr E hNe hMod ce).mp hx
    have hres := (eval_fCalcIc_natObj E hNe hMod ce.eval m hx' (by simpa [pushValue] using hb)).mp hic
    simpa [pushValue] using hres
  · intro hr
    refine ⟨natObj E hNe hMod ce.eval, ?_, ?_⟩
    · rw [eval_fCExpr E hNe hMod ce]; rfl
    · rw [eval_fCalcIc_natObj E hNe hMod ce.eval m]
      · simpa [pushValue] using hr
      · rfl
      · simpa [pushValue] using hb

theorem eval_fCalcUc_lit {V : Type} (E : V → V → Prop) (hNe : Nonempty V) (hMod : Model E)
    (v m : Nat) {b r : Nat} {s : Nat → V} (hb : s b = natObj E hNe hMod m) :
    eval E (fCalcUc_lit v b r) s ↔ s r = natObj E hNe hMod (Uc v m) := by
  simp only [fCalcUc_lit, eval]
  constructor
  · rintro ⟨x, hx, huc⟩
    have hx' := (eval_fNum E hNe hMod v).mp hx
    have hres := (eval_fCalcUc_natObj E hNe hMod v m hx' (by simpa [pushValue] using hb)).mp huc
    simpa [pushValue] using hres
  · intro hr
    refine ⟨natObj E hNe hMod v, ?_, ?_⟩
    · rw [eval_fNum E hNe hMod v]; rfl
    · rw [eval_fCalcUc_natObj E hNe hMod v m]
      · simpa [pushValue] using hr
      · rfl
      · simpa [pushValue] using hb

/-- Encodes `res = ExC v (AndC ceDom.eval (AndC prev ceSucc.eval))` (depth 2). -/
def fNumStep (v : Nat) (ceDom ceSucc : CExpr) (prev res : Nat) : Formula :=
  .ex (.ex (.and (fCalcAndC_constR (prev + 2) ceSucc 1)
    (.and (fCalcAndC_constL ceDom 1 0) (fCalcExC_lit v 0 (res + 2)))))

theorem bound_fNumStep {v : Nat} {ceDom ceSucc : CExpr} {p r n : Nat} (hp : p < n) (hr : r < n) :
    Bound (fNumStep v ceDom ceSucc p r) n :=
  ⟨bound_fCalcAndC_constR ceSucc (by omega) (by omega),
   bound_fCalcAndC_constL ceDom (by omega) (by omega),
   bound_fCalcExC_lit v (by omega) (by omega)⟩

theorem eval_fNumStep_natObj {V : Type} (E : V → V → Prop) (hNe : Nonempty V) (hMod : Model E)
    (v : Nat) (ceDom ceSucc : CExpr) (m : Nat) {p r : Nat} {s : Nat → V}
    (hp : s p = natObj E hNe hMod m) :
    eval E (fNumStep v ceDom ceSucc p r) s ↔
      s r = natObj E hNe hMod (ExC v (AndC ceDom.eval (AndC m ceSucc.eval))) := by
  simp only [fNumStep, eval]
  constructor
  · rintro ⟨a1, a2, ha1, ha2, hres⟩
    have ha1' := (eval_fCalcAndC_constR E hNe hMod ceSucc m (by simpa [pushValue] using hp)).mp ha1
    have ha2' := (eval_fCalcAndC_constL E hNe hMod ceDom (AndC m ceSucc.eval) ha1').mp ha2
    have hres' := (eval_fCalcExC_lit E hNe hMod v (AndC ceDom.eval (AndC m ceSucc.eval)) ha2').mp hres
    simpa [pushValue] using hres'
  · intro hr
    refine ⟨natObj E hNe hMod (AndC m ceSucc.eval), natObj E hNe hMod (AndC ceDom.eval (AndC m ceSucc.eval)), ?_, ?_, ?_⟩
    · rw [eval_fCalcAndC_constR E hNe hMod ceSucc m]; · rfl
      · simpa [pushValue] using hp
    · rw [eval_fCalcAndC_constL E hNe hMod ceDom (AndC m ceSucc.eval)]; · rfl
      · rfl
    · rw [eval_fCalcExC_lit E hNe hMod v (AndC ceDom.eval (AndC m ceSucc.eval))]
      · simpa [pushValue] using hr
      · rfl

/-- Helper encoding `y = Uc 10 (Ic ceEmpty.eval (ExC 11 x))` (depth 2). -/
def fDiagWrapOuter (ceEmpty : CExpr) (x y : Nat) : Formula :=
  .ex (.ex (.and (fCalcExC_lit 11 (x + 2) 1)
    (.and (fCalcIc_constL ceEmpty 1 0) (fCalcUc_lit 10 0 (y + 2)))))

theorem bound_fDiagWrapOuter (ceEmpty : CExpr) {x y n} (hx : x < n) (hy : y < n) :
    Bound (fDiagWrapOuter ceEmpty x y) n :=
  ⟨bound_fCalcExC_lit 11 (by omega) (by omega),
   bound_fCalcIc_constL ceEmpty (by omega) (by omega),
   bound_fCalcUc_lit 10 (by omega) (by omega)⟩

theorem eval_fDiagWrapOuter_natObj {V : Type} (E : V → V → Prop) (hNe : Nonempty V) (hMod : Model E)
    (ceEmpty : CExpr) (m : Nat) {ix iy : Nat} {s : Nat → V} (hx : s ix = natObj E hNe hMod m) :
    eval E (fDiagWrapOuter ceEmpty ix iy) s ↔
      s iy = natObj E hNe hMod (Uc 10 (Ic ceEmpty.eval (ExC 11 m))) := by
  simp only [fDiagWrapOuter, eval]
  constructor
  · rintro ⟨ex1, imp1, hex1, himp1, hres⟩
    have hex1' := (eval_fCalcExC_lit E hNe hMod 11 m (by simpa [pushValue] using hx)).mp hex1
    have himp1' := (eval_fCalcIc_constL E hNe hMod ceEmpty (ExC 11 m) hex1').mp himp1
    have hres' := (eval_fCalcUc_lit E hNe hMod 10 (Ic ceEmpty.eval (ExC 11 m)) himp1').mp hres
    simpa [pushValue] using hres'
  · intro hy
    refine ⟨natObj E hNe hMod (ExC 11 m), natObj E hNe hMod (Ic ceEmpty.eval (ExC 11 m)), ?_, ?_, ?_⟩
    · rw [eval_fCalcExC_lit E hNe hMod 11 m]; · rfl
      · simpa [pushValue] using hx
    · rw [eval_fCalcIc_constL E hNe hMod ceEmpty (ExC 11 m)]; · rfl
      · rfl
    · rw [eval_fCalcUc_lit E hNe hMod 10 (Ic ceEmpty.eval (ExC 11 m))]
      · simpa [pushValue] using hy
      · rfl

/-- Parametric wrapper encoding `y = Uc 10 (Ic ceEmpty.eval (ExC 11 (AndC ceD11.eval (AndC n0 c))))` (depth 2). -/
def fDiagWrapP (ceEmpty ceD11 : CExpr) (n0 c y : Nat) : Formula :=
  .ex (.ex (.and (fCalcAndC (n0 + 2) (c + 2) 1)
    (.and (fCalcAndC_constL ceD11 1 0) (fDiagWrapOuter ceEmpty 0 (y + 2)))))

theorem bound_fDiagWrapP (ceEmpty ceD11 : CExpr) {n0 c y n} (hn0 : n0 < n) (hc : c < n) (hy : y < n) :
    Bound (fDiagWrapP ceEmpty ceD11 n0 c y) n :=
  ⟨bound_fCalcAndC (by omega) (by omega) (by omega),
   bound_fCalcAndC_constL ceD11 (by omega) (by omega),
   bound_fDiagWrapOuter ceEmpty (by omega) (by omega)⟩

theorem eval_fDiagWrapP_natObj {V : Type} (E : V → V → Prop) (hNe : Nonempty V) (hMod : Model E)
    (ceEmpty ceD11 : CExpr) (m c : Nat) {in0 ic iy : Nat} {s : Nat → V}
    (hn0 : s in0 = natObj E hNe hMod m) (hc : s ic = natObj E hNe hMod c) :
    eval E (fDiagWrapP ceEmpty ceD11 in0 ic iy) s ↔
      s iy = natObj E hNe hMod (Uc 10 (Ic ceEmpty.eval (ExC 11 (AndC ceD11.eval (AndC m c))))) := by
  simp only [fDiagWrapP, eval]
  constructor
  · rintro ⟨a1, a2, ha1, ha2, hres⟩
    have ha1' := (eval_fCalcAndC_natObj E hNe hMod m c (by simpa [pushValue] using hn0) (by simpa [pushValue] using hc)).mp ha1
    have ha2' := (eval_fCalcAndC_constL E hNe hMod ceD11 (AndC m c) ha1').mp ha2
    have hres' := (eval_fDiagWrapOuter_natObj E hNe hMod ceEmpty (AndC ceD11.eval (AndC m c)) ha2').mp hres
    simpa [pushValue] using hres'
  · intro hy
    refine ⟨natObj E hNe hMod (AndC m c), natObj E hNe hMod (AndC ceD11.eval (AndC m c)), ?_, ?_, ?_⟩
    · rw [eval_fCalcAndC_natObj E hNe hMod m c]; · rfl
      · simpa [pushValue] using hn0
      · simpa [pushValue] using hc
    · rw [eval_fCalcAndC_constL E hNe hMod ceD11 (AndC m c)]; · rfl
      · rfl
    · rw [eval_fDiagWrapOuter_natObj E hNe hMod ceEmpty (AndC ceD11.eval (AndC m c))]
      · simpa [pushValue] using hy
      · rfl

/-- Parametric ZF formula representing `y = df c` via two `FunctionOn` maps `f0, f1` on `c + 1`. -/
def fDiagFnP (ceEmpty ceD11 ceD12 ceZ11 ceZ12 ceS12 ceS11 : CExpr) (c y : Nat) : Formula :=
  .ex (.ex (.ex (.ex (.ex -- e0=4, c1=3, f0=2, f1=1, n0=0
    (.and (fEmpty 4)
    (.and (fSucc (c + 5) 3)
    (.and (fFunctionOn 2 3)
    (.and (fFunctionOn 1 3)
    (.and (.ex (.and (fAt 3 5 0) (fCExpr ceZ11 0)))
    (.and (.ex (.and (fAt 2 5 0) (fCExpr ceZ12 0)))
    (.and (.all (.imp (.mem 0 (c + 6)) -- i=0, n0=1, f1=2, f0=3, c1=4, e0=5
      (.ex (.ex (.ex (.ex (.ex -- si=4, a0=3, a1=2, b0=1, b1=0; i=5, n0=6, f1=7, f0=8
        (.and (fSucc 5 4)
        (.and (fAt 8 5 3)
        (.and (fAt 7 5 2)
        (.and (fAt 8 4 1)
        (.and (fAt 7 4 0)
        (.and (fNumStep 12 ceD12 ceS12 2 1)
              (fNumStep 11 ceD11 ceS11 3 0))))))))))))))
    (.and (fAt 2 (c + 5) 0)
      (fDiagWrapP ceEmpty ceD11 0 (c + 5) (y + 5))))))))))))))

theorem bound_fDiagFnP (ceEmpty ceD11 ceD12 ceZ11 ceZ12 ceS12 ceS11 : CExpr) {c y n} (hc : c < n) (hy : y < n) :
    Bound (fDiagFnP ceEmpty ceD11 ceD12 ceZ11 ceZ12 ceS12 ceS11 c y) n :=
  ⟨bound_fEmpty (by omega), bound_fSucc (by omega) (by omega),
   bound_fFunctionOn (by omega) (by omega), bound_fFunctionOn (by omega) (by omega),
   ⟨bound_fAt (by omega) (by omega) (by omega), bound_fCExpr ceZ11 (by omega)⟩,
   ⟨bound_fAt (by omega) (by omega) (by omega), bound_fCExpr ceZ12 (by omega)⟩,
   ⟨⟨by omega, by omega⟩, bound_fSucc (by omega) (by omega),
    bound_fAt (by omega) (by omega) (by omega), bound_fAt (by omega) (by omega) (by omega),
    bound_fAt (by omega) (by omega) (by omega), bound_fAt (by omega) (by omega) (by omega),
    bound_fNumStep (by omega) (by omega), bound_fNumStep (by omega) (by omega)⟩,
   bound_fAt (by omega) (by omega) (by omega), bound_fDiagWrapP ceEmpty ceD11 (by omega) (by omega) (by omega)⟩

theorem eval_fDiagFnP_natObj {V : Type} (E : V → V → Prop) (hNe : Nonempty V) (hMod : Model E)
    (ceEmpty ceD11 ceD12 ceZ11 ceZ12 ceS12 ceS11 : CExpr)
    (n0 n1 : Nat → Nat)
    (hn0_0 : n0 0 = ceZ11.eval)
    (hn1_0 : n1 0 = ceZ12.eval)
    (hn0_s : ∀ k, n0 (k + 1) = ExC 12 (AndC ceD12.eval (AndC (n1 k) ceS12.eval)))
    (hn1_s : ∀ k, n1 (k + 1) = ExC 11 (AndC ceD11.eval (AndC (n0 k) ceS11.eval)))
    (df : Nat → Nat)
    (hdf : ∀ c, df c = Uc 10 (Ic ceEmpty.eval (ExC 11 (AndC ceD11.eval (AndC (n0 c) c)))))
    (c : Nat) {ic iy : Nat} {s : Nat → V} (hc : s ic = natObj E hNe hMod c) :
    eval E (fDiagFnP ceEmpty ceD11 ceD12 ceZ11 ceZ12 ceS12 ceS11 ic iy) s ↔
      s iy = natObj E hNe hMod (df c) := by
  constructor
  · intro h
    simp only [fDiagFnP, eval, eval_fEmpty, eval_fSucc, eval_fFunctionOn, eval_fAt] at h
    rcases h with ⟨e0, c1, f0, f1, vn0, he0, hc1, hf0, hf1, ⟨v0, hv0at, hv0c⟩, ⟨v1, hv1at, hv1c⟩, hstep, hn0at, hwrap⟩
    have he0' : e0 = natObj E hNe hMod 0 := empty_unique E hNe hMod he0 (emptyObj_spec E hNe hMod)
    have hc1' : c1 = natObj E hNe hMod (c + 1) :=
      succ_unique E hNe hMod ((by simpa [pushValue] using hc) ▸ hc1) (succObj_spec E hNe hMod _)
    subst he0'; subst hc1'
    have hv0' : v0 = natObj E hNe hMod (n0 0) := by
      rw [hn0_0]; exact (eval_fCExpr E hNe hMod ceZ11).mp hv0c
    have hv1' : v1 = natObj E hNe hMod (n1 0) := by
      rw [hn1_0]; exact (eval_fCExpr E hNe hMod ceZ12).mp hv1c
    rw [hv0'] at hv0at
    rw [hv1'] at hv1at
    have hval : ∀ k ≤ c, AtP E f0 (natObj E hNe hMod k) (natObj E hNe hMod (n0 k)) ∧
                          AtP E f1 (natObj E hNe hMod k) (natObj E hNe hMod (n1 k)) := by
      intro k hk
      induction k with
      | zero => exact ⟨hv0at, hv1at⟩
      | succ k ih =>
        have hklt : k < c := Nat.lt_of_succ_le hk
        rcases ih (Nat.le_of_lt hklt) with ⟨ih0, ih1⟩
        have hmemk : E (natObj E hNe hMod k) (s ic) := by
          rw [hc]; exact (mem_natObj_iff E hNe hMod c).mpr ⟨k, hklt, rfl⟩
        rcases hstep (natObj E hNe hMod k) (by simpa [pushValue] using hmemk) with
          ⟨si, a0, a1, b0, b1, hsi, ha0, ha1, hb0, hb1, hs0, hs1⟩
        have hsi' : si = natObj E hNe hMod (k + 1) := succ_unique E hNe hMod hsi (succObj_spec E hNe hMod _)
        subst hsi'
        have hdomk : E (natObj E hNe hMod k) (natObj E hNe hMod (c + 1)) :=
          (mem_natObj_iff E hNe hMod (c + 1)).mpr ⟨k, by omega, rfl⟩
        have ha0' : a0 = natObj E hNe hMod (n0 k) := by
          rcases hf0.1 _ hdomk with ⟨u, _, huniq⟩
          exact (huniq a0 ha0).trans (huniq _ ih0).symm
        have ha1' : a1 = natObj E hNe hMod (n1 k) := by
          rcases hf1.1 _ hdomk with ⟨u, _, huniq⟩
          exact (huniq a1 ha1).trans (huniq _ ih1).symm
        subst ha0'; subst ha1'
        have hb0' : b0 = natObj E hNe hMod (n0 (k + 1)) := by
          rw [hn0_s]
          exact (eval_fNumStep_natObj E hNe hMod 12 ceD12 ceS12 (n1 k) (p := 2) (r := 1) rfl).mp hs0
        have hb1' : b1 = natObj E hNe hMod (n1 (k + 1)) := by
          rw [hn1_s]
          exact (eval_fNumStep_natObj E hNe hMod 11 ceD11 ceS11 (n0 k) (p := 3) (r := 0) rfl).mp hs1
        rw [hb0'] at hb0
        rw [hb1'] at hb1
        exact ⟨hb0, hb1⟩
    have hn0' : vn0 = natObj E hNe hMod (n0 c) := by
      have hdomc : E (natObj E hNe hMod c) (natObj E hNe hMod (c + 1)) :=
        (mem_natObj_iff E hNe hMod (c + 1)).mpr ⟨c, Nat.lt_succ_self c, rfl⟩
      rcases hf0.1 _ hdomc with ⟨u, _, huniq⟩
      have hn0at' : AtP E f0 (natObj E hNe hMod c) vn0 := by simpa [pushValue, hc] using hn0at
      exact (huniq vn0 hn0at').trans (huniq _ (hval c (Nat.le_refl c)).1).symm
    have hres := (eval_fDiagWrapP_natObj E hNe hMod ceEmpty ceD11 (n0 c) c (in0 := 0) (ic := ic + 5) (iy := iy + 5) hn0' (by simpa [pushValue] using hc)).mp hwrap
    rw [hdf c]
    simpa [pushValue] using hres
  · intro hy
    have hbuild : ∀ k : Nat, ∃ f0 f1 : V,
        FunctionOnP E f0 (natObj E hNe hMod (k + 1)) ∧
        FunctionOnP E f1 (natObj E hNe hMod (k + 1)) ∧
        ∀ j ≤ k, AtP E f0 (natObj E hNe hMod j) (natObj E hNe hMod (n0 j)) ∧
                 AtP E f1 (natObj E hNe hMod j) (natObj E hNe hMod (n1 j)) := by
      intro k
      induction k with
      | zero =>
        rcases functionOn_extend E hNe hMod (functionOn_empty E hNe hMod) (natObj E hNe hMod (n0 0)) with ⟨f0, hf0, hat0, _⟩
        rcases functionOn_extend E hNe hMod (functionOn_empty E hNe hMod) (natObj E hNe hMod (n1 0)) with ⟨f1, hf1, hat1, _⟩
        exact ⟨f0, f1, hf0, hf1, fun j hj => by have hj0 : j = 0 := (by omega); rw [hj0]; exact ⟨hat0, hat1⟩⟩
      | succ k ih =>
        rcases ih with ⟨f0, f1, hf0, hf1, hval⟩
        rcases functionOn_extend E hNe hMod hf0 (natObj E hNe hMod (n0 (k + 1))) with ⟨f0', hf0', hat0, hlt0⟩
        rcases functionOn_extend E hNe hMod hf1 (natObj E hNe hMod (n1 (k + 1))) with ⟨f1', hf1', hat1, hlt1⟩
        refine ⟨f0', f1', hf0', hf1', fun j hj => ?_⟩
        rcases Nat.lt_or_eq_of_le hj with hltj | rfl
        · exact ⟨(hlt0 j hltj _).mpr (hval j (Nat.le_of_lt_succ hltj)).1,
                 (hlt1 j hltj _).mpr (hval j (Nat.le_of_lt_succ hltj)).2⟩
        · exact ⟨hat0, hat1⟩
    rcases hbuild c with ⟨f0, f1, hf0, hf1, hval⟩
    simp only [fDiagFnP, eval, eval_fEmpty, eval_fSucc, eval_fFunctionOn, eval_fAt]
    refine ⟨emptyObj E hNe hMod, natObj E hNe hMod (c + 1), f0, f1, natObj E hNe hMod (n0 c),
      emptyObj_spec E hNe hMod, ?_, hf0, hf1,
      ⟨natObj E hNe hMod (n0 0), (hval 0 (Nat.zero_le c)).1, ?_⟩,
      ⟨natObj E hNe hMod (n1 0), (hval 0 (Nat.zero_le c)).2, ?_⟩,
      ?_, ?_, ?_⟩
    · simpa [pushValue, hc, natObj] using succObj_spec E hNe hMod (natObj E hNe hMod c)
    · rw [eval_fCExpr E hNe hMod ceZ11]; exact congrArg (natObj E hNe hMod) hn0_0
    · rw [eval_fCExpr E hNe hMod ceZ12]; exact congrArg (natObj E hNe hMod) hn1_0
    · intro x hx
      have hx' : E x (natObj E hNe hMod c) := by simpa [pushValue, hc] using hx
      rcases (mem_natObj_iff E hNe hMod c).mp hx' with ⟨j, hjc, rfl⟩
      refine ⟨natObj E hNe hMod (j + 1), natObj E hNe hMod (n0 j), natObj E hNe hMod (n1 j),
        natObj E hNe hMod (n0 (j + 1)), natObj E hNe hMod (n1 (j + 1)),
        succObj_spec E hNe hMod _,
        (hval j (Nat.le_of_lt hjc)).1, (hval j (Nat.le_of_lt hjc)).2,
        (hval (j + 1) hjc).1, (hval (j + 1) hjc).2, ?_, ?_⟩
      · rw [eval_fNumStep_natObj E hNe hMod 12 ceD12 ceS12 (n1 j)]
        · exact congrArg (natObj E hNe hMod) (hn0_s j)
        · rfl
      · rw [eval_fNumStep_natObj E hNe hMod 11 ceD11 ceS11 (n0 j)]
        · exact congrArg (natObj E hNe hMod) (hn1_s j)
        · rfl
    · simpa [pushValue, hc] using (hval c (Nat.le_refl c)).1
    · rw [eval_fDiagWrapP_natObj E hNe hMod ceEmpty ceD11 (n0 c) c]
      · rw [← hdf c]; simpa [pushValue] using hy
      · rfl
      · simpa [pushValue] using hc

/-- Parametric diagonal theorem: returns the existential directly so instantiating with
    concrete `CExpr` values never triggers kernel reduction of Gödel codes! -/
theorem diag_core
    (ceEmpty ceD11 ceD12 ceZ11 ceZ12 ceS12 ceS11 : CExpr)
    (n0 n1 : Nat → Nat)
    (hn0_0 : n0 0 = ceZ11.eval)
    (hn1_0 : n1 0 = ceZ12.eval)
    (hn0_s : ∀ k, n0 (k + 1) = ExC 12 (AndC ceD12.eval (AndC (n1 k) ceS12.eval)))
    (hn1_s : ∀ k, n1 (k + 1) = ExC 11 (AndC ceD11.eval (AndC (n0 k) ceS11.eval)))
    (df : Nat → Nat)
    (hdf : ∀ c, df c = Uc 10 (Ic ceEmpty.eval (ExC 11 (AndC ceD11.eval (AndC (n0 c) c)))))
    (hchi : ∀ c θ, chi0 (kappa (.ex (.and (numForm c) θ))) =
      Uc 10 (Ic ceEmpty.eval (ExC 11 (AndC ceD11.eval (AndC (n0 c) (chi [11, 10] (J_trans 1 θ))))))) :
    ∃ G : Formula, Closed G ∧ Provable (sourceIff G (PalomarZF207.Neg (provCBox G))) := by
  let θ : Formula := PalomarZF207.Neg (.ex (.and (fDiagFnP ceEmpty ceD11 ceD12 ceZ11 ceZ12 ceS12 ceS11 1 0) fArithProvC1Var))
  have hBoundTheta : Bound θ 1 :=
    ⟨⟨bound_fDiagFnP ceEmpty ceD11 ceD12 ceZ11 ceZ12 ceS12 ceS11 (by omega) (by omega),
      bound_mono bound_fArithProvC1Var (by omega)⟩, trivial⟩
  have hgen : ∀ c : Nat, c = chi [11, 10] (J_trans 1 θ) →
      ∃ G : Formula, Closed G ∧ Provable (sourceIff G (PalomarZF207.Neg (provCBox G))) := by
    intro c hc
    let G : Formula := .ex (.and (numForm c) θ)
    have hClosedG : Closed G := ⟨bound_fNum c (by omega), hBoundTheta⟩
    refine ⟨G, hClosedG, ?_⟩
    have hClosedIff : Closed (sourceIff G (PalomarZF207.Neg (provCBox G))) :=
      ⟨⟨hClosedG, ⟨bound_provCBox G, trivial⟩⟩, ⟨⟨bound_provCBox G, trivial⟩, hClosedG⟩⟩
    have hChiG : chi0 (kappa G) = df c := by
      change chi0 (kappa (.ex (.and (numForm c) θ))) = df c
      rw [hchi c θ, ← hc, hdf c]
    apply zf_semantic_complete _ hClosedIff
    intro V E hNe hMod s
    simp only [sourceIff, PalomarZF207.Neg, eval]
    have hG : eval E G s ↔ ¬ eval E fArithProvC1Var (pushValue s (natObj E hNe hMod (df c))) := by
      change eval E (.ex (.and (numForm c) θ)) s ↔ _
      simp only [θ, PalomarZF207.Neg, eval, numForm, eval_fNum E hNe hMod]
      constructor
      · rintro ⟨x, hx, hnot⟩ hprov
        have hx' : x = natObj E hNe hMod c := hx
        subst hx'
        apply hnot
        refine ⟨natObj E hNe hMod (df c), ?_, ?_⟩
        · rw [eval_fDiagFnP_natObj E hNe hMod ceEmpty ceD11 ceD12 ceZ11 ceZ12 ceS12 ceS11
                n0 n1 hn0_0 hn1_0 hn0_s hn1_s df hdf c]
          · rfl
          · rfl
        · exact (eval_bound bound_fArithProvC1Var (fun i hi => by have hi0 : i = 0 := (by omega); rw [hi0]; rfl)).mpr hprov
      · intro hnot
        refine ⟨natObj E hNe hMod c, rfl, ?_⟩
        rintro ⟨y, hy, hprov⟩
        have hy' : y = natObj E hNe hMod (df c) :=
          (eval_fDiagFnP_natObj E hNe hMod ceEmpty ceD11 ceD12 ceZ11 ceZ12 ceS12 ceS11
            n0 n1 hn0_0 hn1_0 hn0_s hn1_s df hdf c (ic := 1) (iy := 0) rfl).mp hy
        subst hy'
        apply hnot
        exact (eval_bound bound_fArithProvC1Var (fun i hi => by have hi0 : i = 0 := (by omega); rw [hi0]; rfl)).mp hprov
    have hBox : eval E (provCBox G) s ↔ eval E fArithProvC1Var (pushValue s (natObj E hNe hMod (df c))) := by
      simp only [provCBox, hChiG, eval, numForm, eval_fNum E hNe hMod]
      constructor
      · rintro ⟨y, hy, hprov⟩
        have hy' : y = natObj E hNe hMod (df c) := hy
        subst hy'; exact hprov
      · intro hprov; exact ⟨natObj E hNe hMod (df c), rfl, hprov⟩
    exact ⟨fun h1 h2 => (hG.mp h1) (hBox.mp h2), fun h1 => hG.mpr (fun h2 => h1 (hBox.mpr h2))⟩
  exact hgen (chi [11, 10] (J_trans 1 θ)) rfl

theorem provC_box_diag_aux :
    (∀ ψ : Formula, Closed ψ →
      (∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E → ∀ s : Nat → V, eval E ψ s) →
      Provable ψ) ∧
    (∃ G : Formula, Closed G ∧ Provable (sourceIff G (PalomarZF207.Neg (provCBox G)))) :=
  ⟨zf_semantic_complete,
   diag_core ceEmpty10 ceDom11 ceDom12 ceZero11 ceZero12 ceSucc12_11 ceSucc11_12
     numC0 numC1 numC0_zero numC1_zero numC0_succ numC1_succ diagFn (fun _ => rfl)
     chi0_kappa_ex_numForm⟩

end ProvCBoxDiagProof

theorem solution :
    (∀ ψ : Formula, Closed ψ →
      (∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E → ∀ s : Nat → V, eval E ψ s) →
      Provable ψ) ∧
    (∃ G : Formula, Closed G ∧ Provable (sourceIff G (Neg (PalomarZF207ChiGate.provCBox G)))) :=
  ProvCBoxDiagProof.provC_box_diag_aux

