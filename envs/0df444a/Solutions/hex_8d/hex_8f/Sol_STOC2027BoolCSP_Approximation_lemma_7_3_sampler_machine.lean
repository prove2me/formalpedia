-- Prove2me | solution 1 for STOC2027BoolCSP.Approximation.lemma_7_3_sampler_machine
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:03:54.958657+00:00
-- url     : https://prove2.me/submissions/6a105f83-3fdd-4640-9c0d-ba082827f030

import Mathlib
import Definitions.hex_2a.hex_39.Def_STOC2027BoolCSP_Approximation_Encoding
import Definitions.hex_65.hex_bf.Def_STOC2027BoolCSP_Approximation_Machine
import Definitions.hex_82.hex_92.Def_STOC2027BoolCSP_Approximation_Sampler
import Definitions.hex_83.hex_39.Def_BuhaiPapers_Background_PolyTime_Rat
import Definitions.hex_7b.hex_e3.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Int_Binary
import Theorems.hex_99.hex_38.Thm_HypergraphUnreliability_FPRAS_coin_bridge
import Theorems.hex_a8.hex_10.Thm_STOC2027BoolCSP_Approximation_Raw_sampler_polytime
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

namespace STOC2027BoolCSP.Approximation.SMach

def leadTrue (u : List Bool) : ℕ := (u.takeWhile id).length

def ltStep (s : Bool × ℕ) (b : Bool) : Bool × ℕ := if s.1 && b then (true, s.2 + 1) else (false, s.2)

lemma foldl_ltStep_false (u : List Bool) (c : ℕ) : u.foldl ltStep (false, c) = (false, c) := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [ltStep, ih]

lemma foldl_ltStep (u : List Bool) (c : ℕ) : u.foldl ltStep (true, c) = ((u.all id), c + leadTrue u) := by
  induction u generalizing c with
  | nil => simp [leadTrue]
  | cons b u ih =>
    cases b
    · simp [ltStep, foldl_ltStep_false, leadTrue]
    · simp only [List.foldl_cons, ltStep, Bool.and_self, if_true, ih, leadTrue, List.takeWhile_cons,
        id_eq, List.length_cons, List.all_cons, Bool.true_and]
      simp; omega

lemma leadTrue_eq (u : List Bool) : leadTrue u = (u.foldl ltStep (true, 0)).2 := by
  rw [foldl_ltStep]; simp

theorem leadTrue_pt : ComputableTidilyInPolyTime leadTrue encBits encUnary := by
  have hstep : ComputableTidilyInPolyTime (fun p : (Bool × ℕ) × Bool => ltStep p.1 p.2)
      (encPair (encPair encBool encUnary) encBool) (encPair encBool encUnary) := by
    unfold ltStep; fun_prop
  have h := foldl_of_bounded_growth (encA := encBool) (encL := encBits) (list := fun u : List Bool => u)
    (init := fun _ => ((true, 0) : Bool × ℕ)) id' (const _) hstep (growth := 1) (by
      intro s b
      unfold ltStep
      split_ifs <;> simp [encUnary_apply])
  have h2 := (snd encBool encUnary).comp h
  simpa [Function.comp_def, ← leadTrue_eq] using h2

@[fun_prop]
theorem leadTrue_pt' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List Bool}
    (hf : ComputableTidilyInPolyTime f encIn encBits) :
    ComputableTidilyInPolyTime (fun a => leadTrue (f a)) encIn encUnary := leadTrue_pt.comp hf

@[fun_prop]
theorem bitsDrop' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List Bool} {c : γ → ℕ}
    (hf : ComputableTidilyInPolyTime f encIn encBits) (hc : ComputableTidilyInPolyTime c encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => (f a).drop (c a)) encIn encBits :=
  (dropUnary (encA := encBool) (encL := encBits)).comp (hf.prod hc)

@[fun_prop]
theorem bitsTake' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List Bool} {c : γ → ℕ}
    (hf : ComputableTidilyInPolyTime f encIn encBits) (hc : ComputableTidilyInPolyTime c encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => (f a).take (c a)) encIn encBits :=
  listToBits.comp (listTakeWithInput (bitsToList.comp hf) hc)

@[fun_prop]
theorem ofBits' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List Bool}
    (hf : ComputableTidilyInPolyTime f encIn encBits) :
    ComputableTidilyInPolyTime (fun a => ofBits (f a)) encIn encNat := bitsToNat.comp hf

/-! ### Writers -/

theorem unaryCode_pt : ComputableTidilyInPolyTime unaryCode encUnary encBits := by
  unfold unaryCode
  have h : ComputableTidilyInPolyTime (fun n : ℕ => List.replicate n true) encUnary encBits :=
    id'.of_enc_eq (fun _ => rfl)
  exact bitsAppend h (const _)

theorem natCode_pt : ComputableTidilyInPolyTime natCode encNat encBits := by
  unfold natCode
  have hb : ComputableTidilyInPolyTime (fun x : ℕ => Nat.bits x) encNat encBits :=
    id'.of_enc_eq (fun _ => rfl)
  exact bitsAppend (unaryCode_pt.comp (length_bits.comp hb)) hb

@[fun_prop]
theorem natCode_pt' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableTidilyInPolyTime f encIn encNat) :
    ComputableTidilyInPolyTime (fun a => natCode (f a)) encIn encBits := natCode_pt.comp hf

theorem intCode_pt : ComputableTidilyInPolyTime intCode encIntBin encBits := by
  unfold intCode
  exact bitsCons intBin_isNeg (natCode_pt.comp intBin_natAbs)

@[fun_prop]
theorem intCode_pt' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℤ}
    (hf : ComputableTidilyInPolyTime f encIn encIntBin) :
    ComputableTidilyInPolyTime (fun a => intCode (f a)) encIn encBits := intCode_pt.comp hf

theorem ratCode_pt : ComputableTidilyInPolyTime ratCode Encoding.encRat encBits := by
  unfold ratCode
  exact bitsAppend (intCode_pt.comp (ComputableInPolyTime.rat_num.tidy))
    (natCode_pt.comp (ComputableInPolyTime.rat_den.tidy))

@[fun_prop]
theorem ratCode_pt' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℚ}
    (hf : ComputableTidilyInPolyTime f encIn Encoding.encRat) :
    ComputableTidilyInPolyTime (fun a => ratCode (f a)) encIn encBits := ratCode_pt.comp hf


lemma leadTrue_replicate (k : ℕ) (rest : List Bool) :
    leadTrue (List.replicate k true ++ false :: rest) = k := by
  unfold leadTrue
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ]

/-- The bridge input of `unaryCode b` with coins `s`. -/
lemma bridgeInput_unary (b : ℕ) (coins : List Bool) :
    HypergraphUnreliability.FPRAS.bridgeInput (unaryCode b) coins =
      List.replicate (2 * b + 1) true ++ false :: (false :: coins.reverse) := by
  simp only [HypergraphUnreliability.FPRAS.bridgeInput, HypergraphUnreliability.FPRAS.doubledCode,
    unaryCode, List.flatMap_append, List.flatMap_replicate, List.flatMap_cons, List.flatMap_nil]
  have hf : ∀ b : ℕ, (List.replicate b [true, true]).flatten = List.replicate (2 * b) true := by
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [List.replicate_succ, List.flatten_cons, ih,
        show 2 * (b + 1) = 2 + 2 * b by ring, List.replicate_add]
      rfl
  rw [hf, show 2 * b + 1 = 2 * b + 1 by rfl, List.replicate_succ']
  simp

/-- The coins recovered from a bridge input of a unary code. -/
def coinsOf (x : List Bool) : List Bool := (x.drop (leadTrue x + 2)).reverse

lemma coinsOf_bridge (b : ℕ) (coins : List Bool) :
    coinsOf (HypergraphUnreliability.FPRAS.bridgeInput (unaryCode b) coins) = coins := by
  unfold coinsOf
  rw [bridgeInput_unary, leadTrue_replicate]
  rw [show (2 * b + 1) + 2 = (List.replicate (2 * b + 1) true ++ [false, false]).length by simp]
  rw [show List.replicate (2 * b + 1) true ++ false :: false :: coins.reverse =
    (List.replicate (2 * b + 1) true ++ [false, false]) ++ coins.reverse by simp]
  rw [List.drop_left, List.reverse_reverse]

lemma leadTrue_unaryCode (b : ℕ) : leadTrue (unaryCode b) = b := by
  simpa [unaryCode] using leadTrue_replicate b []

lemma haltsWithin_mono {M : CoinMachine} {input tape out : List Bool} {T T' : ℕ}
    (h : M.HaltsWithin input tape T out) (hT : T ≤ T') : M.HaltsWithin input tape T' out := by
  obtain ⟨s, c, hs, h1, h2, h3⟩ := h
  exact ⟨s, c, hs.trans hT, h1, h2, h3⟩

lemma eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; omega
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

/-- The Turing machine of a coin machine of the coin bridge, viewed as a coin machine here. -/
def toCoin (M : HypergraphUnreliability.FPRAS.CoinMachine) : CoinMachine where
  tm := M.tm
  finiteAlphabet := M.finiteAlphabet
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet
  kCoin := M.kCoin
  coin_ne_input := M.coin_ne_input
  coin_ne_output := M.coin_ne_output
  coinAlphabet := M.coinAlphabet

lemma toCoin_haltsWithin (M : HypergraphUnreliability.FPRAS.CoinMachine)
    {input tape out : List Bool} {T : ℕ} (h : M.RunsWithin input tape T out) :
    (toCoin M).HaltsWithin input tape T out := by
  obtain ⟨s, c, hs, hcfg, hl, hout, _⟩ := h
  exact ⟨s, c, hs, hcfg, hl, hout⟩

end STOC2027BoolCSP.Approximation.SMach

open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.SMach in
theorem solution :
    ∃ (Mach : CoinMachine) (P : Polynomial ℕ), ∀ b : ℕ, 2 ≤ b → ∀ s : Fin b → Bool,
      Mach.HaltsWithin (unaryCode b) (List.ofFn s) (P.eval b) (ratCode (Sampler.sampleOut b s)) := by
  obtain ⟨g, hg, hgs⟩ := STOC2027BoolCSP.Approximation.Raw.sampler_polytime
  have h1 : ComputableInPolyTime
      (fun w => HypergraphUnreliability.FPRAS.bridgeCountCode (leadTrue w) ++ w)
      (Function.Embedding.refl (List Bool)) (Function.Embedding.refl (List Bool)) := by
    have hF : ComputableTidilyInPolyTime (fun w => frame ((leadTrue w).bits.reverse)) encBits encBits :=
      (bitsFrame encBits).comp (bitsReverse.comp (natBits.comp (unary_to_binary.comp leadTrue_pt)))
    have h := bitsAppend hF id'
    have heq : (fun w => HypergraphUnreliability.FPRAS.bridgeCountCode (leadTrue w) ++ w) =
        (fun w => frame ((leadTrue w).bits.reverse) ++ w) := by
      funext w; rfl
    rw [heq]
    exact ComputableInPolyTime.of_tidy h
  have h3 : ComputableInPolyTime (fun x => ratCode (g (coinsOf x)))
      (Function.Embedding.refl (List Bool)) (Function.Embedding.refl (List Bool)) := by
    have hc : ComputableTidilyInPolyTime coinsOf encBits encBits := by
      unfold coinsOf
      exact bitsReverse.comp (bitsDrop' id' (by fun_prop))
    exact ComputableInPolyTime.of_tidy (ratCode_pt.comp (hg.tidy.comp hc))
  obtain ⟨M, p, hM⟩ := HypergraphUnreliability.FPRAS.coin_bridge leadTrue
    (fun x => ratCode (g (coinsOf x))) h1 h3
  refine ⟨toCoin M, p.comp (2 * Polynomial.X + 1), fun b hb s => ?_⟩
  have hlen : (List.ofFn s).length = leadTrue (unaryCode b) := by
    rw [List.length_ofFn, leadTrue_unaryCode]
  have hrun := hM (unaryCode b) (List.ofFn s) hlen.ge
  rw [List.take_of_length_le hlen.le, coinsOf_bridge, hgs b hb s] at hrun
  refine haltsWithin_mono (toCoin_haltsWithin M hrun) ?_
  rw [Polynomial.eval_comp, leadTrue_unaryCode]
  apply eval_mono p
  simp [unaryCode]
  omega
