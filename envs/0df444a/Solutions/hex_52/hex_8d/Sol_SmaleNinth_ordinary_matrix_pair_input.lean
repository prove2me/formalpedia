-- Prove2me | solution 1 for SmaleNinth.ordinary_matrix_pair_input
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T22:17:28.222851+00:00
-- url     : https://prove2.me/submissions/242abb8b-cb9c-4b28-bdb3-2189c70a300c

-- The header and forward-copy arrangement follows OpenAI's PublicInput.lean (Apache-2.0).
import Definitions.hex_6a.hex_d9.Def_OAILP_Recovery_PairBuilderLayout
import Definitions.hex_6a.hex_c1.Def_OAILP_RAM_CallableScopedAccess
import Definitions.hex_ce.hex_4d.Def_OAILP_RAM_CallableOddLeaf
import Definitions.hex_c8.hex_77.Def_OAILP_RAM_FrameHeaders
import Definitions.hex_1d.hex_5b.Def_OAILP_Recovery_PublicInput
import Theorems.hex_65.hex_51.Thm_OAI_Optimization_LinearProgramming_PrimalDual_copyWindow_correct
import Definitions.hex_66.hex_45.Def_OAILP_Geometry_GramEncoding
import Definitions.hex_ac.hex_b1.Def_OAILP_Geometry_UniformTable
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

open Matrix Polynomial OAI.Optimization.LinearProgramming
open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.RAM.Callable
open OAI.Optimization.LinearProgramming.RAM.Tape OAI.Optimization.LinearProgramming.RAM.Call
open OAI.Optimization.LinearProgramming.Geometry OAI.Optimization.LinearProgramming.Recovery

private def setupHeaders : HeaderPlan 206 :=
  let h : AddressTerm 206 := .reg 200
  let n : AddressTerm 206 := .reg 201
  [(200,.reg 0),(201,.reg 1),(2,h*n),(202,(.val 256)+(.reg 2)),(203,(.reg 202)+(.reg 2)),
    (204,(.reg 203)+n*n),(205,.val 0),(0,.val 0),(1,.reg 202),(3,.val 0)]

private def initialIndex (h n : ℕ) (i : Fin 206) : ℕ := ([h,n][i.val]?).getD 0

private theorem inputWord {K : Type} [Zero K] {h n : ℕ} (M : Matrix (Fin h) (Fin n) K)
    (i : Fin h) (j : Fin n) : ((encodedGramInput M)[i.val*n+j.val]?).getD 0 = M i j := by
  let q := finProdFinEquiv (i,j)
  have value : q.val = i.val*n+j.val := by change j.val+n*i.val = _; ring
  unfold encodedGramInput
  rw [← value, List.getElem?_ofFn, dite_eq_left q.isLt]
  change M (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 = _
  simp only [q, Equiv.symm_apply_apply]

private theorem sameSafety {K : Type*} (P : K → Prop) : Tape.Good P = Memory.AllData P := by
  funext s
  exact propext ⟨fun h i => h i, fun h i => h i⟩

theorem solution {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ∃ (f : Fragment) (clock : Polynomial ℕ), f.FixedAccess ∧
      ∀ (h n : ℕ) (M : Matrix (Fin h) (Fin n) K) (native : Memory K),
      ∃ (t : Memory K) (layout : PairBuilder.Layout h n),
        f.Run (fun _ : K => True) (Odd.memory native (start [h,n] (encodedGramInput M)).memory)
          (clock.eval (h+n)) (Odd.memory native t) ∧
        PairBuilder.InputRegs layout t ∧ uniformRect h n layout.src t = M ∧ layout.previous = 0 ∧
        layout.src = 256+h*n ∧ layout.out = 256+h*n+h*n ∧ layout.scratch = 256+h*n+h*n+n*n := by
  let block := Block.seq (HeaderPlan.code 220 setupHeaders) (PrimalDual.copyWindow false)
  let clock : Polynomial ℕ := 4*(setupHeaders.budget + 7*X^2+1)
  refine ⟨Odd.leaf block, clock, ?_, ?_⟩
  · unfold Odd.leaf
    infer_instance
  intro h n M native
  let P := fun _ : K => True
  let s := (start [h,n] (encodedGramInput M)).memory
  let src := 256+h*n
  let dst := src+h*n
  let scratch := dst+n*n
  let layout : PairBuilder.Layout h n := ⟨src,dst,scratch,0,by dsimp [src]; omega,le_rfl,le_rfl⟩
  have values : let env := setupHeaders.output (initialIndex h n)
      env 0 = 0 ∧ env 1 = src ∧ env 2 = h*n ∧ env 3 = 0 ∧ env 200 = h ∧ env 201 = n ∧
      env 202 = src ∧ env 203 = dst ∧ env 204 = scratch ∧ env 205 = 0 :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨p0,p1,p2,p3,p200,p201,p202,p203,p204,p205⟩ := values
  obtain ⟨u, k, header, time, ud, ui⟩ := setupHeaders.correct 220 (by decide) s (initialIndex h n)
    (fun _ => rfl) (P := P) (fun _ => True.intro)
  have safeHeader : Block.Eval (Memory.AllData P) (HeaderPlan.code 220 setupHeaders) s k u := by
    rwa [sameSafety] at header
  obtain ⟨v, copied, data, _, registers⟩ := PrimalDual.copyWindow_correct false (h*n) 0 src u safeHeader.safe_end
    ((ui 0).trans p0) ((ui 1).trans p1) ((ui 2).trans p2) ((ui 3).trans p3) (Or.inl (by simp [src])) (by simp [src])
  have matrix : uniformRect h n src v = M := by
    ext i j
    have valid : i.val*n+j.val < h*n := rectOffset_lt i j
    change v.data (src+i.val*n+j.val) = M i j
    rw [show src+i.val*n+j.val = src+(i.val*n+j.val) by omega]
    have value := data (i.val*n+j.val) valid
    rw [ud, Nat.zero_add] at value
    exact value.trans (inputWord M i j)
  have inputs : PairBuilder.InputRegs layout v :=
    ⟨(registers 200 (by decide)).trans ((ui 200).trans p200),
      (registers 201 (by decide)).trans ((ui 201).trans p201),
      (registers 202 (by decide)).trans ((ui 202).trans p202),
      (registers 203 (by decide)).trans ((ui 203).trans p203),
      (registers 204 (by decide)).trans ((ui 204).trans p204),
      (registers 205 (by decide)).trans ((ui 205).trans p205)⟩
  have envBound (i : Fin 206) : initialIndex h n i ≤ h+n := by
    by_cases h0 : i.val = 0
    · simp [initialIndex, h0]
    by_cases h1 : i.val = 1
    · simp [initialIndex, h1]
    have hi : [h,n].length ≤ i.val := by simp; omega
    simp [initialIndex, List.getElem?_eq_none hi]
  have headTime := time.trans (setupHeaders.cost_le (initialIndex h n) (h+n) envBound)
  have size : h*n ≤ (h+n)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have copyTime : h*n*(5+2)+1 ≤ 7*(h+n)^2+1 := by
    rw [show 5+2=7 by decide, Nat.mul_comm (h*n) 7]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 7 size) 1
  have total : 4*(k+(h*n*(5+2)+1)) ≤ clock.eval (h+n) := by
    simp only [clock,eval_add,eval_mul,eval_pow,eval_X,eval_ofNat,eval_one,Nat.add_assoc]
    exact Nat.mul_le_mul_left 4 (Nat.add_le_add headTime copyTime)
  exact ⟨v, layout, (Odd.leaf_run P native (fun _ => True.intro) (safeHeader.seq copied)).mono total,
    inputs, matrix, rfl, rfl, rfl, rfl⟩


