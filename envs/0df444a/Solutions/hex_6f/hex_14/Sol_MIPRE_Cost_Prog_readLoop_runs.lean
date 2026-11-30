-- Prove2me | solution 1 for MIPRE.Cost.Prog.readLoop_runs
-- status  : ACCEPTED   (prove)
-- author  : @thomasvidick
-- created : 2026-10-15T20:09:25.931164+00:00
-- url     : https://prove2.me/submissions/eec076e8-52e3-41b0-847d-04f816f13836

/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Foundations/Halting/Compressor.lean (solution of MIPRE.Cost.Prog.readLoop_runs);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Computability.Halting
import Mathlib.Computability.Partrec
import Mathlib.Computability.PartrecBasis
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RE
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_c8.hex_b3.Def_MIPRE_Foundations_CL_Basic
import Definitions.hex_c9.hex_2f.Def_MIPRE_Foundations_CL_Closure
import Definitions.hex_07.hex_8f.Def_MIPRE_Foundations_Cost_Basic
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_3c.hex_5c.Def_MIPRE_Foundations_Cost_Encoding
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_58.hex_e3.Def_MIPRE_Foundations_CL_Sampler
import Definitions.hex_bd.hex_92.Def_MIPRE_Foundations_ValueApprox_RawInt
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_11.hex_6e.Def_MIPRE_Foundations_ValueApprox
import Definitions.hex_f3.hex_eb.Def_MIPRE_Foundations_ValueApprox_Cayley
import Definitions.hex_8e.hex_81.Def_MIPRE_Foundations_ValueApprox_Projective
import Definitions.hex_42.hex_a2.Def_MIPRE_Foundations_ValueApprox_Gaussian
import Definitions.hex_db.hex_b0.Def_MIPRE_Foundations_ValueApprox_Norms
import Definitions.hex_a5.hex_27.Def_MIPRE_Foundations_ValueApprox_Dense
import Definitions.hex_2c.hex_96.Def_MIPRE_Foundations_ValueApprox_Strategy
import Definitions.hex_17.hex_e9.Def_MIPRE_Foundations_GameTransport
import Definitions.hex_e1.hex_3c.Def_MIPRE_HaltingGameValue
import Definitions.hex_a8.hex_f0.Def_MIPRE_Foundations_GameDescription
import Definitions.hex_6e.hex_c5.Def_MIPRE_Foundations_ValueApprox_RawStrategy
import Definitions.hex_52.hex_ca.Def_MIPRE_Foundations_ValueApprox_RawSemantics
import Definitions.hex_d9.hex_4b.Def_MIPRE_Foundations_ValueApprox_RawComplete
import Definitions.hex_6e.hex_e8.Def_MIPRE_Foundations_ValueApprox_RawPrimrec
import Definitions.hex_92.hex_c4.Def_MIPRE_Foundations_ValueApprox_RE
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_de.hex_62.Def_MIPRE_Foundations_Cost_Toolkit
import Definitions.hex_e2.hex_30.Def_MIPRE_Foundations_Cost_Toolkit_B
import Definitions.hex_4c.hex_18.Def_MIPRE_Foundations_Cost_Machine
import Definitions.hex_6c.hex_63.Def_MIPRE_Foundations_Cost_Machine_B
import Definitions.hex_c8.hex_6e.Def_MIPRE_Foundations_Cost_Loops
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_b8.hex_3f.Def_MIPRE_Foundations_Cost_Codable
import Definitions.hex_c0.hex_90.Def_MIPRE_Foundations_Cost_Codable_B
import Definitions.hex_92.hex_62.Def_MIPRE_Foundations_Cost_MachineData
import Definitions.hex_54.hex_96.Def_MIPRE_Foundations_Cost_MachineData_B
import Definitions.hex_e3.hex_d4.Def_MIPRE_Foundations_Cost_Interpreter
import Definitions.hex_19.hex_05.Def_MIPRE_Foundations_Cost_Interpreter_B
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_34.hex_54.Def_MIPRE_Foundations_Cost_MachineBound
import Definitions.hex_2a.hex_fd.Def_MIPRE_Foundations_Cost_MachineBound_B
import Definitions.hex_b6.hex_7e.Def_MIPRE_Foundations_Cost_Universal
import Definitions.hex_65.hex_89.Def_MIPRE_Foundations_Cost_Universal_B
import Definitions.hex_a9.hex_d0.Def_MIPRE_Foundations_Cost_Kleene
import Definitions.hex_03.hex_d1.Def_MIPRE_Foundations_Cost_Kleene_B
import Definitions.hex_12.hex_52.Def_MIPRE_Foundations_Cost_FromPartrec
import Definitions.hex_4a.hex_af.Def_MIPRE_Foundations_Cost_FromPartrec_B
import Definitions.hex_e9.hex_c9.Def_MIPRE_Foundations_Cost_Partrec
import Definitions.hex_46.hex_3e.Def_MIPRE_Foundations_Cost_Partrec_B
import Definitions.hex_f6.hex_12.Def_MIPRE_Foundations_Cost_Semidecide
import Definitions.hex_8d.hex_7c.Def_MIPRE_Foundations_ClassMIPStarComputable
import Definitions.hex_b8.hex_1a.Def_MIPRE_Foundations_GameDouble
import Definitions.hex_1f.hex_25.Def_MIPRE_Foundations_Verifier
import Definitions.hex_20.hex_08.Def_MIPRE_Foundations_GapCompression
import Definitions.hex_2d.hex_c8.Def_MIPRE_Foundations_VerifierValue
import Definitions.hex_74.hex_ed.Def_MIPRE_Foundations_Halting_Freeze
import Definitions.hex_ac.hex_3b.Def_MIPRE_Foundations_Halting_Classes
import Definitions.hex_ed.hex_3c.Def_MIPRE_Foundations_Halting_Descriptions
import Definitions.hex_87.hex_02.Def_MIPRE_Foundations_Cost_Numeric
import Definitions.hex_c1.hex_87.Def_MIPRE_Foundations_Cost_Numeric_B
import Definitions.hex_7c.hex_54.Def_MIPRE_Foundations_Halting_Lists
import Definitions.hex_0f.hex_bc.Def_MIPRE_Foundations_Cost_Growth
import Definitions.hex_a1.hex_f9.Def_MIPRE_Foundations_Halting_Arith
import Definitions.hex_72.hex_40.Def_MIPRE_Foundations_Halting_Wrapper
import Definitions.hex_99.hex_d6.Def_MIPRE_Foundations_Halting_Enumerate
import Definitions.hex_84.hex_6c.Def_MIPRE_Foundations_Cost_BoundedEval
import Definitions.hex_d2.hex_ed.Def_MIPRE_Foundations_Halting_Tabulate
import Definitions.hex_26.hex_5a.Def_MIPRE_Foundations_Cost_BitQuery
import Definitions.hex_bb.hex_f0.Def_MIPRE_Foundations_Cost_Succinct
import Definitions.hex_3a.hex_08.Def_MIPRE_Foundations_Cost_Clocked
import Definitions.hex_f8.hex_90.Def_MIPRE_Foundations_Cost_Threshold
import Definitions.hex_c5.hex_03.Def_MIPRE_Foundations_Compression
import Definitions.hex_2a.hex_a3.Def_MIPRE_Foundations_Halting_PolyBounded
import Definitions.hex_ce.hex_78.Def_MIPRE_Foundations_Halting_CostBudget
import Definitions.hex_b6.hex_03.Def_MIPRE_Foundations_Halting_Instantiation
import Definitions.hex_80.hex_33.Def_MIPRE_Foundations_Halting_Serial
import Definitions.hex_13.hex_e8.Def_MIPRE_Foundations_Halting_Semidecider
import Definitions.hex_33.hex_7c.Def_MIPRE_Foundations_Halting_WrapperCost
import Definitions.hex_e5.hex_2b.Def_MIPRE_Foundations_Halting_Strings
import Definitions.hex_f8.hex_66.Def_MIPRE_Foundations_Halting_Reduction
import Definitions.hex_eb.hex_2d.Def_MIPRE_Foundations_Halting_Compressor
import Theorems.hex_10.hex_75.Thm_MIPRE_Cost_Prog_readBody_bit

/-! Helper declarations, pasted verbatim from the source modules with their
namespace and `open` context, each used only by proofs, interleaved with the
attribute commands of those modules at their source positions. -/
namespace MIPRE.Cost.Prog
open Polynomial
open Data
theorem incProg_wellScoped : incProg.WellScoped 1 := by
  simp [incProg, WellScoped, incBody, revOntoProg, revOntoBody]
end MIPRE.Cost.Prog

namespace MIPRE.Cost.Prog
open Cost
open Data
theorem readBody_wellScoped {univ : Prog} (hU : univ.WellScoped 1) :
    (readBody univ).WellScoped 1 := by
  refine ⟨by decide, trivial, by decide, trivial, ⟨by simp [WellScoped], by simp [WellScoped]⟩, ?_⟩
  refine ⟨callVar_wellScoped (by decide) hU, ?_⟩
  refine ⟨by decide, ⟨callVar_wellScoped (by decide) incProg_wellScoped, by simp [WellScoped]⟩, ?_⟩
  refine ⟨by decide, ⟨callVar_wellScoped (by decide) incProg_wellScoped, by simp [WellScoped]⟩,
    by simp [WellScoped]⟩
end MIPRE.Cost.Prog

namespace MIPRE.Cost.Prog
open Cost
open Data
variable {univ : Prog} (cD : Data)
theorem readBody_pre (hU : univ.WellScoped 1) {iD acc ans : Data} {t : ℕ}
    (h : univ.Runs (.cons cD iD) ans t) {r : Data} {t' : ℕ}
    (hc : Eval (readEnv cD iD acc ans) readTail r t') :
    Eval [.cons cD (.cons iD acc)] (readBody univ) r
      (t' + t + 2 * cD.size + 2 * iD.size + 10) := by
  have e := Eval.elim_cons (env := [Data.cons cD (.cons iD acc)]) (i := 0) (n := .nil)
    (a := cD) (b := .cons iD acc) (by simp)
    (Eval.elim_cons (i := 1) (n := .nil) (a := iD) (b := acc) (by simp)
      (Eval.let_ (Eval.cons (Eval.var_of_get (i := 2) (v := cD) (by simp))
          (Eval.var_of_get (i := 0) (v := iD) (by simp)))
        (Eval.let_ (callVar_eval hU (i := 0) (v := .cons cD iD) (by simp) h) hc)))
  refine e.cast_cost ?_
  simp only [Data.size_cons]
  omega
end MIPRE.Cost.Prog

namespace MIPRE.Cost.Prog
open Cost
open Data
variable {univ : Prog} (cD : Data)
/-- The body on the marker: stop with the accumulator. -/
theorem readBody_stop (hU : univ.WellScoped 1) {iD acc : Data} {t : ℕ} (h : univ.Runs (.cons cD iD) (Data.ofNat 2) t) :
    Eval [.cons cD (.cons iD acc)] (readBody univ) (.cons .nil acc)
      (t + 2 * cD.size + 2 * iD.size + acc.size + 15) :=
  (readBody_pre cD hU h (Eval.elim_cons (i := 0) (a := .nil) (b := Data.ofNat 1)
      (by simp [readEnv, Data.ofNat])
    (Eval.elim_cons (i := 1) (a := .nil) (b := .nil) (by simp [readEnv, Data.ofNat])
      (Eval.cons (Eval.nil _) (Eval.var_of_get (i := 7) (v := acc) (by simp [readEnv])))))).cast_cost
    (by omega)
end MIPRE.Cost.Prog

/-! The uploaded declaration as `solution` (a root name declared inside the source's
namespace, so that names resolve as they do in the source). -/
namespace MIPRE.Cost.Prog
open Cost
open Data
theorem _root_.solution (U : UniversalMachine) {c : Prog} {n : ℕ} {x : BitStr}
    (hsd : IsSuccinctDesc c n x) (env : Env) :
    ∃ t ≤ (x.length + 1) * (readIter U (esize c) n x.length + 1),
      Eval (readState (encode c) x 0 :: env) (.loop (readBody U.univ)) (encode x.reverse) t := by
  -- the bit queries, through the universal machine, within the iteration budget
  have hquery : ∀ i, i ≤ x.length → ∃ t ≤ U.bound.eval (esize c + (4 * Nat.size x.length + 1) +
      (n + 1) * (Nat.size x.length + 1) ^ 2),
      U.univ.Runs (.cons (encode c) (encode i)) (bitQueryAnswer x i) t := by
    intro i hi
    obtain ⟨t, ht, hrun⟩ := hsd.2.2 i
    obtain ⟨t', ht', hrun'⟩ := U.time_le c _ _ t hrun
    refine ⟨t', ht'.trans (polynomial_eval_mono U.bound ?_), hrun'⟩
    have h1 : (encode i : Data).size ≤ 4 * Nat.size i + 1 := esize_nat_le i
    have h2 : Nat.size i ≤ Nat.size x.length := Nat.size_le_size hi
    have h3 : (n + 1) * (Nat.size i + 1) ^ 2 ≤ (n + 1) * (Nat.size x.length + 1) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    omega
  have hacc : ∀ i, (encode (x.take i).reverse : Data).size ≤ 4 * x.length + 1 := fun i =>
    (esize_bitStr_le _).trans (by simp only [List.length_reverse, List.length_take]; omega)
  suffices key : ∀ s, (∃ i, i ≤ x.length ∧ s = readState (encode c) x i) →
      ∃ r t, t ≤ (x.length - Data.natOf s.right.left + 1) * (readIter U (esize c) n x.length + 1) ∧
        r = encode x.reverse ∧ Eval (s :: env) (.loop (readBody U.univ)) r t by
    obtain ⟨r, t, ht, rfl, hrun⟩ := key (readState (encode c) x 0) ⟨0, by omega, rfl⟩
    refine ⟨t, ?_, hrun⟩
    simpa [readState, Data.right, Data.left] using ht
  refine Eval.loop_of_invariant (readBody_wellScoped U.closed) env
    (fun s => ∃ i, i ≤ x.length ∧ s = readState (encode c) x i)
    (fun s => x.length - Data.natOf s.right.left)
    (fun r => r = encode x.reverse) (readIter U (esize c) n x.length) ?_
  rintro s ⟨i, hi, rfl⟩
  obtain ⟨t, ht, hrun⟩ := hquery i hi
  have hiD : (encode i : Data).size ≤ 4 * Nat.size x.length + 1 :=
    (esize_nat_le i).trans (by have := Nat.size_le_size hi; omega)
  rcases Nat.lt_or_ge i x.length with hlt | hge
  · -- a bit: continue
    right
    have hans : bitQueryAnswer x i = encode (x.get ⟨i, hlt⟩) := by simp [bitQueryAnswer, hlt]
    rw [hans] at hrun
    obtain ⟨t', ht', hrun'⟩ := readBody_bit (encode c) U.closed (acc := encode (x.take i).reverse)
      rfl (x.get ⟨i, hlt⟩) hrun
    have hst : (encode (x.take (i + 1)).reverse : Data) =
        .cons (encode (x.get ⟨i, hlt⟩)) (encode (x.take i).reverse) := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.reverse_append,
        List.reverse_singleton, List.singleton_append, encode_bitStr_cons]
      rfl
    refine ⟨.nil, .nil, readState (encode c) x (i + 1), t', ?_, ?_, ⟨i + 1, hlt, rfl⟩, ?_⟩
    · refine ht'.trans ?_
      unfold readIter
      have h1 : esize i ≤ 4 * Nat.size i + 1 := esize_nat_le i
      have h2 : Nat.size i ≤ Nat.size x.length := Nat.size_le_size hi
      have h3 : (Nat.size i + 2) * (8 * esize i + 8 * Nat.size i + 60) ≤
          (Nat.size x.length + 2) * (8 * (4 * Nat.size x.length + 1) + 8 * Nat.size x.length + 60) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h4 := hacc i
      have h5 : (encode c : Data).size = esize c := rfl
      omega
    · unfold readState; rw [hst]; exact hrun'
    · simp only [readState, Data.right, Data.left, Data.natOf_encode]
      omega
  · -- the marker: stop
    left
    have hans : bitQueryAnswer x i = Data.ofNat 2 := by simp [bitQueryAnswer, not_lt.2 hge]
    rw [hans] at hrun
    refine ⟨_, _, ?_, readBody_stop (encode c) U.closed hrun, ?_⟩
    · unfold readIter
      have h4 := hacc i
      have h5 : (encode c : Data).size = esize c := rfl
      have h6 : 0 ≤ (Nat.size x.length + 2) *
        (8 * (4 * Nat.size x.length + 1) + 8 * Nat.size x.length + 60) := Nat.zero_le _
      omega
    · have : i = x.length := le_antisymm hi hge
      subst this
      simp
end MIPRE.Cost.Prog
