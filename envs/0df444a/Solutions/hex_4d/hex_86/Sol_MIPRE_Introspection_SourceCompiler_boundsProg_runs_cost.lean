-- Prove2me | solution 1 for MIPRE.Introspection.SourceCompiler.boundsProg_runs_cost
-- status  : ACCEPTED   (prove)
-- author  : @thomasvidick
-- created : 2026-10-17T04:52:10.062027+00:00
-- url     : https://prove2.me/submissions/1c954450-d3ed-4876-a00a-d97ae7479b60

/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Foundations/Introspection/SourceCompilerParamsCost.lean (solution of MIPRE.Introspection.SourceCompiler.boundsProg_runs_cost);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Matrix.Order
import Mathlib.Computability.Primrec.List
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_c8.hex_b3.Def_MIPRE_Foundations_CL_Basic
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_30.hex_8e.Def_MIPRE_Foundations_SAT_Circuit
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_1e.hex_5a.Def_MIPRE_Foundations_CL_Closure_B
import Definitions.hex_58.hex_e3.Def_MIPRE_Foundations_CL_Sampler
import Definitions.hex_1f.hex_25.Def_MIPRE_Foundations_Verifier
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_a4.hex_df.Def_MIPRE_Foundations_Cost_Fold
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_c1.hex_87.Def_MIPRE_Foundations_Cost_Numeric_B
import Definitions.hex_17.hex_e9.Def_MIPRE_Foundations_GameTransport
import Definitions.hex_b8.hex_1a.Def_MIPRE_Foundations_GameDouble
import Definitions.hex_96.hex_6d.Def_MIPRE_Foundations_GameAdapt
import Definitions.hex_c5.hex_1a.Def_MIPRE_Foundations_CL_Embedding
import Definitions.hex_90.hex_fb.Def_MIPRE_Foundations_CL_Graph
import Definitions.hex_a2.hex_07.Def_MIPRE_Foundations_CL_Detyping
import Definitions.hex_a5.hex_6d.Def_MIPRE_Foundations_CL_DetypingLaw
import Definitions.hex_18.hex_17.Def_MIPRE_Foundations_SampledGame
import Definitions.hex_05.hex_e0.Def_MIPRE_Foundations_CL_DetypingGame
import Definitions.hex_20.hex_08.Def_MIPRE_Foundations_GapCompression
import Definitions.hex_c0.hex_90.Def_MIPRE_Foundations_Cost_Codable_B
import Definitions.hex_ed.hex_3c.Def_MIPRE_Foundations_Halting_Descriptions
import Definitions.hex_a2.hex_39.Def_MIPRE_Foundations_CL_TypedSampler
import Definitions.hex_c1.hex_5a.Def_MIPRE_Foundations_Cost_Binary
import Definitions.hex_90.hex_72.Def_MIPRE_Foundations_SAT_Formula
import Definitions.hex_f5.hex_ea.Def_MIPRE_Foundations_SAT_FmlLib
import Definitions.hex_bd.hex_d3.Def_MIPRE_Foundations_SAT_Flatten
import Definitions.hex_a4.hex_e6.Def_MIPRE_Foundations_Cost_Reader
import Definitions.hex_9f.hex_d1.Def_MIPRE_Foundations_SAT_FmlProg
import Definitions.hex_19.hex_30.Def_MIPRE_Foundations_SAT_ArrayProg
import Definitions.hex_80.hex_ef.Def_MIPRE_Foundations_Cost_BinaryArithmetic
import Definitions.hex_ff.hex_b2.Def_MIPRE_Foundations_Cost_BinaryCompare
import Definitions.hex_7d.hex_88.Def_MIPRE_Foundations_Cost_TreeBits
import Definitions.hex_83.hex_82.Def_MIPRE_Foundations_CL_DetypingProgFinite
import Definitions.hex_aa.hex_18.Def_MIPRE_Foundations_CL_DetypingProgParse
import Definitions.hex_47.hex_48.Def_MIPRE_Foundations_CL_DetypingQueries
import Definitions.hex_66.hex_b7.Def_MIPRE_Foundations_CL_DetypingProgBits
import Definitions.hex_7d.hex_85.Def_MIPRE_Foundations_CL_DetypingProgCall
import Definitions.hex_23.hex_73.Def_MIPRE_Foundations_CL_DetypingProgRoute
import Definitions.hex_6c.hex_63.Def_MIPRE_Foundations_Cost_Machine_B
import Definitions.hex_54.hex_96.Def_MIPRE_Foundations_Cost_MachineData_B
import Definitions.hex_19.hex_05.Def_MIPRE_Foundations_Cost_Interpreter_B
import Definitions.hex_2a.hex_fd.Def_MIPRE_Foundations_Cost_MachineBound_B
import Definitions.hex_e2.hex_30.Def_MIPRE_Foundations_Cost_Toolkit_B
import Definitions.hex_65.hex_89.Def_MIPRE_Foundations_Cost_Universal_B
import Definitions.hex_8f.hex_7f.Def_MIPRE_Foundations_Halting_Lists_B
import Definitions.hex_0f.hex_bc.Def_MIPRE_Foundations_Cost_Growth
import Definitions.hex_a1.hex_f9.Def_MIPRE_Foundations_Halting_Arith
import Definitions.hex_5d.hex_bf.Def_MIPRE_Foundations_Halting_Arith_B
import Definitions.hex_2d.hex_c8.Def_MIPRE_Foundations_VerifierValue
import Definitions.hex_33.hex_a5.Def_MIPRE_Foundations_Pipeline_Budget
import Definitions.hex_26.hex_5a.Def_MIPRE_Foundations_CL_DetypingProgQueries
import Definitions.hex_37.hex_30.Def_MIPRE_Foundations_CL_DetypingProgSampler
import Definitions.hex_fb.hex_40.Def_MIPRE_Foundations_CL_DetypingProgCost
import Definitions.hex_6a.hex_53.Def_MIPRE_Foundations_CL_DetypingDeciderRoute
import Definitions.hex_b9.hex_e1.Def_MIPRE_Foundations_CL_DetypingDeciderProg
import Definitions.hex_6b.hex_a9.Def_MIPRE_Foundations_CL_DetypingClock
import Definitions.hex_2c.hex_01.Def_MIPRE_Foundations_Pipeline_Introspection
import Definitions.hex_2a.hex_a3.Def_MIPRE_Foundations_Halting_PolyBounded
import Definitions.hex_aa.hex_28.Def_MIPRE_Foundations_Introspection_ClockArithmetic
import Definitions.hex_28.hex_a4.Def_MIPRE_Foundations_Introspection_ParserBits
import Definitions.hex_dd.hex_7b.Def_MIPRE_Foundations_Introspection_ParserAnswers
import Definitions.hex_30.hex_bf.Def_MIPRE_Foundations_Introspection_DynamicParserSlice
import Definitions.hex_73.hex_f7.Def_MIPRE_Foundations_Introspection_DynamicParser
import Definitions.hex_e7.hex_9c.Def_MIPRE_Foundations_Introspection_SourceCompilerParams
import Definitions.hex_98.hex_8a.Def_MIPRE_Foundations_Introspection_Clock
import Definitions.hex_01.hex_26.Def_MIPRE_Foundations_Introspection_ClockCost
import Definitions.hex_ff.hex_5a.Def_MIPRE_Foundations_Introspection_ClockSimulation
import Definitions.hex_ff.hex_bc.Def_MIPRE_Foundations_Introspection_ClockCompiler
import Definitions.hex_67.hex_12.Def_MIPRE_Foundations_Introspection_ClockSimulationCost
import Definitions.hex_c4.hex_64.Def_MIPRE_Foundations_Introspection_SourceCompilerParamsCost
import Theorems.hex_0e.hex_a3.Thm_MIPRE_Cost_Prog_mulLoop_runs
import Theorems.hex_d2.hex_82.Thm_MIPRE_Introspection_ClockArithmetic_bothUnary_runs

/-! Helper declarations, pasted verbatim from the source modules with their
namespace and `open` context, each used only by proofs, interleaved with the
attribute commands of those modules at their source positions. -/
namespace MIPRE.Cost.Prog
section
open PolyTimeFun
theorem callWithContext_closed {p : Prog} (hp : p.WellScoped 1)
    (post : PolyTimeFun (Data × Data) Data) : (callWithContext p post).WellScoped 1 := by
  refine ⟨fstProg_wellScoped, hp.mono (by omega) _, ?_⟩
  exact ⟨⟨callVar_wellScoped (by decide) sndProg_wellScoped, by simp [WellScoped]⟩,
    post.closed.mono (by omega) _⟩
end
end MIPRE.Cost.Prog

namespace MIPRE.Cost.Prog
section
open Polynomial
open Data
theorem mulProg_wellScoped : mulProg.WellScoped 1 := by
  simp [mulProg, WellScoped, mulBody, addProg, lenBody]
end
end MIPRE.Cost.Prog

namespace MIPRE.Cost.Prog
section
open Polynomial
open Data
/-- `mulProg` multiplies unary numerals. -/
theorem mulProg_runs (a b : ℕ) :
    ∃ t ≤ (b + 1) * ((a + 1) * (4 * a + 2 * (a * b) + 15) + 4 * a + 4 * (a * b) + 2 * b + 41) +
        2 * b + 10,
      mulProg.Runs (Data.cons (ofNat a) (ofNat b)) (ofNat (a * b)) t := by
  obtain ⟨t, ht, hrun⟩ := mulLoop_runs a b 0 [ofNat b, Data.cons (ofNat a) (ofNat b)] (a * b)
    (by omega)
  have hpre := Eval.cons (Eval.var_of_get (env := [ofNat a, ofNat b, Data.cons (ofNat a) (ofNat b)])
    (i := 1) (v := ofNat b) (by simp)) (Eval.nil [ofNat a, ofNat b, Data.cons (ofNat a) (ofNat b)])
  have hrun' : Eval (Data.cons (ofNat b) Data.nil :: [ofNat a, ofNat b, Data.cons (ofNat a) (ofNat b)])
      (.loop mulBody) (ofNat (a * b)) t := by simpa [ofNat] using hrun
  refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := ofNat a) (b := ofNat b) (by simp)
    (Eval.let_ hpre hrun')⟩
  ((try simp only [MIPRE.Cost.Data.size_cons, MIPRE.Cost.Data.size_nil, MIPRE.Cost.Data.size_ofNat, MIPRE.Cost.encode_bool, MIPRE.Cost.Data.ofBool, MIPRE.Cost.encode_bitStr_nil, Bool.toNat_false, Bool.toNat_true]) <;> omega)
end
end MIPRE.Cost.Prog

namespace MIPRE.Cost.Prog
section
open PolyTimeFun Polynomial
theorem callWithContext_cost {p : Prog} (hp : p.WellScoped 1)
    (post : PolyTimeFun (Data × Data) Data) (a ctx r : Data) (time : ℕ)
    (hr : p.Runs a r time) :
    ∃ t ≤ 2 * a.size + 2 * ctx.size + r.size + time +
        post.timeBound.eval (ctx.size + r.size + 1) + 12,
      (callWithContext p post).Runs (.cons a ctx) (post (ctx, r)) t := by
  obtain ⟨tp, htp, hpRun⟩ := post.computes (ctx, r)
  have ectx := callVar_eval (env := [r, a, Data.cons a ctx]) (i := 2)
    sndProg_wellScoped (by simp) (sndProg_runs a ctx)
  have run := Eval.let_ (fstProg_runs a ctx)
    (Eval.let_ (Eval.append_of_wellScoped hr hp _)
      (Eval.let_ (Eval.cons ectx (Eval.var_of_get (i := 0) (by simp)))
        (Eval.append_of_wellScoped hpRun post.closed _)))
  refine ⟨_, ?_, run⟩
  simp only [esize_prod, esize_data, Data.size_cons, encode_data] at *
  omega
end
end MIPRE.Cost.Prog

namespace MIPRE.Introspection.SourceCompiler
noncomputable section
open Cost Cost.Prog Cost.PolyTimeFun CL.Detyping.Program Polynomial
theorem clampLog_apply (u : Unary) : clampLog u = unary (max 2 u.length) := by
  by_cases h : 2 ≤ u.length
  · simp [clampLog, PolyTimeFun.ite_apply, h, unary_length]
  · simp [clampLog, PolyTimeFun.ite_apply, h, Nat.max_eq_left (by omega : u.length ≤ 2)]
end
end MIPRE.Introspection.SourceCompiler

namespace MIPRE.Introspection.SourceCompiler
noncomputable section
open Cost Cost.Prog Cost.PolyTimeFun CL.Detyping.Program Polynomial
theorem unarySize_apply (u : Unary) : unarySize u = unary u.length.size := by
  simp [unarySize, Nat.size_eq_bits_len]
end
end MIPRE.Introspection.SourceCompiler

namespace MIPRE.Introspection.SourceCompiler
noncomputable section
open Cost Cost.Prog Cost.PolyTimeFun CL.Detyping.Program Polynomial
theorem parameterSeed_apply (c : ℕ) (u : Unary) :
    parameterSeed c u = (unary ((c * max 2 u.length + 1).size - 1), u,
      unary (c * (max 2 u.length - 1).size + 1)) := by
  simp [parameterSeed, unarySize_apply, clampLog_apply, unary, List.tail_replicate]
end
end MIPRE.Introspection.SourceCompiler

namespace MIPRE.Introspection.SourceCompiler
noncomputable section
open Cost Cost.Prog Cost.PolyTimeFun CL.Detyping.Program Polynomial
theorem powerUnaryProg_closed : powerUnaryProg.WellScoped 1 :=
  ⟨expBitsProg_wellScoped, toUnaryProg_wellScoped.mono (by omega) _⟩
end
end MIPRE.Introspection.SourceCompiler

namespace MIPRE.Introspection.SourceCompiler
noncomputable section
open Cost Cost.Prog Cost.PolyTimeFun CL.Detyping.Program Polynomial
theorem readUnary_ofNat (n : ℕ) : readUnary (.ofNat n) = unary n := by
  change unary (rawList (.ofNat n)).length = unary n
  congr 1
  induction n with
  | zero => rfl
  | succ n ih => simpa only [Data.ofNat, rawList, List.length_cons] using congrArg (· + 1) ih
end
end MIPRE.Introspection.SourceCompiler

namespace MIPRE.Introspection.SourceCompiler
noncomputable section
open Cost Cost.Prog Cost.PolyTimeFun CL.Detyping.Program Polynomial
theorem registerSizeProg_apply (m k : ℕ) :
    registerSizeProg (.cons (.ofNat m) (.ofNat k)) = 2 ^ m * k := by
  simp [registerSizeProg, readUnary_ofNat, unary, bitsVal_zeros, bitsVal_bits]
end
end MIPRE.Introspection.SourceCompiler

namespace MIPRE.Introspection.SourceCompiler
noncomputable section
open Cost Cost.Prog Cost.PolyTimeFun CL.Detyping.Program ClockArithmetic
theorem powerUnaryProg_runs_cost (j : ℕ) : ∃ t ≤ powerUnaryCost j,
    powerUnaryProg.Runs (.ofNat j) (.ofNat (2^j)) t := by
  obtain ⟨t,ht,hr⟩ := expBitsProg_runs j
  obtain ⟨s,hs,hsr⟩ := toUnaryProg_runs (2^j)
  refine ⟨_,?_,Eval.let_ hr (Eval.append_of_wellScoped hsr toUnaryProg_wellScoped _)⟩
  change t ≤ exponentBitsCost j at ht
  change s ≤ unaryCost (2^j) at hs
  exact Nat.add_le_add_right (Nat.add_le_add ht hs) 1
end
end MIPRE.Introspection.SourceCompiler

/-! The uploaded declaration as `solution` (a root name declared inside the source's
namespace, so that names resolve as they do in the source). -/
namespace MIPRE.Introspection.SourceCompiler
open Cost Cost.Prog Cost.PolyTimeFun CL.Detyping.Program ClockArithmetic
theorem _root_.solution (c lam n : ℕ) : ∃ time ≤ boundsCost c lam n,
    (boundsProg c).Runs (encode (lam,n)) (encode (registerBits c lam n,originalBound lam n)) time := by
  let j := (c*canonicalLog lam n+1).size-1
  let k := fieldBits c lam n
  let m := registerPower c lam n
  obtain ⟨t₁,ht₁,h₁⟩ := bothUnary_runs lam n
  obtain ⟨t₂,ht₂,h₂⟩ := mulProg_runs lam n
  obtain ⟨t₃,ht₃,h₃⟩ := (parameterSeed c).computes (unary (lam*n))
  have hs : parameterSeed c (unary (lam*n)) = (unary j,unary (lam*n),unary k) := by
    simp only [parameterSeed_apply,length_unary,canonicalLog,fieldBits,j,k]
  rw [hs] at h₃
  simp only [encode_prod,encode_unary] at h₃
  obtain ⟨t₄,ht₄,h₄⟩ := powerUnaryProg_runs_cost j
  obtain ⟨t₅,ht₅,h₅⟩ := callWithContext_cost powerUnaryProg_closed parameterPost _
    (.cons (.ofNat (lam*n)) (.ofNat k)) _ t₄ h₄
  have h₅' : (callWithContext powerUnaryProg parameterPost).Runs
      (.cons (.ofNat j) (.cons (.ofNat (lam*n)) (.ofNat k)))
      (.cons (.ofNat (lam*n)) (.cons (.ofNat m) (.ofNat k))) t₅ := by
    simpa only [parameterPost,ap₂_apply,comp_apply,fst_apply,snd_apply,treeHead_cons,
      treeTail_cons,treePair_apply,m,registerPower,j] using h₅
  obtain ⟨t₆,ht₆,h₆⟩ := expBitsProg_runs (lam*n)
  obtain ⟨t₇,ht₇,h₇⟩ := callWithContext_cost expBitsProg_wellScoped boundsPost _
    (.cons (.ofNat m) (.ofNat k)) _ t₆ h₆
  have h₇' : (callWithContext expBitsProg boundsPost).Runs
      (.cons (.ofNat (lam*n)) (.cons (.ofNat m) (.ofNat k)))
      (encode (registerBits c lam n,originalBound lam n)) t₇ := by
    simpa only [boundsPost,ap₂_apply,comp_apply,fst_apply,snd_apply,encoded_apply,
      treePair_apply,registerSizeProg_apply,registerBits,originalBound,encode_prod,m,k] using h₇
  refine ⟨_,?_,Eval.let_ h₁ (Eval.append_of_wellScoped (Eval.let_ h₂
    (Eval.append_of_wellScoped (Eval.let_ h₃ (Eval.append_of_wellScoped
      (Eval.let_ h₅' (Eval.append_of_wellScoped h₇'
        (callWithContext_closed expBitsProg_wellScoped boundsPost) _))
      ⟨callWithContext_closed powerUnaryProg_closed parameterPost,
        (callWithContext_closed expBitsProg_wellScoped boundsPost).mono (by omega) _⟩ _))
      ⟨(parameterSeed c).closed,
        (callWithContext_closed powerUnaryProg_closed parameterPost).mono (by omega) _,
        (callWithContext_closed expBitsProg_wellScoped boundsPost).mono (by omega) _⟩ _))
    ⟨mulProg_wellScoped,(parameterSeed c).closed.mono (by omega) _,
      (callWithContext_closed powerUnaryProg_closed parameterPost).mono (by omega) _,
      (callWithContext_closed expBitsProg_wellScoped boundsPost).mono (by omega) _⟩ _)⟩
  change t₂ ≤ mulCost lam n at ht₂
  change t₆ ≤ exponentBitsCost (lam*n) at ht₆
  simp only [esize_unary] at ht₃
  dsimp only [boundsCost,contextCost]
  change _ ≤ _ + _ + _ +
    (2*(Data.ofNat j).size + 2*(Data.cons (.ofNat (lam*n)) (.ofNat k)).size +
      (Data.ofNat m).size + powerUnaryCost j +
      parameterPost.timeBound.eval ((Data.cons (.ofNat (lam*n)) (.ofNat k)).size+(Data.ofNat m).size+1)+12) +
    (2*(Data.ofNat (lam*n)).size + 2*(Data.cons (.ofNat m) (.ofNat k)).size +
      (encode (2^(lam*n))).size + exponentBitsCost (lam*n) +
      boundsPost.timeBound.eval ((Data.cons (.ofNat m) (.ofNat k)).size+(encode (2^(lam*n))).size+1)+12) + 4
  have hm : 2^j = m := rfl
  rw [hm] at ht₅
  omega
end MIPRE.Introspection.SourceCompiler
