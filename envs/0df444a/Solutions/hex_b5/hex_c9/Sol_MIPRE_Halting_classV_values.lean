-- Prove2me | solution 1 for MIPRE.Halting.classV_values
-- status  : ACCEPTED   (prove)
-- author  : @thomasvidick
-- created : 2026-10-15T22:04:45.636182+00:00
-- url     : https://prove2.me/submissions/c9bdfcc1-4f87-459f-9886-d658eb92fec2

/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Foundations/Halting/Paper/ClassMain.lean (solution of MIPRE.Halting.classV_values);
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
import Mathlib.Data.Nat.Log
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
import Definitions.hex_cd.hex_25.Def_MIPRE_Foundations_ClassMIPStar
import Definitions.hex_84.hex_6c.Def_MIPRE_Foundations_Cost_BoundedEval
import Definitions.hex_d2.hex_ed.Def_MIPRE_Foundations_Halting_Tabulate
import Definitions.hex_8e.hex_b3.Def_MIPRE_Foundations_ClassMIPStarTab
import Definitions.hex_26.hex_5a.Def_MIPRE_Foundations_Cost_BitQuery
import Definitions.hex_bb.hex_f0.Def_MIPRE_Foundations_Cost_Succinct
import Definitions.hex_3a.hex_08.Def_MIPRE_Foundations_Cost_Clocked
import Definitions.hex_f8.hex_90.Def_MIPRE_Foundations_Cost_Threshold
import Definitions.hex_c5.hex_03.Def_MIPRE_Foundations_Compression
import Definitions.hex_a4.hex_df.Def_MIPRE_Foundations_Cost_Fold
import Definitions.hex_c1.hex_5a.Def_MIPRE_Foundations_Cost_Binary
import Definitions.hex_a4.hex_e6.Def_MIPRE_Foundations_Cost_Reader
import Definitions.hex_80.hex_ef.Def_MIPRE_Foundations_Cost_BinaryArithmetic
import Definitions.hex_ff.hex_b2.Def_MIPRE_Foundations_Cost_BinaryCompare
import Definitions.hex_58.hex_0b.Def_MIPRE_Foundations_Cost_ManyOne
import Definitions.hex_4c.hex_88.Def_MIPRE_Foundations_Cost_SizeProgram
import Definitions.hex_2a.hex_a3.Def_MIPRE_Foundations_Halting_PolyBounded
import Definitions.hex_1d.hex_a9.Def_MIPRE_Foundations_Halting_LambdaBound
import Definitions.hex_09.hex_53.Def_MIPRE_Foundations_Halting_Absorb
import Definitions.hex_ce.hex_78.Def_MIPRE_Foundations_Halting_CostBudget
import Definitions.hex_b6.hex_03.Def_MIPRE_Foundations_Halting_Instantiation
import Definitions.hex_80.hex_33.Def_MIPRE_Foundations_Halting_Serial
import Definitions.hex_13.hex_e8.Def_MIPRE_Foundations_Halting_Semidecider
import Definitions.hex_33.hex_7c.Def_MIPRE_Foundations_Halting_WrapperCost
import Definitions.hex_e5.hex_2b.Def_MIPRE_Foundations_Halting_Strings
import Definitions.hex_f8.hex_66.Def_MIPRE_Foundations_Halting_Reduction
import Definitions.hex_eb.hex_2d.Def_MIPRE_Foundations_Halting_Compressor
import Definitions.hex_54.hex_aa.Def_MIPRE_Foundations_Halting_Paper_TabulateL
import Definitions.hex_99.hex_e9.Def_MIPRE_Foundations_Halting_Paper_Decider
import Definitions.hex_0c.hex_69.Def_MIPRE_Foundations_Halting_Paper_Size
import Definitions.hex_dd.hex_d2.Def_MIPRE_Foundations_Halting_Paper_Cost
import Definitions.hex_e4.hex_fe.Def_MIPRE_Foundations_Halting_Paper_Induction
import Definitions.hex_b4.hex_43.Def_MIPRE_Foundations_Halting_Paper_Stages
import Definitions.hex_d0.hex_b4.Def_MIPRE_Foundations_Halting_Paper_Build
import Definitions.hex_97.hex_89.Def_MIPRE_Foundations_Halting_Paper_Main
import Definitions.hex_ac.hex_74.Def_MIPRE_Foundations_Halting_Paper_ClassVerifier
import Definitions.hex_d7.hex_9c.Def_MIPRE_Foundations_Halting_Paper_ClassMain
import Theorems.hex_42.hex_61.Thm_MIPRE_Halting_accepts_iff
import Theorems.hex_65.hex_6a.Thm_MIPRE_Halting_classV_value
import Theorems.hex_11.hex_59.Thm_MIPRE_Halting_hasPerfectPCC_of_halts
import Theorems.hex_a7.hex_cc.Thm_MIPRE_Halting_valStar_le_of_not_halts

/-! Helper declarations, pasted verbatim from the source modules with their
namespace and `open` context, each used only by proofs, interleaved with the
attribute commands of those modules at their source positions. -/
namespace MIPRE
open Matrix Kronecker
open scoped ComplexOrder
variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
/-- The quantum value is at most one. -/
theorem quantumValue_le_one (G : Game X Y A B) : quantumValue G ≤ 1 :=
  Real.iSup_le (fun S => S.value_le_one) zero_le_one
end MIPRE

namespace MIPRE.Cost
open Polynomial
theorem evalWithin_isSome_iff (c : Prog) (v : Data) (k : ℕ) :
    (evalWithin c v k).isSome = true ↔ ∃ r t, t ≤ k ∧ c.Runs v r t := by
  unfold evalWithin
  split <;> simp_all
end MIPRE.Cost

namespace MIPRE.Game
open Matrix Kronecker
open scoped ComplexOrder
variable {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A]
/-- The one computation the doubling needs, in a form independent of what kind of strategy is
being summed: the four-fold sum over the doubled alphabets collapses to the original one, the
three blocks other than `(false, ·), (true, ·)` contributing zero. -/
theorem sum_doubled (G : Game X X A A) (f : (Bool × X) → (Bool × X) → A → A → ℝ) :
    (∑ p, ∑ q, ∑ a, ∑ b,
        G.doubled.μ p q * (if G.doubled.D p q a b then 1 else 0) * f p q a b)
      = ∑ x, ∑ y, ∑ a, ∑ b,
          G.μ x y * (if G.D x y a b then 1 else 0) * f (false, x) (true, y) a b := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, doubled_μ, doubled_D]
  simp
end MIPRE.Game

namespace MIPRE.TensorProductStrategy
open Matrix Kronecker
open scoped ComplexOrder
variable {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A]
theorem value_undouble {G : Game X X A A} (S : TensorProductStrategy G.doubled.toGame) :
    S.undouble.value = S.value := by
  rw [show S.value = ∑ p, ∑ q, ∑ a, ∑ b, G.doubled.μ p q *
      (if G.doubled.D p q a b then 1 else 0) *
      (star S.ψ ⬝ᵥ ((S.PA.M p a ⊗ₖ S.PB.M q b) *ᵥ S.ψ)).re from rfl,
    Game.sum_doubled]
  rfl
end MIPRE.TensorProductStrategy

namespace MIPRE.TensorProductStrategy
open Matrix Kronecker
open scoped ComplexOrder
variable {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A]
theorem value_double {G : Game X X A A} (S : TensorProductStrategy G) :
    S.double.value = S.value := by
  rw [show S.double.value = ∑ p, ∑ q, ∑ a, ∑ b, G.doubled.μ p q *
      (if G.doubled.D p q a b then 1 else 0) *
      (star S.ψ ⬝ᵥ ((S.PA.M p.2 a ⊗ₖ S.PB.M q.2 b) *ᵥ S.ψ)).re from rfl,
    Game.sum_doubled]
  rfl
end MIPRE.TensorProductStrategy

namespace MIPRE
open Matrix Kronecker
open scoped ComplexOrder
variable {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A]
/-- **The doubling preserves the quantum value.** Each direction is one strategy transported
and one `le_ciSup`; `TensorProductStrategy` carries no field mentioning the game, so `relabel`
is a bijection of the two index types of the supremum. -/
theorem quantumValue_doubled (G : Game X X A A) :
    quantumValue G.doubled.toGame = quantumValue G := by
  apply le_antisymm
  · refine Real.iSup_le (fun S => ?_) (quantumValue_nonneg _)
    rw [← S.value_undouble]
    exact le_ciSup (TensorProductStrategy.bddAbove_range_value G) S.undouble
  · refine Real.iSup_le (fun S => ?_) (quantumValue_nonneg _)
    rw [← S.value_double]
    exact le_ciSup (TensorProductStrategy.bddAbove_range_value G.doubled.toGame) S.double
end MIPRE

namespace MIPRE.Verifier
open Cost
variable {ℓ : ℕ} (V : Verifier ℓ)
/-- **The doubled game has the value it doubles**, with no synchronicity hypothesis. -/
theorem quantumValue_doubledGame (n T : ℕ) :
    quantumValue (V.doubledGame n T).toGame = V.valStar n T :=
  quantumValue_doubled (V.game n T)
end MIPRE.Verifier

namespace MIPRE.Verifier
open Cost
variable {ℓ : ℕ} (V : Verifier ℓ)
/-- A perfect PCC strategy gives quantum value `1`. -/
theorem valStar_eq_one_of_hasPerfectPCC {n T : ℕ} (h : V.HasPerfectPCC n T) :
    V.valStar n T = 1 := by
  obtain ⟨S, -, hval⟩ := h
  refine le_antisymm (quantumValue_le_one _) ?_
  have h1 := le_ciSup (TensorProductStrategy.bddAbove_range_value
    (V.doubledGame n T).toGame) S.toTensorProductStrategy
  rw [SyncStrategy.value_toTensorProductStrategy, hval] at h1
  rw [← V.quantumValue_doubledGame n T]
  exact h1
end MIPRE.Verifier

attribute [local gcongr] MIPRE.Cost.polynomial_eval_mono Nat.size_le_size

namespace MIPRE.Halting
open Cost Cost.Prog Cost.Prog.ProgD Polynomial
variable (G : GapCompression) (U : UniversalMachine) (UT : ClockedUniversalMachine)
theorem Lam0_spec (S' M : Prog) (lam : ℕ) (h : Lam0 G U UT S' + 4 * esize M ≤ lam) :
    (Vhalt G U UT S' M lam).IsBounded lam ∧
      ∀ n, 2 ≤ n → G.bound.eval (n + lam) ≤ n ^ lam :=
  (exists_lamBound G U UT S').choose_spec M lam h
end MIPRE.Halting

namespace MIPRE.Halting
open Cost Cost.Prog
variable (G : GapCompression) (U : UniversalMachine) (UT : ClockedUniversalMachine)
variable {S' : Prog} (hS' : S'.WellScoped 1)
  (hsem : ∀ x : BitStr, Halts S' (encode x) ↔
    (1 : ℝ) / 2 < quantumValue (tabL G U x (C G)).game)
  (M : Prog) (lam : ℕ)
  (hb : (Vhalt G U UT S' M lam).IsBounded lam)
  (hpoly : ∀ n, 2 ≤ n → G.bound.eval (n + lam) ≤ n ^ lam)
include hS' hsem hb hpoly
omit hS' hsem hb hpoly in
theorem not_branch1_of_not_halts {M : Prog} (hM : ¬ Halts M .nil) (n : ℕ) : ¬ branch1 M n := by
  intro h
  obtain ⟨r, t, -, hr⟩ := (evalWithin_isSome_iff _ _ _).1 h
  exact hM ⟨r, t, hr⟩
end MIPRE.Halting

namespace MIPRE.Halting
open Cost Cost.Prog
variable (G : GapCompression) (U : UniversalMachine) (UT : ClockedUniversalMachine)
variable {S' : Prog} (hS' : S'.WellScoped 1)
  (hsem : ∀ x : BitStr, Halts S' (encode x) ↔
    (1 : ℝ) / 2 < quantumValue (tabL G U x (C G)).game)
  (M : Prog) (lam : ℕ)
  (hb : (Vhalt G U UT S' M lam).IsBounded lam)
  (hpoly : ∀ n, 2 ≤ n → G.bound.eval (n + lam) ≤ n ^ lam)
include hS' hsem hb hpoly
omit hS' hsem hb hpoly in
/-- Below the first branch, `𝒱^halt` rejects every answer longer than the compressed bound. -/
theorem rejectsLong_of_not_branch1 {n : ℕ} (h1 : ¬ branch1 M n) :
    (Vhalt G U UT S' M lam).RejectsLong n (G.bound.eval (n + lam)) := by
  intro x y a b hab hacc
  unfold branch1 at h1
  rw [accepts_iff, if_neg h1] at hacc
  split_ifs at hacc with h2
  · exact hacc.2.2
  · exact G.output_rejects_long _ _ _ _ _ _ _ hab hacc.2.2
end MIPRE.Halting

namespace MIPRE.Halting
open Cost Cost.Prog
variable (G : GapCompression) (U : UniversalMachine) (UT : ClockedUniversalMachine)
theorem semL_wellScoped : (semL G U).WellScoped 1 := (exists_semL G U (C G)).choose_spec.1
end MIPRE.Halting

namespace MIPRE.Halting
open Cost Cost.Prog
variable (G : GapCompression) (U : UniversalMachine) (UT : ClockedUniversalMachine)
theorem semL_spec (x : BitStr) :
    Halts (semL G U) (encode x) ↔ (1 : ℝ) / 2 < quantumValue (tabL G U x (C G)).game :=
  (exists_semL G U (C G)).choose_spec.2 x
end MIPRE.Halting

namespace MIPRE.Halting
open Cost Cost.Prog
variable (G : GapCompression) (U : UniversalMachine) (UT : ClockedUniversalMachine)
/-- **`thm:halting`, the paper's form**: for `λ ≥ Λ₀ + 4|M|`, at the fixed level `C`, the game
of `𝒱^halt M λ` with answers of length at most `poly(C, λ)` has a value-`1` PCC strategy if `M`
halts on the empty input, and value at most `1/2` if it does not. -/
theorem halting_paper (M : Prog) (lam : ℕ) (h : lamThreshold G U UT + 4 * esize M ≤ lam) :
    (Halts M .nil →
      (Vpaper G U UT M lam).HasPerfectPCC (C G) (G.bound.eval (C G + lam))) ∧
    (¬ Halts M .nil →
      (Vpaper G U UT M lam).valStar (C G) (G.bound.eval (C G + lam)) ≤ 1 / 2) := by
  obtain ⟨hb, hpoly⟩ := Lam0_spec G U UT (semL G U) M lam h
  exact ⟨fun hM => hasPerfectPCC_of_halts G U UT (semL_wellScoped G U) (semL_spec G U) M lam
      hb hpoly hM,
    fun hM => valStar_le_of_not_halts G U UT (semL_wellScoped G U) (semL_spec G U) M lam
      hb hpoly hM⟩
end MIPRE.Halting

/-! The uploaded declaration as `solution` (a root name declared inside the source's
namespace, so that names resolve as they do in the source). -/
namespace MIPRE.Halting
open Cost Cost.Prog Cost.PolyTimeFun CL Verifier
variable (G : GapCompression) (U : UniversalMachine) (UT : ClockedUniversalMachine)
variable (Λ₀ K : ℕ) (R : PolyTimeFun BitStr Prog)
theorem _root_.solution
    (hK : ∀ lam, G.bound.eval (C G + lam) ≤ 2 ^ (K + G.bound.natDegree * esize lam))
    (z : BitStr) :
    (Halts (R z) .nil →
      quantumValue ((classV G U UT (lamThreshold G U UT) K R).game z) = 1) ∧
    (¬ Halts (R z) .nil →
      quantumValue ((classV G U UT (lamThreshold G U UT) K R).game z) ≤ 1 / 2) := by
  rw [classV_value]
  set W := Vz G U UT (lamThreshold G U UT) R z
  have hT : G.bound.eval (C G + lamz (lamThreshold G U UT) R z) ≤
      cutz G (lamThreshold G U UT) K R z := hK _
  obtain ⟨h1, h2⟩ := halting_paper G U UT (R z) (lamz (lamThreshold G U UT) R z) le_rfl
  constructor
  · intro hM
    exact W.valStar_eq_one_of_hasPerfectPCC (W.hasPerfectPCC_of_le hT (h1 hM))
  · intro hM
    have hrej : W.RejectsLong (C G) (G.bound.eval (C G + lamz (lamThreshold G U UT) R z)) :=
      rejectsLong_of_not_branch1 G U UT (R z) _ (not_branch1_of_not_halts hM (C G))
    rw [W.valStar_eq_of_rejects hT hrej]
    exact h2 hM
end MIPRE.Halting
