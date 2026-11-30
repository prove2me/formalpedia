-- Prove2me | solution 1 for QuantumInfo.Channel.apply_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-20T23:47:00.956778+00:00
-- url     : https://prove2.me/submissions/d8bea722-27a7-4fca-901a-6cb7b889e020

module
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Definitions.hex_51.hex_58.Def_KnillLaflammeLean_QuantumInfo_Channel

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexOrder
open QuantumInfo
open QuantumInfo.Channel
variable {n m ι : Type*} [Fintype n] [Fintype m] [Fintype ι] [DecidableEq n]
namespace QuantumInfo.Channel
theorem _root_.solution (Φ : Channel n m ι) (c : ℂ) (ρ : Matrix n n ℂ) :
    Φ.apply (c • ρ) = c • Φ.apply ρ := by
  simp only [apply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
end QuantumInfo.Channel
