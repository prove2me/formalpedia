-- Prove2me | solution 1 for Superorthogonal.CDW.sqfct_estimate_of_superorthogonal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:23:21.307948+00:00
-- url     : https://prove2.me/submissions/a1255178-d34e-4eaf-ad1a-938065532e57

module
public import Definitions.hex_db.hex_96.Def_LeanSuperorthogonality_Defs
public import Definitions.hex_9a.hex_c0.Def_LeanSuperorthogonality_Auto_MainTheorem
public import Definitions.hex_09.hex_d8.Def_LeanSuperorthogonality_Auto_PointwiseEstimate
public import Definitions.hex_6c.hex_cc.Def_LeanSuperorthogonality_Auto_Theorems
public import Definitions.hex_6b.hex_d9.Def_LeanSuperorthogonality_Theorems
public import Theorems.hex_82.hex_4b.Thm_Auto_sqfct_estimate_of_superorthogonal


set_option autoImplicit true
@[expose] public section
@[expose] public noncomputable section
open Superorthogonal
open MeasureTheory Nat Set Complex SchwartzMap Function FourierTransform
open scoped ComplexConjugate
variable {α : Type*} [MeasurableSpace α]
variable (μ : Measure α)
variable {ι : Type*}
variable {r : ℕ}
open Superorthogonal.CDW
namespace Superorthogonal.CDW
theorem _root_.solution {N : ℕ} {f : Fin N → α → ℂ}
    (hf : Superorthogonal μ f) (hf' : ∀ j, MemLp (f j) 4 μ) :
    eLpNorm (∑ j, f j) 4 μ ≤ ENNReal.ofReal (33 * (1 + Real.log N) ^ 2) * eLpNorm (sqfct f) 4 μ :=
  Auto.sqfct_estimate_of_superorthogonal μ hf hf'
end Superorthogonal.CDW
