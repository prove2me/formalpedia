-- Prove2me | solution 1 for KKPSpectral.BN.euclInner_smul_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:50:34.429855+00:00
-- url     : https://prove2.me/submissions/bbddd9ea-3a1c-48d7-b2b9-7fb71f7a3bcc

module
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
public import Definitions.hex_3c.hex_73.Def_KKPSpectral_BN_Definition
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Definitions.hex_f3.hex_b7.Def_KKPSpectral_BN_Spectral_Interlace

set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix Module WithLp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}
namespace BN
theorem _root_.solution (x y : EuclideanSpace ℝ n) (c : ℝ) :
    euclInner x (c • y) = c * euclInner x y :=
  real_inner_smul_right x y c
end BN
