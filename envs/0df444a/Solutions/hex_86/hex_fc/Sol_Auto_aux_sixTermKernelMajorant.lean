-- Prove2me | solution 1 for Auto.aux_sixTermKernelMajorant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:17:30.031049+00:00
-- url     : https://prove2.me/submissions/f24db78d-154b-45d7-b070-b7e085d998b7

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {A c d S r₀ r₁ : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hS : 0 ≤ S) (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁)
    (hA : A ≤ 4 * c ^ 2 * S) :
    A + d ^ 2 * r₀ + d ^ 2 * r₁ ≤
      (4 * c ^ 2 + d ^ 2) * (S + r₀ + r₁) := by
  have _hc : 0 ≤ c := hc
  have _hd : 0 ≤ d := hd
  have hfourc : 0 ≤ 4 * c ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg c)
  have hdSq : 0 ≤ d ^ 2 := sq_nonneg d
  nlinarith [mul_nonneg hfourc hr₀, mul_nonneg hfourc hr₁,
    mul_nonneg hdSq hS]
end Auto
