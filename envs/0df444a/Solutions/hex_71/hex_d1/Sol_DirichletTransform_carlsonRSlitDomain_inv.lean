-- Prove2me | solution 1 for DirichletTransform.carlsonRSlitDomain_inv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:02:58.561937+00:00
-- url     : https://prove2.me/submissions/163eb17a-b149-49e4-aaed-4e99bd6a0bc6

module
public import Definitions.hex_90.hex_43.Def_Carlson_R_Basic
public import Mathlib.Analysis.Complex.Convex
public import Definitions.hex_5b.hex_af.Def_Carlson_R_SlitPlane

set_option autoImplicit true
@[expose] public section
open Complex
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]
namespace DirichletTransform
theorem _root_.solution {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) :
    (fun i => (z i)⁻¹) ∈ carlsonRSlitDomain := by
  intro i
  have hn := normSq_pos.mpr (slitPlane_ne_zero (hz i))
  rcases mem_slitPlane_iff.mp (hz i) with h | h
  · exact mem_slitPlane_iff.mpr (Or.inl (by rw [inv_re]; exact div_pos h hn))
  · exact mem_slitPlane_iff.mpr (Or.inr (by rw [inv_im]; exact div_ne_zero (neg_ne_zero.mpr h) hn.ne'))
end DirichletTransform
