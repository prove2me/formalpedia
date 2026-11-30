-- Prove2me | solution 1 for DirichletTransform.starConvex_one_carlsonRSlitDomain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:12:39.282205+00:00
-- url     : https://prove2.me/submissions/3a5e40f7-6ee4-419d-a19f-8ec3bc015197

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
theorem _root_.solution :
    StarConvex ℝ (fun _ : ι => (1 : ℂ)) carlsonRSlitDomain := by
  intro z hz a b ha hb hab i
  exact starConvex_one_slitPlane (hz i) ha hb hab
end DirichletTransform
