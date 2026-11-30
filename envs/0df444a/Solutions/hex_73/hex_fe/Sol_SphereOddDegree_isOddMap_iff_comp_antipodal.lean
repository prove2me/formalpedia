-- Prove2me | solution 1 for SphereOddDegree.isOddMap_iff_comp_antipodal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:56:53.701049+00:00
-- url     : https://prove2.me/submissions/f8827fda-be37-4410-9830-586beb66cf0c

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Analysis.Normed.Module.Ball.Action
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Theorems.hex_3e.hex_37.Thm_SphereOddDegree_antipodal_comp_antipodal
import Theorems.hex_a1.hex_51.Thm_SphereOddDegree_antipodalHomeomorph_apply
import Theorems.hex_a4.hex_29.Thm_SphereOddDegree_antipodalHomeomorph_symm
attribute [local simp] SphereOddDegree.antipodal_comp_antipodal
attribute [local simp] SphereOddDegree.antipodalHomeomorph_apply
attribute [local simp] SphereOddDegree.antipodalHomeomorph_symm

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution
  {n : ℕ}
  {f : C(Sphere n, Sphere n)} :
    IsOddMap f ↔ f.comp (antipodal n) = (antipodal n).comp f := by
  constructor
  · intro hf
    apply ContinuousMap.ext
    intro x
    simpa [antipodal] using hf x
  · intro h x
    have hfun := congrArg (fun h' : C(Sphere n, Sphere n) => h' x) h
    simpa [antipodal] using hfun
end SphereOddDegree
