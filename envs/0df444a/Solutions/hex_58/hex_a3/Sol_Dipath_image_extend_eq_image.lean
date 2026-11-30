-- Prove2me | solution 1 for Dipath.image_extend_eq_image
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:21:08.601537+00:00
-- url     : https://prove2.me/submissions/2af3184a-afc2-4f09-af9d-9ce73bbe3028

import Definitions.hex_ed.hex_61.Def_Lean4_directed_unit_interval
import Definitions.hex_5d.hex_ce.Def_Lean4_unit_interval_aux
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Mathlib.Topology.Homotopy.Path
import Definitions.hex_4d.hex_06.Def_Lean4_dipath
import Theorems.hex_0a.hex_f6.Thm_DirectedMap_ext
import Theorems.hex_44.hex_42.Thm_Path_extend_extends


set_option autoImplicit true
noncomputable section
open DirectedMap Set
open scoped unitInterval
universe u
variable {X : Type u} [DirectedSpace X] {x y z : X}
open Dipath
variable (γ : Dipath x y)
namespace Dipath
theorem _root_.solution (γ : Dipath x y) (a b : I) : γ.extend '' Icc ↑a ↑b = γ '' Icc a b := by
  ext y
  constructor
  {
    rintro ⟨t, t_ab, ht⟩
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨le_trans a.2.1 t_ab.1, le_trans t_ab.2 b.2.2⟩
    use ⟨t, htI⟩
    rw [←ht, Path.extend_extends γ.toPath htI]
    refine ⟨t_ab, rfl⟩
  }
  {
    rintro ⟨t, t_ab, ht⟩
    use t
    constructor
    exact t_ab
    have htI : (t : ℝ) ∈ Icc (0 : ℝ) 1 := by
      constructor
      · exact le_trans a.2.1 (Subtype.coe_le_coe.mpr t_ab.1)
      · exact le_trans (Subtype.coe_le_coe.mpr t_ab.2) b.2.2
    rw [← ht]
    rw [Path.extend_apply γ.toPath htI]
    rfl
  }
end Dipath
