-- Prove2me | solution 1 for Dipath.Dihomotopy.trans_refl_reparam_dipath
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:26:33.750295+00:00
-- url     : https://prove2.me/submissions/f35dc3a8-d6c0-467c-8f67-11d185fa5394

import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Definitions.hex_5c.hex_7a.Def_Lean4_directed_homotopy
import Definitions.hex_cd.hex_0a.Def_Lean4_trans_refl
import Theorems.hex_0a.hex_f6.Thm_DirectedMap_ext


set_option autoImplicit true
open DirectedSpace DirectedMap
open scoped unitInterval
universe u v
variable {X : Type u} {Y : Type v}
variable [DirectedSpace X] [DirectedSpace Y]
variable {x₀ x₁ : X}
noncomputable section
open Dipath
open Dipath.Dihomotopy
open Path.Homotopy
namespace Dipath.Dihomotopy
theorem _root_.solution (p : Dipath x₀ x₁) : p.trans (Dipath.refl x₁) =
    p.reparam TransReflReparamAuxMap (Subtype.ext transReflReparamAux_zero)
      (Subtype.ext transReflReparamAux_one) := by
  ext t
  have : (p.trans (Dipath.refl x₁)) t = p.toPath.trans (Path.refl x₁) t := rfl
  rw [this, Path.Homotopy.trans_refl_reparam p.toPath]
  rfl
end Dipath.Dihomotopy
