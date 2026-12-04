-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.GU.inv_g_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:14:05.526515+00:00
-- url     : https://prove2.me/submissions/869ea9d7-6f42-4c21-a2c4-77e467d3ca61

import Mathlib
import Definitions.hex_d6.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuDefs
import Definitions.hex_60.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHLatOfLattice
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_69.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuGlob

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.Pf
open Matrix NumberField
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.PoincareInHH.Cut.GU
open Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.PoincareInHH.Cut.GU
theorem _root_.solution : Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F) (X.ιE.symm ((X.B.g : D.host.E)⁻¹)) *
    (X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) = 1 := by
  have hg : X.B.g ≠ 0 := by
    rw [X.g_eq]
    exact Nat.mul_ne_zero (D.host.g_prime 0).ne_zero (D.host.g_prime 1).ne_zero
  have hgE : ((X.B.g : ℕ) : X.B.I.E) ≠ 0 := Nat.cast_ne_zero.mpr hg
  rw [map_inv₀, map_natCast, ← map_natCast (Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F)) X.B.g, ← map_mul,
    inv_mul_cancel₀ hgE, map_one]
end Formalism.L2.SG.PoincareInHH.Cut.GU
