-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PS.quo_sc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:25:40.16354+00:00
-- url     : https://prove2.me/submissions/4110b699-893c-4f8b-b27b-ed747121260c

import Definitions.hex_4c.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_Fv
import Definitions.hex_ab.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_LatCls
import Definitions.hex_d2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_MemCOfInt
import Theorems.hex_4c.hex_b7.Thm_UpperTheory_V_Z_Sym_Loc_PS_sc_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.PS
open QuadraticAlgebra
variable {O : Type} [CommRing O] {K : Type} [Field K] [Algebra O K] {τ : K}
namespace UpperTheory.V.Z.Sym.Loc.PS
theorem _root_.solution (s : Kˣ) : quo (sc τ s) = 1 := by
  have hs : ∀ r : K, star (algebraMap K (Etau K τ) r) = algebraMap K (Etau K τ) r := fun r => by
    ext <;> simp
  rw [quo, ← map_inv, sc_val, sc_val, hs, ← map_mul]
  simp
end UpperTheory.V.Z.Sym.Loc.PS
