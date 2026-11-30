-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.CP.coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:29:10.685514+00:00
-- url     : https://prove2.me/submissions/5c00e98c-0408-4ce3-b295-633e6faecc08

import Definitions.hex_1f.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_ExistsFrame
import Definitions.hex_90.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IsFixMapIff
import Definitions.hex_ab.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_LatCls
import Definitions.hex_e3.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_ExistsPsi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.CP
open QuadraticAlgebra
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {Δ τ : K}
namespace UpperTheory.V.Z.Sym.Loc.CP
theorem _root_.solution {y₁ y₂ : Etau K τ} (hg : (y₂ * star y₁).im ≠ 0) (b : Etau K τ) :
    b = (-(b * star y₂).im / (y₂ * star y₁).im) • y₁ + ((b * star y₁).im / (y₂ * star y₁).im) • y₂ := by
  have key : (y₂ * star y₁).im • b = (-(b * star y₂).im) • y₁ + (b * star y₁).im • y₂ := by
    ext <;> simp <;> ring
  calc b = ((y₂ * star y₁).im)⁻¹ • ((y₂ * star y₁).im • b) := by
        rw [smul_smul, inv_mul_cancel₀ hg, one_smul]
    _ = _ := by rw [key, smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
end UpperTheory.V.Z.Sym.Loc.CP
