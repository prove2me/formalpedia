-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.CP.psi_quo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:30:38.045248+00:00
-- url     : https://prove2.me/submissions/af5c203a-be85-4e0a-9c62-cb8332e13879

import Definitions.hex_1f.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_ExistsFrame
import Definitions.hex_90.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IsFixMapIff
import Definitions.hex_ab.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_LatCls
import Definitions.hex_e3.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_ExistsPsi
import Theorems.hex_b7.hex_a1.Thm_UpperTheory_V_Z_Sym_Loc_CP_psi_apply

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
theorem _root_.solution (s : K) (β : Etau K τ) (z : (Etau K τ)ˣ) (v : K × Etau K τ) (y : Etau K τ) :
    psi s β (v.1, quo z * v.2) ((z : Etau K τ) * y) = (z : Etau K τ) * psi s β v y := by
  have h1 : star ((z⁻¹ : (Etau K τ)ˣ) : Etau K τ) * star (z : Etau K τ) = 1 := by
    rw [← star_mul, Units.mul_inv, star_one]
  simp only [psi_apply, quo, star_mul, Algebra.smul_def]
  linear_combination (algebraMap K (Etau K τ) s * (z : Etau K τ) * v.2 * β * star y) * h1
end UpperTheory.V.Z.Sym.Loc.CP
