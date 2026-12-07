-- Prove2me | solution 2 for UpperTheory.V.Z.Sym.Loc.CP.psi_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:48:32.259487+00:00
-- url     : https://prove2.me/submissions/49a55f9e-09a2-491c-9aa7-0b873f7d6e88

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
theorem solution (s : K) (β : Etau K τ) (v : K × Etau K τ) (y : Etau K τ) :
    psi s β v y = s • (v.1 • ((ω - star ω) * y) + v.2 * β * star y) := by 
  rfl
