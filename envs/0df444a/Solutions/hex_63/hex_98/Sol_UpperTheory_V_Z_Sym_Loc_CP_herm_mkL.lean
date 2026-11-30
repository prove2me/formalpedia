-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.CP.herm_mkL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:49:48.485613+00:00
-- url     : https://prove2.me/submissions/30e239f1-6f34-4a2c-8fe1-6a3573ed30a0

import Definitions.hex_52.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_LatticeHomothetyOfEqUnimodular
import Definitions.hex_18.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_Descent
import Definitions.hex_c1.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_OmegaStar
import Theorems.hex_4a.hex_ac.Thm_UpperTheory_V_Z_Sym_Loc_CP_mkL_apply
import Theorems.hex_6c.hex_7d.Thm_UpperTheory_V_Z_Sym_Loc_CP_Bf_apply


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
theorem _root_.solution (c t σ : K) (v w v' w' : K × Etau K τ) : herm c (t • (1 : EL Δ τ)) (mkL Δ σ (v, w)) (mkL Δ σ (v', w')) =
    ⟨Bf τ c t v v' - Δ * σ ^ 2 * Bf τ c t w w', σ * (Bf τ c t w v' - Bf τ c t v w')⟩ := by
  ext <;> simp [herm, mkL_apply, Bf_apply, sigL, trace] <;> ring
end UpperTheory.V.Z.Sym.Loc.CP
