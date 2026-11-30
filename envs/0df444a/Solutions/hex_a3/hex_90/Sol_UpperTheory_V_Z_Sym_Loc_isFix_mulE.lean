-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.isFix_mulE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:28:16.175136+00:00
-- url     : https://prove2.me/submissions/e943d081-7823-4f91-b21c-c8f7eebc9996

import Definitions.hex_ad.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_WTrans
import Definitions.hex_90.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IsFixMapIff
import Theorems.hex_11.hex_36.Thm_UpperTheory_V_Z_Sym_Loc_sigL_mul
import Theorems.hex_6e.hex_99.Thm_UpperTheory_V_Z_Sym_Loc_isFix_map_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {Δ τ : K}
namespace UpperTheory.V.Z.Sym.Loc
theorem _root_.solution (c : K) (d m : EL Δ τ) (y : (EL Δ τ)ˣ) (S : Set (Sp Δ τ)) : IsFix O c d m (mulE O y '' S) ↔
    IsFix O c (d * sigL (y : EL Δ τ) * ((y⁻¹ : (EL Δ τ)ˣ) : EL Δ τ)) (m * (y : EL Δ τ) * star (sigL (y : EL Δ τ))) S := by
  refine isFix_map_iff _ (fun a b => ?_) (fun a => Prod.ext rfl ?_) S
  · change herm c m (a.1, (y : EL Δ τ) * a.2) (b.1, (y : EL Δ τ) * b.2) = _
    simp only [herm, sigL_mul, star_mul']
    congr 2
    ring
  · change d * sigL ((y : EL Δ τ) * a.2) = (y : EL Δ τ) * (d * sigL (y : EL Δ τ) * ((y⁻¹ : (EL Δ τ)ˣ) : EL Δ τ) * sigL a.2)
    rw [sigL_mul]
    linear_combination (-d * sigL (y : EL Δ τ) * sigL a.2) * y.mul_inv
end UpperTheory.V.Z.Sym.Loc
