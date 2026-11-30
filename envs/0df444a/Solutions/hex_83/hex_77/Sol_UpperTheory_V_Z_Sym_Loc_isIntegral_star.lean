-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.isIntegral_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:24:22.005742+00:00
-- url     : https://prove2.me/submissions/ed4354de-0367-4ccf-9734-3ea9047153ff

import Definitions.hex_1b.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_NormOneIsCoboundaryUnramifiedQuadratic
import Definitions.hex_c7.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_CintIdx
import Theorems.hex_01.hex_b5.Thm_UpperTheory_V_Z_Sym_Loc_algebraMap_etau

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open QuadraticAlgebra
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {τ : K}
namespace UpperTheory.V.Z.Sym.Loc
theorem _root_.solution {x : Etau K τ} (hx : IsIntegral O x) : IsIntegral O (star x) := by
  let f : Etau K τ →ₐ[O] Etau K τ :=
    { starRingEnd (Etau K τ) with
      commutes' := fun r => by
        ext <;> simp [algebraMap_etau, starRingEnd_apply] }
  exact hx.map f
end UpperTheory.V.Z.Sym.Loc
