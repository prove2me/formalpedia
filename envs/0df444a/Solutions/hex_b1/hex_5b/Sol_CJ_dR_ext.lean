-- Prove2me | solution 1 for CJ.dR_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:17:45.951227+00:00
-- url     : https://prove2.me/submissions/f36f2e9a-cf60-4ab0-9cf5-38ee9f6703e1

import Mathlib
import Definitions.hex_0d.hex_df.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefJump
import Definitions.hex_1d.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_CoordBaseChange
import Definitions.hex_db.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_FinrankIInfKerEquiv
import Definitions.hex_9b.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefJumpProof
import Theorems.hex_88.hex_00.Thm_CJ_extS_iInf
import Theorems.hex_10.hex_29.Thm_CJ_extS_ker
import Theorems.hex_ba.hex_9a.Thm_CJ_map_iInf_ker
import Theorems.hex_ee.hex_66.Thm_CJ_comm_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open CJ
open Formalism.WeaklyAdmissibleFiltrations
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL LL' : Type} [Field LL] [Field LL'] [Algebra Qp LL] [Algebra Qp LL']
    [Algebra LL LL'] [IsScalarTower Qp LL LL'] {k : ℕ}
namespace CJ
theorem _root_.solution (M : G →* Matrix (Fin k) (Fin k) LL) :
    (extS LL' (DdR PD (rep M))).map ((EE (Qp := Qp) (LL := LL) (LL' := LL') (k := k) BdR :
        _ ≃ₗ[LL'] _) : _ →ₗ[LL'] _)
      = DdR PD (rep (((IsScalarTower.toAlgHom Qp LL LL').mapMatrix :
          Matrix (Fin k) (Fin k) LL →ₐ[Qp] Matrix (Fin k) (Fin k) LL').toRingHom.toMonoidHom.comp M)) := by
  unfold DdR
  rw [extS_iInf]
  simp only [extS_ker]
  exact map_iInf_ker _ _ _ (fun g x => comm_act (M g) _ x)
end CJ
