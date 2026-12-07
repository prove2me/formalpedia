-- Prove2me | solution 1 for Cmp6.compat_native
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:55:16.962771+00:00
-- url     : https://prove2.me/submissions/8f74b7f9-40e4-4211-9321-38c93ed90c7d

import Mathlib
import Definitions.hex_be.hex_a8.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_BcrisPlusHomAlgebraMap
import Definitions.hex_a7.hex_7b.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_BcFrob
import Definitions.hex_fd.hex_b6.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_AinfInverseMaps_AinfInvMapGOC
import Definitions.hex_85.hex_d8.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_RationalRingEquivalences_IsLogCore
import Definitions.hex_62.hex_9a.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_TeichmullerLogarithm_LogEps
import Definitions.hex_3d.hex_c9.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_BcrisLogTeichmullerEqT
import Definitions.hex_67.hex_c3.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_CAFrobAinf
import Definitions.hex_e6.hex_f4.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_Assembly
import Theorems.hex_b9.hex_99.Thm_Cmp6_cD_zD
import Theorems.hex_9a.hex_6e.Thm_Cmp6_isLogA_iff_cP
import Theorems.hex_e1.hex_9e.Thm_Cmp6_cA_frob
import Theorems.hex_42.hex_1b.Thm_Cmp6_cBc_aB
import Theorems.hex_2a.hex_f1.Thm_Cmp6_cBc_frob_of
import Theorems.hex_fe.hex_37.Thm_Cmp6_cBc_smul
import Theorems.hex_45.hex_d5.Thm_Cmp6_cBc_zB
import Theorems.hex_fd.hex_0f.Thm_Cmp6_cD_algebraMap
import Theorems.hex_ac.hex_fd.Thm_Cmp6_cD_fil
import Theorems.hex_4e.hex_2c.Thm_Cmp6_cD_gal
import Theorems.hex_b8.hex_fc.Thm_P2M_Cmp6__D_cP_3c3d8a718d23


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.PAdicHodge Formalism.BasicNotions.Loc
open Cmp6
variable (l : ℕ) [Fact l.Prime]
namespace Cmp6
theorem _root_.solution :
    (∀ z : ℤ_[l], cBc l (algebraMap ℚ_[l] (Reformulated.AutPerF.Bcris l (OC l)) (z : ℚ_[l])) = Formalism.Per6.zB l z) ∧
    (∀ z : ℤ_[l], cD l (algebraMap ℚ_[l] (Reformulated.AutPerF.BdR l (OC l)) (z : ℚ_[l])) = Formalism.Per6.zD l z) ∧
    (∀ y : Reformulated.AutPerF.BdRPlus l (OC l), cD l (algebraMap _ (Reformulated.AutPerF.BdR l (OC l)) y) =
      algebraMap (Formalism.Per6.BdRp l) (Formalism.Per6.BdR l) (cP l y)) ∧
    (∀ y : Reformulated.AutPerF.BdRPlus l (OC l), Formalism.Per6.θD l (cP l y) =
      Reformulated.AutPerF.BdRPlus.thetaC l (PadicComplexInt l) y) ∧
    (∀ (g : GQ l) (b : Reformulated.AutPerF.Bcris l (OC l)), cBc l (g • b) = Formalism.Per6.σB g (cBc l b)) ∧
    (∀ (g : GQ l) (x : Reformulated.AutPerF.BdR l (OC l)), cD l (g • x) = Formalism.Per6.σD g (cD l x)) ∧
    (∀ b : Reformulated.AutPerF.Bcris l (OC l), cBc l (Reformulated.AutPerF.Bcris.frob l (OC l) b) = Formalism.Per6.φB l (cBc l b)) ∧
    (∀ (a : ℤ) (x : Reformulated.AutPerF.BdR l (OC l)), x ∈ Reformulated.AutPerF.BdR.fil l (OC l) a ↔ cD l x ∈ Formalism.Per6.FilD l a) ∧
    (∀ (ε : PreTilt ↥(PadicComplexInt l) l) (y : Reformulated.AutPerF.BdRPlus l (OC l)),
      IsLogA l ε y ↔ Formalism.Per6.IsLog l ε (cP l y)) ∧
    (∀ a : Reformulated.AutPerF.Ainf l (OC l), cBc l (algebraMap (Reformulated.AutPerF.Acris l (OC l)) (Reformulated.AutPerF.Bcris l (OC l))
      (algebraMap (Reformulated.AutPerF.Ainf l (OC l)) (Reformulated.AutPerF.Acris l (OC l)) a)) = Formalism.Per6.aB l a) :=
  ⟨cBc_zB l, cD_zD l, fun y => cD_algebraMap l y, θD_cP l, cBc_smul l, cD_gal l, cBc_frob_of l (cA_frob l), cD_fil l, isLogA_iff_cP l, cBc_aB l⟩
end Cmp6
