-- Prove2me | solution 1 for GlobalTheory.FinPl.VLast.KernPf.symplectic_restrict_j_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T21:01:33.164752+00:00
-- url     : https://prove2.me/submissions/19cfd41a-03f1-41be-9402-32a0597e9588

import Mathlib
import Definitions.hex_1e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SmallQ
import Definitions.hex_e9.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawThetaIdentity
import Definitions.hex_eb.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HyperbolicZeroEmbeddingId
import Definitions.hex_9b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawWeilBiActionCommutes
import Definitions.hex_f2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepRankZeroWittEmbeddingValueAtZero
import Definitions.hex_8a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawDatumIsTwoVariableThetaFunction
import Definitions.hex_22.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittDecompositionRankZeroExtRestriction
import Theorems.hex_1e.hex_a0.Thm_GlobalTheory_FinPl_VLast_KernPf_wittDecomposition_rankZero_ext_restriction
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_03.hex_fa.Thm_GlobalTheory_MixModel_HypDec_wittDecomp_sympl_extAnisotropic_extAnisotropic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing MeasureTheory GlobalTheory.FinPl.VLast
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.VLast GlobalTheory.FinPl.VLast.KernPf
variable {D : D7}
namespace GlobalTheory.FinPl.VLast.KernPf
theorem _root_.solution {S S₀ : HSp D} (e : HypDec S S₀ 0) (T : HSp D) (w w' : WO S T) :
    symplOH S T w w' = symplOH S₀ T (wittCoreRestrictionHom e T w) (wittCoreRestrictionHom e T w') := by
  rw [← e.wittDecomp_sympl_extAnisotropic_extAnisotropic T, wittDecomposition_rankZero_ext_restriction, wittDecomposition_rankZero_ext_restriction]
end GlobalTheory.FinPl.VLast.KernPf
