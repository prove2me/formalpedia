-- Prove2me | solution 1 for GlobalTheory.T.unitary_volume_eq_rank_mass_all_signatures
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:57:24.701245+00:00
-- url     : https://prove2.me/submissions/26f3d04b-036f-43c5-b7df-d4f723ab01c7

import Mathlib
import Definitions.hex_d1.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryVolumeEqRankMassAllSignatures
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Definitions.hex_f5.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryVolumeEqRankMassAllSignaturesStatement
import Theorems.hex_dc.hex_16.Thm_GlobalTheory_Glob_vol_eq_massI_all_sig


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, VolTie D → Conclusion2 D → ∀ (W : HSpace D.host.E) (P Q : ℕ), W.SigOK → (∀ τ, W.sig τ = (P, Q)) → D.vol W = massI D (P + Q) := by
  first | exact @GlobalTheory.Glob.vol_eq_massI_all_sig | exact GlobalTheory.Glob.vol_eq_massI_all_sig | (intros; apply GlobalTheory.Glob.vol_eq_massI_all_sig <;> assumption)
end _root_.GlobalTheory.T
