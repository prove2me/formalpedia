-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ScalarFramePf.Gom_frameAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:58:13.558283+00:00
-- url     : https://prove2.me/submissions/f34a69b5-fd43-46b8-8a06-020f49ddb4c1

import Mathlib
import Definitions.hex_ca.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfF
import Definitions.hex_b8.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_ExistsNeZeroMem
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_cd.hex_5b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfG
import Theorems.hex_37.hex_b6.Thm_Formalism_L2_SG_Pf_ScalarFramePf_det_unitri
import Theorems.hex_7e.hex_7b.Thm_Formalism_L2_SG_Pf_ScalarFramePf_unitri_map
import Theorems.hex_92.hex_64.Thm_Formalism_L2_SG_Pf_ScalarFramePf_GZ_frameAct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ScalarFramePf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.SG.Pf.ScalarFramePf
theorem _root_.solution (u h : Fin (D.R.rS + 1) → (VS D).V)
    (η : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (𝓞 D.host.E))
    (h1 : ∀ a b, b < a → η a b = 0) (h2 : ∀ a, η a a = 1) :
    Gom u (frameAct h η) = Gom u h := by
  have hm := unitri_map η h1 h2
  set ηE := η.map (fun x => (x : D.host.E)) with hηE
  have hadj : ηE.adjugate = ηE⁻¹ := by
    rw [Matrix.inv_def, det_unitri _ hm.1 hm.2, Ring.inverse_one, one_smul]
  have hinv := inv_unitri ηE hm.1 hm.2
  unfold Gom
  rw [GZ_frameAct, Matrix.adjugate_mul_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 2
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last _), hadj, hinv.2, one_mul]
  · intro k _ hk
    rw [hadj, hinv.1 _ _ (lt_of_le_of_ne (Fin.le_last k) hk), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
end Formalism.L2.SG.Pf.ScalarFramePf
