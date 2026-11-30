-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.tdeg_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:08:30.960023+00:00
-- url     : https://prove2.me/submissions/dd5a46a1-ad83-4a01-b8bb-04d724d69f14

import Definitions.hex_96.hex_77.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_CoarseMultAt
import Definitions.hex_4e.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_WeightWLet
import Definitions.hex_eb.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BFTrueDeg
import Theorems.hex_47.hex_5b.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_ioBlock_wh__ba1501753255
import Theorems.hex_75.hex_ec.Thm_Formalism_MainNotions_ColumnSystems_Pf_leading_exponent_weighted_homog
import Theorems.hex_53.hex_46.Thm_Formalism_MainNotions_ColumnSystems_Pf_TD_wLet
import Theorems.hex_b9.hex_e0.Thm_Formalism_MainNotions_ColumnSystems_Pf_ioBlock_monomial
import Theorems.hex_c7.hex_36.Thm_Formalism_MainNotions_ColumnSystems_Pf_weight_wLet


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable (C0 CE1 CE2 : ℝ) (X : Loc) [NeZero X.m] (j : Fin (numSeg X.TT))
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (b : SegBlock (segS X.TT j) X.m) (hk : Kept X.p X.m (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) b)
    (ho : b.oPlus ≤ segAPlus X.TT X.aT j) (x : X.TT × Bool) :
    tdeg C0 CE1 CE2 X j b x = (if segNext X.TT j = x.1.val then hhDegs X.TT X.aT X.bT x else 0) +
        ∑ i, (if segPos X.TT j i = x.1.val then hhDegs X.TT X.aT X.bT x else 0) := by
  have hwh := ioBlock_wh' C0 CE1 CE2 X j ℤ 0 b (wLet X x) (fun _ _ _ => rfl) (fun _ => rfl) rfl
    (monomial (mu0 C0 CE1 CE2 X j b) 1) (fun ω' ωL hB => leading_exponent_weighted_homog C0 CE1 CE2 X j b ω' ωL hB)
  rw [ioBlock_monomial] at hwh
  have h1 := hwh (by rw [coeff_monomial, if_pos rfl]; exact one_ne_zero)
  rw [weight_wLet] at h1
  unfold tdeg
  rw [h1, TD_wLet C0 CE1 CE2 X j x b hk ho]
end Formalism.MainNotions.ColumnSystems.Pf
