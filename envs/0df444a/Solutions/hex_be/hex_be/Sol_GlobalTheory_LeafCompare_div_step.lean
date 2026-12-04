-- Prove2me | solution 1 for GlobalTheory.LeafCompare.div_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:20:22.078301+00:00
-- url     : https://prove2.me/submissions/53c173f9-cf94-4b8c-80ac-fd27a81f0726

import Mathlib
import Definitions.hex_4b.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ThetaWeightBounds
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_d7.hex_16.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_LongGeneratorWeights
import Definitions.hex_11.hex_83.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormGeneratorIffPrincipal
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConjCmHostRootNeSelf
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LeafCompare
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.LongGeneratorWeights
variable {D : D7}
namespace GlobalTheory.LeafCompare
theorem _root_.solution (a c q T' : ℤ) (hp : 0 < T') (hc : c ≤ T') (ha : T' * T' ≤ a - c)
    (hq : q = Int.fdiv (a - c) T') : a ≤ (T' + 2) * q := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ hp.le] at hq
  have h1 : a - c < (q + 1) * T' := by rw [hq]; exact Int.lt_ediv_add_one_mul_self _ hp
  have h2 : T' ≤ q := by
    by_contra hlt
    have h3 : q + 1 ≤ T' := by omega
    nlinarith [mul_le_mul_of_nonneg_right h3 hp.le]
  nlinarith
end GlobalTheory.LeafCompare
