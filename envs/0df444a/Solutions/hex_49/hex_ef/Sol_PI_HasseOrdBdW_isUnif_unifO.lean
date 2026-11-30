-- Prove2me | solution 1 for PI.HasseOrdBdW.isUnif_unifO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:10:00.341142+00:00
-- url     : https://prove2.me/submissions/952095ff-ca12-4580-acc0-eb9e2c335d01

import Definitions.hex_52.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_Development
import Definitions.hex_c7.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_AddPreservesExpCongruence
import Theorems.hex_92.hex_a5.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Op_irreducible_map
import Theorems.hex_ea.hex_f7.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_isUnif_of_field


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
open PI PI.HasseOrdBdW
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
namespace PI.HasseOrdBdW
theorem _root_.solution (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO))
    (hfd : FiniteDimensional (Kp X la G.N) (OsK X la G.w)) :
    IsUnif (OsK X la G.w) (unifO X la G.N) := by
  have : Algebra.IsIntegral (Kp X la G.N) (OsK X la G.w) := Algebra.IsIntegral.of_finite _ _
  exact isUnif_of_field (Kp X la G.N)
    (Op.irreducible_map X la G.N (Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible (X.Ol la))))
end PI.HasseOrdBdW
