-- Prove2me | solution 1 for Formalism.L2.Th1.G.InflationOneCocycles.shapeAt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:54:50.053896+00:00
-- url     : https://prove2.me/submissions/22557c39-8845-4a42-bb4d-a466ff303633

import Definitions.hex_d8.hex_84.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_StatementV
import Definitions.hex_28.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalC
import Definitions.hex_e7.hex_5e.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_CurveJetsUnramifiedHolds
import Theorems.hex_21.hex_5c.Thm_Formalism_L2_Th1_G_InflationOneCocycles_jetsIn1_iff
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_10.hex_9a.Thm_Formalism_InvariantFactorPaths_G7_mvExp_add
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_e0.hex_4e.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_cc_subst1
import Theorems.hex_4d.hex_06.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_hs1
import Theorems.hex_f0.hex_84.Thm_Formalism_L2_Th1_C_mvExpLaws
import Theorems.hex_82.hex_62.Thm_Formalism_L2_Th1_C_mvExpSubst
import Theorems.hex_2b.hex_e9.Thm_Formalism_L2_Th1_C_mvExp_add
import Theorems.hex_84.hex_56.Thm_Formalism_L2_Th1_G_jetsIn1_rest
import Theorems.hex_96.hex_75.Thm_Formalism_L2_Th1_G_jetsIn_mvExp
import Theorems.hex_2f.hex_44.Thm_Formalism_L2_Th1_G_jetsIn_neg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.G
open Formalism.L2.Th1.C
open Formalism.L2.Th1.A (logSer expSer wpReg)
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (JetsIntegral jetPair mfact)
open Formalism.L2.Th1.G.InflationOneCocycles
namespace Formalism.L2.Th1.G.InflationOneCocycles
theorem _root_.solution {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
    {l linv ph : PowerSeries K} (hlp : IsLogPair l linv) (hph : PowerSeries.constantCoeff ph = 0)
    (hj : ∀ i : ℕ, 1 ≤ i → ‖jet l ph i‖ ≤ 1) : ShapeAt l linv ph 1 := by
  have hv : PowerSeries.constantCoeff linv = 0 := hlp.2.2.1
  have hs : PowerSeries.HasSubst linv := JetSubstitutionLemmas.hs1 hv
  refine ⟨?_, fun i hi _ => hj i hi, ?_⟩
  · rw [Nat.cast_one, norm_one, Real.one_rpow]
    exact hj 2 (by norm_num)
  · set S : K := jet l ph 2 / 2 with hS
    set ph0 : PowerSeries K := PowerSeries.subst linv ph - PowerSeries.C S * PowerSeries.X ^ 2
      with hph0
    have j0 : JetsIn1 (unitBall K) ph0 := jetsIn1_rest hlp hph fun i hi _ => hj i hi
    have cph0 : PowerSeries.constantCoeff ph0 = 0 := by
      rw [hph0, map_sub, JetSubstitutionLemmas.cc_subst1 hv, hph]
      simp
    have c1 : PowerSeries.constantCoeff (-ph) = 0 := by rw [map_neg, hph, neg_zero]
    have c2 : PowerSeries.constantCoeff (-(PowerSeries.C S * PowerSeries.X ^ 2) : PowerSeries K) = 0 := by
      simp
    have c3 : PowerSeries.constantCoeff (-ph0) = 0 := by rw [map_neg, cph0, neg_zero]
    have e : PowerSeries.subst linv (-ph) = -(PowerSeries.C S * PowerSeries.X ^ 2) + -ph0 := by
      rw [← PowerSeries.coe_substAlgHom hs, map_neg, PowerSeries.coe_substAlgHom hs, hph0]
      ring
    refine ⟨(mvExp (-ph0) : PowerSeries K), ?_, (mvExpLaws K Unit).2.1 _ c3, ?_⟩
    · rw [jetsIn1_iff]
      exact jetsIn_mvExp c3 (jetsIn_neg ((jetsIn1_iff _ _).1 j0))
    · rw [mvExpSubst K Unit _ linv c1 hv, e]
      exact mvExp_add c2 c3
end Formalism.L2.Th1.G.InflationOneCocycles
