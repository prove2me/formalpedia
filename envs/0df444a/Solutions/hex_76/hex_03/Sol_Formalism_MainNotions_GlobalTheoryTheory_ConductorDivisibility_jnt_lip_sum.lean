-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.ConductorDivisibility.jnt_lip_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:01:04.160851+00:00
-- url     : https://prove2.me/submissions/39690c1d-e28c-4559-9b9b-85488fb26955

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_8a.hex_2d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LocalCountingBounds
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_99.hex_61.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_RamDiscr
import Definitions.hex_83.hex_4f.Def_Development_AutomorphicArithmetic_ConductorsKronecker_dataField
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_4e.hex_69.Thm_Formalism_MainNotions_GlobalTheoryTheory_ConductorDivisibility_jnt_lip
import Theorems.hex_33.hex_0e.Thm_Formalism_MainNotions_GlobalTheoryTheory_ConductorDivisibility_sumLamChi_eq_tM
import Theorems.hex_ed.hex_4d.Thm_Formalism_MainNotions_GlobalTheoryTheory_ConductorDivisibility_tM_continuous
import Theorems.hex_17.hex_a2.Thm_Formalism_MainNotions_GlobalTheoryTheory_ConductorDivisibility_tM_differentiableAt
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_07.hex_42.Thm_UpperTheory_GL_dataField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions
open scoped Pointwise
open Formalism.MainNotions.GlobalTheoryTheory.ConductorDivisibility
open MeasureTheory Set Filter Topology
namespace Formalism.MainNotions.GlobalTheoryTheory.ConductorDivisibility
theorem _root_.solution {N : ℕ} (χ : DirichletCharacter ℂ N) (h : ℝ → ℂ) {a b B : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn h (Icc a b)) (hd : ∀ x ∈ Ioo a b, DifferentiableAt ℝ h x)
    (hB : ∀ x ∈ Icc a b, ‖deriv (fun t => sumLamChi χ t + h t) x‖ ≤ B) :
    ‖(sumLamChi χ b + h b) - (sumLamChi χ a + h a)‖ ≤ B * (b - a) := by
  have hbM : b ≤ (⌈b⌉₊ : ℝ) := Nat.le_ceil b
  have heq : ∀ t ∈ Icc a b, sumLamChi χ t + h t = tM χ ⌈b⌉₊ t + h t := by
    intro t ht
    rw [sumLamChi_eq_tM χ ⌈b⌉₊ t (ht.2.trans hbM)]
  refine jnt_lip (f := fun t => sumLamChi χ t + h t) hab ?_ ?_ hB
  · exact ((tM_continuous χ ⌈b⌉₊).continuousOn.add hc).congr heq
  · intro x hx hxn
    have hev : (fun t => sumLamChi χ t + h t) =ᶠ[nhds x] fun t => tM χ ⌈b⌉₊ t + h t := by
      filter_upwards [Iio_mem_nhds (hx.2.trans_le hbM)] with t ht
      rw [sumLamChi_eq_tM χ ⌈b⌉₊ t (Set.mem_Iio.mp ht).le]
    exact ((tM_differentiableAt χ ⌈b⌉₊ x hxn).add (hd x hx)).congr_of_eventuallyEq hev
end Formalism.MainNotions.GlobalTheoryTheory.ConductorDivisibility
