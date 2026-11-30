-- Prove2me | solution 1 for Formalism.BasicNotions.sum_lw_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:45:02.899+00:00
-- url     : https://prove2.me/submissions/87b53882-6da4-417e-a2fd-c3343f817228

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_9f.hex_94.Def_Formalism_ThetaLiftIndependence_FinalThetaLiftAMFKIndep
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_bf.hex_30.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameCyclicGenerator
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_34.hex_6a.Def_Formalism_GradedWeylDivisibility_FinalB
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Theorems.hex_92.hex_ec.Thm_Formalism_BasicNotions_liesOver_of_mem
import Theorems.hex_2d.hex_59.Thm_Formalism_BasicNotions_sum_e_f
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open NumberField IsDedekindDomain
variable {K : Type} [Field K] [NumberField K]
namespace Formalism.BasicNotions
theorem _root_.solution (p : ℕ) (hp : p.Prime) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ w, w ∈ S ↔ (p : 𝓞 K) ∈ w.asIdeal) :
    ∑ w ∈ S, lw K w * (eWL K w : ℝ) = Real.log p := by
  have hn : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hterm : ∀ w ∈ S, lw K w * (eWL K w : ℝ) =
      Real.log p / Module.finrank ℚ K * ((eWL K w * w.asIdeal.inertiaDeg ℤ : ℕ) : ℝ) := by
    intro w hw
    have := liesOver_of_mem p hp w ((hS w).mp hw)
    have hN := Ideal.pow_inertiaDeg p w.asIdeal
    unfold lw
    rw [← hN]
    push_cast
    rw [Real.log_pow]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have := sum_e_f p hp S hS
  rw [← Nat.cast_sum, this]
  field_simp
end Formalism.BasicNotions
