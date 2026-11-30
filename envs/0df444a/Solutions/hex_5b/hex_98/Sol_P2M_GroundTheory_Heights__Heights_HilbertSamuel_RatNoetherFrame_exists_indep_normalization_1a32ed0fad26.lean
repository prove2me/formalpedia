-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatNoetherFrame_exists_indep_normalization_1a32ed0fad26
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:54:41.079768+00:00
-- url     : https://prove2.me/submissions/507e0369-364e-4338-bd2f-be3fe5aca0cf

import Mathlib
import Definitions.hex_8e.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRatNoetherFrame
import Definitions.hex_e8.hex_8e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodA
import Definitions.hex_8e.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodB
import Definitions.hex_0b.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodE
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_d6.hex_f6.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IntToRat
import Definitions.hex_2e.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRatNoetherFrame
import Theorems.hex_ef.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatNoetherFrame_exists_intOver_start_9f619e5bed71
import Theorems.hex_7c.hex_57.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatNoetherFrame_algebraicIndependent_of_minimal_96dd6f989854

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.RatNoetherFrame
variable {k : Type*} [Field k] {R : Type*} [CommRing R] [Algebra k R] {J : Type*} [Fintype J]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.RatNoetherFrame
theorem _root_.solution [Infinite k] (hinj : Function.Injective (algebraMap k R)) (v : J → R) :
    ∃ r, ∃ L : Fin r → J → k, AlgebraicIndependent k (forms v L) ∧ ∀ t, IntOver k (forms v L) (v t) := by
  classical
  have hex := exists_intOver_start (k := k) v
  obtain ⟨L, hL⟩ := Nat.find_spec hex
  exact ⟨_, L, algebraicIndependent_of_minimal hinj v _ L hL
    fun r' hr' L' hL' => Nat.find_min hex hr' ⟨L', hL'⟩, hL⟩
end GroundTheory.Heights₂.Heights.HilbertSamuel.RatNoetherFrame
