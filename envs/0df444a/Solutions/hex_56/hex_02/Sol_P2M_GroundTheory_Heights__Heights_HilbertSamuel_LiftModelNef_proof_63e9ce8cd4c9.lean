-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModelNef_proof_63e9ce8cd4c9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:42:39.346418+00:00
-- url     : https://prove2.me/submissions/f8c02da3-fbe2-49e8-835f-771fce157ac4

import Mathlib
import Definitions.hex_96.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftSpread
import Definitions.hex_1c.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftAtPrime
import Definitions.hex_ac.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModelNef
import Definitions.hex_60.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModelGen
import Definitions.hex_28.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftBirationalAmple
import Definitions.hex_e2.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothMetricOfIsSmoothHerm
import Definitions.hex_dd.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftModel
import Theorems.hex_96.hex_31.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_birational_of_subfamily_f5d2b95f1019
import Theorems.hex_10.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_isProjVarF_genIdeal_237952c5d47c
import Theorems.hex_74.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_core_b2343b9f979f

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace LiftModelNef
theorem _root_.solution (hKA : KH.KAmpStatement) (hS : LiftSpread.Statement) (hA : LiftAtPrime.Statement)
    (hB : LiftBirationalNef.Statement) : LiftModelNef.Statement := by
  intro K _ _ ι _ _ Ω _ _ y D α b a₀ I hI hV hbir hnef hb ha₀ hF
  classical
  have hQ : KH.AmpleV ℚ (KH.genIdeal y) (b • α + fun _ => (a₀ : ℤ)) :=
    hKA ℚ K ι I (KH.genIdeal y) D α b a₀ hI (LiftModel.isProjVarF_genIdeal hV) hnef hb ha₀
  obtain ⟨q₁, m, t₁, hq₁, hm, h₁⟩ := hS K ι Ω y D _ hV hQ
  have hP := fun p (hp : p ∈ m.primeFactors) =>
    hA K ι Ω y D _ p hV (Nat.prime_of_mem_primeFactors hp) (hF p (Nat.prime_of_mem_primeFactors hp))
  choose! qP tP hqP hP using hP
  obtain ⟨q₃, t₃, hq₃, h₃⟩ := hB K ι Ω y D α b a₀ I hI hV hbir hnef hb ha₀
  obtain ⟨a, F, ha, hmem, hgen, r, x₃, hx₃F, hbir₃⟩ :=
    LiftModel.core y _ (fun r x => Birational (fun p : Σ _ : Unit, Fin r => x p.2)) hq₁ hm h₁ qP tP hqP hP hq₃ h₃
  exact ⟨a, {x // x ∈ F}, inferInstance, Subtype.val, ha, fun j => hmem j j.2, hgen,
    LiftModel.birational_of_subfamily x₃ F hx₃F hbir₃⟩
end LiftModelNef
end GroundTheory.Heights₂.Heights.HilbertSamuel
