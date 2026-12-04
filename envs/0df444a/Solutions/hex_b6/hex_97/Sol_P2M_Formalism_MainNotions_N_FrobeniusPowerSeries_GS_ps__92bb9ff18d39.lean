-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_ps__92bb9ff18d39
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:13:33.516534+00:00
-- url     : https://prove2.me/submissions/6d8e7c62-9335-46d9-8b27-982470d5d9cb

import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_70.hex_c3.Def_Formalism_SharpRestriction_LevelLetterCocycles_ConstantCoeffAlgHom
import Definitions.hex_c1.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaPi0EqPi0MulUnit
import Theorems.hex_42.hex_56.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS__pow__A_688e118f6205
import Theorems.hex_bf.hex_b7.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS__pow_mem_5da806aa3c9a
import Theorems.hex_5a.hex_18.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_quot_mem
import Theorems.hex_98.hex_ac.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_isUnit____b36b6b6d04ad
import Theorems.hex_fd.hex_cd.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_gamma_pi0_eq_pi0_mul_unit
import Theorems.hex_91.hex_9b.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS____dvd__pow_629b15d2f613
import Theorems.hex_90.hex_7b.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS__qA_398990d6c09b
import Theorems.hex_1d.hex_43.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_exists_inverse_in_S1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.GS
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
variable {W}
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.GS
theorem _root_.solution (hR : RD W) (t : ℕ) :
    ∃ r ∈ S1 W, ∃ r' ∈ S1 W, r * r' = 1 ∧ W.γA W.gam (ps W t) = r * ps W t := by
  obtain ⟨w, hwΔ, hw⟩ := gamma_pi0_eq_pi0_mul_unit hR
  obtain ⟨a, ha⟩ := π₀_dvd_φpow hR t
  have hyΔ : (W.φA ^ t) (w : LetA O n) * a ∈ W.AΔ := by
    refine quot_mem W (π₀_mem W) (isUnit_π₀ hR) ?_
    have : W.π₀ * ((W.φA ^ t) (w : LetA O n) * a) =
        (W.φA ^ t) (w : LetA O n) * (W.φA ^ t) W.π₀ := by rw [ha]; ring
    rw [this]
    exact W.AΔ.mul_mem (φpow_mem W _ hwΔ) (φpow_mem W _ (π₀_mem W))
  have hS : 1 + W.π₀ * ((W.φA ^ t) (w : LetA O n) * a) ∈ S1 W := ⟨_, hyΔ, rfl⟩
  obtain ⟨r', hr', hrr⟩ := exists_inverse_in_S1 hR hS
  refine ⟨_, hS, r', hr', hrr, ?_⟩
  show W.γA W.gam ((W.φA ^ t) (qA W)) = _ * (W.φA ^ t) (qA W)
  rw [← φpow_γA, γqA hw, map_mul, map_add, map_one, map_mul, ha]
  ring
end Formalism.MainNotions.N.FrobeniusPowerSeries.GS
