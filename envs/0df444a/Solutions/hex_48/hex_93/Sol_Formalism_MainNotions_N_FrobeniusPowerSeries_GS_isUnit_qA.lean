-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.GS.isUnit_qA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T10:08:56.936453+00:00
-- url     : https://prove2.me/submissions/6d5742a3-bb13-4695-bc3f-eea58a726346

import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_70.hex_c3.Def_Formalism_SharpRestriction_LevelLetterCocycles_ConstantCoeffAlgHom
import Definitions.hex_c1.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaPi0EqPi0MulUnit
import Theorems.hex_58.hex_c0.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_isUnit_p_add
import Theorems.hex_98.hex_ac.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_isUnit____b36b6b6d04ad
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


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
theorem _root_.solution (hR : RD W) : IsUnit (algebraMap (LetA O n) W.EE (qA W)) := by
  obtain ⟨u, hu⟩ := isUnit_π₀ hR
  have e : algebraMap (LetA O n) W.EE (qA W) =
      (u : W.EE) * (((PD.p : ℕ) : W.EE) * ((u⁻¹ : W.EEˣ) : W.EE) + 1) := by
    rw [mul_add, mul_one, mul_left_comm, Units.mul_inv, mul_one, hu, qA, lA, map_add, map_natCast,
      add_comm]
  rw [e]
  exact u.isUnit.mul (isUnit_p_add W _)
end Formalism.MainNotions.N.FrobeniusPowerSeries.GS
