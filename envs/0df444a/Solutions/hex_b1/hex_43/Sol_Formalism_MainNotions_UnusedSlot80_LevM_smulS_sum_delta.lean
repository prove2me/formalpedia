-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LevM.smulS_sum_delta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:14:25.866544+00:00
-- url     : https://prove2.me/submissions/23b6cac8-ea72-4181-87f0-070368fdd3e6

import Definitions.hex_91.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelOneUniformizerCoeffVanish
import Definitions.hex_59.hex_f1.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfLevelZeroParts
import Definitions.hex_67.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelSeriesFirstFactorOrderOne
import Theorems.hex_28.hex_b5.Thm_Formalism_MainNotions_UnusedSlot80_LevM_LB_delta
import Theorems.hex_d1.hex_08.Thm_Formalism_MainNotions_UnusedSlot80_LevM_smulS_delta
import Theorems.hex_74.hex_33.Thm_Formalism_MainNotions_UnusedSlot80_LevM_smulS_sum
import Theorems.hex_41.hex_54.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_LB_smulS
import Theorems.hex_dc.hex_dc.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevM
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Pv.LocalLengthBound.Ser TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} {W : LocWach PD LL O v n}
variable {levB : ∀ T : LocLat G Qp LL O, ZMod n → LL → ↥(W.N T) →+ (ℤ → T.V ⊗[Qp] B)}
variable [IsDomain O]
variable {V : Type} [AddCommGroup V] [Module LL V]
omit [IsDomain O]
namespace Formalism.MainNotions.UnusedSlot80.LevM
theorem _root_.solution {d : ℕ} (g : PowerSeries LL) (G : Fin d → PowerSeries LL) (vv : Fin d → V) (r : ℤ) :
    smulS g (fun k => ∑ j, smulS (G j) (fun k : ℤ => if k = 0 then vv j else 0) k) r =
      ∑ j, (if 0 ≤ r then PowerSeries.coeff r.toNat (g * G j) else 0) • vv j := by
  rw [smulS_sum Finset.univ _ (fun j => LB_smulS (LB_delta (vv j)) (G j)) g]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smulS_mul (LB_delta (vv j)), smulS_delta]
end Formalism.MainNotions.UnusedSlot80.LevM
