-- Prove2me | solution 1 for UpperTheory.KN.crisIncl_iB_eq_deRhamIncl_iD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:37:00.751225+00:00
-- url     : https://prove2.me/submissions/76b5b652-4d03-4a9c-8fc1-c7bf2c18021d

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_4a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanOfPowMul
import Definitions.hex_70.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BdRpToBdR
import Definitions.hex_5d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImageDeRhamEqEisensteinPowMulOfComponents
import Definitions.hex_b7.hex_4e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_CrisInclIBEqDeRhamInclID
import Theorems.hex_9a.hex_bc.Thm_GlobalTheory_BKGal_HatVal_iotaO_iSl
import Theorems.hex_82.hex_32.Thm_GlobalTheory_BKGal_HatVal_iotaO_toB
import Theorems.hex_ca.hex_46.Thm_GlobalTheory_BKReal_TwoMaps_iSD_eq_iHat_of_hat
import Theorems.hex_77.hex_e7.Thm_GlobalTheory_BK_Rot_invL
import Theorems.hex_e3.hex_34.Thm_GlobalTheory_BK_hat_coe_Rpi
import Theorems.hex_cd.hex_76.Thm_GlobalTheory_GalStep_hatR_of_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
open GlobalTheory.BKGal.HatVal
open scoped GlobalTheory.BKGal.HatVal
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace _root_.UpperTheory.KN
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (O K : Type) [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] [TameDescentExponentData K l e a] [CompleteSpace K] (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e) (C : GlobalTheory.MemLoc.Core l) (f : ZMod a → invL l (S O K e)),
    iotaO O C (ϖ.iB t K f) = dRO l O (ϖ.iD t K (fun τ => GlobalTheory.GalStep.hatR O (f τ : K⟦X⟧))) := by
  intro l _ a e _ _ O K _ _ _ _ _ _ _ _ _ _ _ t ϖ C f
  have hS : ∀ τ, ϖ.iSD O K (f τ) = ϖ.iHat O K (GlobalTheory.GalStep.hatR O (f τ : K⟦X⟧)) := fun τ => by
    have hm : ((f τ : invL l (S O K e)) : K⟦X⟧) ∈ Rpi O K l e := invL_S_le_Rpi l e (f τ).2
    refine GlobalTheory.BKReal.TwoMaps.iSD_eq_iHat_of_hat l a e O K t ϖ (f τ) _ ?_
    rw [GlobalTheory.GalStep.hatR_of_mem (O := O) hm]
    exact hat_coe_Rpi l e ⟨_, hm⟩
  rw [PiSys.iB, PiSys.iD, glue_apply, glue_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hI : iotaO O C (idem (constB t) τ) = dRO l O (idem (constD t) τ) :=
    iotaO_toB C (constA t (Pi.single τ 1))
  rw [map_mul, hI, iotaO_iSl ϖ C (f τ), hS, map_mul]
end _root_.UpperTheory.KN
