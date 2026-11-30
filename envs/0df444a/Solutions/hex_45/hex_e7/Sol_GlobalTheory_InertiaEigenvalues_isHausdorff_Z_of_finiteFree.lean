-- Prove2me | solution 1 for GlobalTheory.InertiaEigenvalues.isHausdorff_Z_of_finiteFree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T18:00:16.841224+00:00
-- url     : https://prove2.me/submissions/3e49e921-ee41-49d8-80e8-eae2b58ae85a

import Mathlib
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
import Definitions.hex_90.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsHausdorffInvariantsQuotientOfFiniteFree
import Theorems.hex_e3.hex_71.Thm_GlobalTheory_InertiaEigenvalues_FreeHausdorff_isHausdorff_ring
import Theorems.hex_63.hex_51.Thm_GlobalTheory_InertiaEigenvalues_FreeHausdorff_isHausdorff_of_free

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.InertiaEigenvalues
open PowerSeries GlobalTheory.BK
namespace GlobalTheory.InertiaEigenvalues
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] (η H : ℕ) (D : BKDat O K l e a ι η H), GlobalTheory.IndefiniteRowSideFullHecke.ImagePolynomialAction.FiniteFree D → IsHausdorff (Ideal.span {(l : O)}) D.Z := by
  intro O K _ _ _ _ _ _ l e a ι _ _ _ _ _ _ _ η H D hD
  haveI : Module.Free O D.Z := hD.1
  haveI : IsHausdorff (Ideal.span {(l : O)}) O :=
    FreeHausdorff.isHausdorff_ring (K := K) (norm_l_lt_one (K := K) l)
  exact FreeHausdorff.isHausdorff_of_free _
end GlobalTheory.InertiaEigenvalues
