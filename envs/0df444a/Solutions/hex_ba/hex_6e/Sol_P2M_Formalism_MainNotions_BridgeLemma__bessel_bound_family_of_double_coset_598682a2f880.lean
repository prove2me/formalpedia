-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__bessel_bound_family_of_double_coset_598682a2f880
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:39:02.573108+00:00
-- url     : https://prove2.me/submissions/5476ca3d-42a4-45de-880b-048e84afeed7

import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_82.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselBoundFamilyOfDoubleCoset
import Theorems.hex_15.hex_90.Thm_P2M_Formalism_MainNotions_BridgeLemma__bessel_bound_of_double_coset_ac81f2545370

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₄
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
namespace Formalism.MainNotions.BridgeLemma₄
theorem _root_.solution (Ch Cg0 Cq : ℝ) (hDD : ∀ Cg ≥ Cg0, FamilyDoubleCosetBesselBound Fm Ch Cg Cq) (hE : ∀ Cg ≥ Cg0, ExtSmF Fm Ch Cg Cq) :
    ∀ Cg ≥ Cg0, ∀ x (i : Fm.Ix x), adm22 (Fm.D x i) Ch Cg Cq :=
  fun Cg hCg x i => bessel_bound_of_double_coset _ _ _ _ (hDD Cg hCg x i) (hE Cg hCg x i)
end Formalism.MainNotions.BridgeLemma₄
