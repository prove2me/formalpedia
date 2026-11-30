-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.seg_SyS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:59:51.461064+00:00
-- url     : https://prove2.me/submissions/52090371-f17b-4c1d-88da-320e7b479c0a

import Definitions.hex_95.hex_e5.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_LeviInductionForms
import Definitions.hex_ad.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ExistsPolFamilyOfMemGenOfVsDegLe
import Theorems.hex_2b.hex_8f.Thm_Formalism_MainNotions_Pf14_xx_span_MGen0
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d5.hex_c5.Thm_Formalism_MainNotions_G_symbolGeneratorData_SyS_of_span
import Theorems.hex_a8.hex_1f.Thm_Formalism_MainNotions_Pf14_xx_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
variable {p n' r K : ℕ} [Fact p.Prime] [NeZero n'] [NeZero r] [NeZero K] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra (WF p n') O] (X : Ctx p n' r K O)
local notation "PP" => MvPolynomial (TV n' (r + K)) (KK O)
namespace Formalism.MainNotions.Pf14
theorem _root_.solution (hW1 : GeneratorSpanInclusion) (hW2 : GeneratorImageIsSymbol) (j : ℤ) (mg : ℤ → ℤ) (th o : ℤ → ℝ) (hmg : ∀ x, 0 ≤ mg x)
    {x : SegRing O r K} (hx : x ∈ XX' O r K X.Fr j mg th o) :
    MvPolynomial.map (algebraMap O (KK O)) (phSeg O K p X.Fr j x) ∈ X.SyS := by
  have h1 := xx_span_MGen0 X.Fr j th o (xx_mono X.Fr j mg th o hmg hx)
  have h2 : x ∈ Submodule.span O (PGen X.Fr j O K) :=
    (Submodule.span_le.2 fun P hP => hW1 p n' r K O X j P hP) h1
  exact SyS_of_span X hW2 j h2
end Formalism.MainNotions.Pf14
