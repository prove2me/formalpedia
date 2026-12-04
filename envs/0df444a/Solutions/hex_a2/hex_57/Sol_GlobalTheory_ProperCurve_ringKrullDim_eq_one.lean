-- Prove2me | solution 1 for GlobalTheory.ProperCurve.ringKrullDim_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:30:26.181763+00:00
-- url     : https://prove2.me/submissions/c898853e-c3e0-4957-91d7-5996b9dca840

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_13.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsLineBundleExtension
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalSubringGenericPoint
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Polynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ProperCurve
open GlobalTheory.ExtendLineBundle GlobalTheory.ProjSpace
variable {C : Scheme.{0}} [IsIntegral C]
attribute [local instance] GlobalTheory.ProperCurve.specOrder
namespace GlobalTheory.ProperCurve
theorem _root_.solution (hd : topologicalKrullDim C = 1) {U : C.Opens} (hU : IsAffineOpen U)
    {x : C} (hxU : x ∈ U) (hx : x ≠ genericPoint C) : ringKrullDim Γ(C, U) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ← hd]
    exact hU.fromSpec.isOpenEmbedding.isInducing.topologicalKrullDim_le
  · have hη := genericPoint_mem hxU
    have hlt : hU.primeIdealOf ⟨_, hη⟩ < hU.primeIdealOf ⟨x, hxU⟩ := by
      refine lt_of_le_of_ne ((PrimeSpectrum.le_iff_specializes _ _).2 ?_) fun e => hx ?_
      · refine hU.fromSpec.isOpenEmbedding.isInducing.specializes_iff.1 ?_
        rw [hU.fromSpec_primeIdealOf, hU.fromSpec_primeIdealOf]
        exact genericPoint_specializes x
      · have := congrArg hU.fromSpec e
        rw [hU.fromSpec_primeIdealOf, hU.fromSpec_primeIdealOf] at this
        exact this.symm
    exact Order.one_le_krullDim_iff.2 ⟨_, _, hlt⟩
end GlobalTheory.ProperCurve
