-- Prove2me | solution 1 for GlobalTheory.QCoh.isFiniteLength_stalk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:42:18.673987+00:00
-- url     : https://prove2.me/submissions/d3a7e507-cfed-412c-8ec7-51af61351b5a

import Mathlib
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_dc.hex_26.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthRestrictScalarsEqSumInertiaDegOfSubset
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSmulEqMapOfIsCompactOfIsQuasiSeparated
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Theorems.hex_9a.hex_ca.Thm_GlobalTheory_QCoh_isFiniteLength_sections
import Theorems.hex_d3.hex_86.Thm_GlobalTheory_QCoh_isLocalizedModule_germLinear
import Theorems.hex_5c.hex_9c.Thm_GlobalTheory_length_eq_length_localizedModule
import Theorems.hex_ea.hex_e6.Thm_GlobalTheory_length_localizedModule_atPrime_le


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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh
universe u v
open GlobalTheory
variable {X : Scheme.{u}} {F : X.Modules}
variable (R : Type v) [CommRing R] [Algebra R Γ(X, ⊤)]
variable [IsLocallyNoetherian X] [IsFiniteQC F]
namespace GlobalTheory
namespace QCoh
theorem _root_.solution (h : suppDim F ≤ 0) (x : X) :
    IsFiniteLength (X.presheaf.stalk x) (F.presheaf.stalk x :) := by
  obtain ⟨U, hU, hx⟩ := exists_affine_mem x
  obtain ⟨x, rfl⟩ : ∃ x' : U, x' = x := ⟨⟨x, hx⟩, rfl⟩
  have := hU.isLocalization_stalk x
  have := isLocalizedModule_germLinear F hU x
  have hl := isFiniteLength_sections h hU
  rw [← Module.length_ne_top_iff,
    length_eq_length_localizedModule (hU.primeIdealOf x).asIdeal.primeCompl _ (germLinear F x)]
  exact ne_top_of_le_ne_top (Module.length_ne_top_iff.2 hl)
    (length_localizedModule_atPrime_le _ hl)
end QCoh
end GlobalTheory
