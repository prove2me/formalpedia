-- Prove2me | solution 1 for GlobalTheory.QCoh.isFiniteLength_sections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:29:59.833316+00:00
-- url     : https://prove2.me/submissions/cd60b26c-af6c-4a3a-b8e4-748520522dbe

import Mathlib
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_dc.hex_26.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthRestrictScalarsEqSumInertiaDegOfSubset
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSmulEqMapOfIsCompactOfIsQuasiSeparated
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Theorems.hex_e3.hex_fd.Thm_GlobalTheory_isFiniteLength_of_isArtinianRing_annihilator
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
theorem _root_.solution (h : suppDim F ≤ 0) {U : X.Opens} (hU : IsAffineOpen U) :
    IsFiniteLength Γ(X, U) Γ(F, U) := by
  have := isLocallyArtinian_annihilatorSheaf h
  have := finite_sections F hU
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let I := annihilatorSheaf F
  have : IsArtinianRing Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U) :=
    IsLocallyArtinian.isArtinianRing_presheaf_obj ⟨_, hU.preimage I.subschemeι⟩
  have : IsArtinianRing (Γ(X, U) ⧸ Module.annihilator Γ(X, U) Γ(F, U)) :=
    ((Ideal.quotEquivOfEq (I.ker_subschemeι_app ⟨U, hU⟩).symm).trans
      (RingHom.quotientKerEquivOfSurjective
        (I.subschemeι_app_surjective ⟨U, hU⟩))).symm.isArtinianRing
  exact isFiniteLength_of_isArtinianRing_annihilator
end QCoh
end GlobalTheory
