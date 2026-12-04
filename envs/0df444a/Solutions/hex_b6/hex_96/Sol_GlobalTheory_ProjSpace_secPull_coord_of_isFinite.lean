-- Prove2me | solution 1 for GlobalTheory.ProjSpace.secPull_coord_of_isFinite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:13:53.074354+00:00
-- url     : https://prove2.me/submissions/1a88f063-d180-4906-b8ef-eb9abba6cebe

import Mathlib
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_42.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqSecHomSecToPow
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_c4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CubeComplexGradedModuleExactAtOfLargeDegree
import Definitions.hex_4b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FiniteGrCechHomology
import Definitions.hex_d8.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_VeryAmpleCompactQuasiSeparatedAffineCharts
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_8d.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemSaturationOfPowSmulMem
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_77.hex_d2.Thm_GlobalTheory_ProjSpace_iSup_nonzeroLocus_coord
import Theorems.hex_d5.hex_6d.Thm_GlobalTheory_ProjSpace_toProj_secPull_coord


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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Filter DirectSum
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB (resG_resG resG_self)
open GlobalTheory.ProjSpace (secRatio)
open GlobalTheory
open QCoh Twist ProjSpace CechPic
variable {R : Type} [CommRing R] {X : Scheme.{0}} [Algebra R Γ(X, ⊤)] {f : X ⟶ Sp R}
  (hf : ∀ r, algebraMap R Γ(X, ⊤) r = f.appTop ((Scheme.ΓSpecIso (.of R)).inv r))
include hf
namespace GlobalTheory
namespace ProjSpace
theorem _root_.solution {N : ℕ} (φ : X ⟶ PSpace R N) [IsFinite φ]
    (hφ : φ ≫ PSpace.str R N = f) :
    ⨆ i, nonzeroLocus (secPull (coord R N i) φ) = ⊤ ∧
      ∀ i, IsAffineOpen (nonzeroLocus (secPull (coord R N i) φ)) ∧
        (ratioEval R (fun j => secPull (coord R N j) φ) i).Finite := by
  subst hφ
  have hs := iSup_nonzeroLocus_secPull (iSup_nonzeroLocus_coord R N) φ
  exact ⟨hs, (isFinite_toProj_iff _ _ hs hf).1 (by rwa [toProj_secPull_coord])⟩
end ProjSpace
end GlobalTheory
