-- Prove2me | solution 1 for P2M_GlobalTheory_ProjVar_Var_range___0e169fcd68d2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:39:22.385517+00:00
-- url     : https://prove2.me/submissions/ce05ba49-d21c-4984-af69-e3415b24b0d5

import Mathlib
import Definitions.hex_a2.hex_df.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContractsOfConstant
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.CechPic GlobalTheory.Adelic GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.QCoh
open GlobalTheory GlobalTheory.ProjVar
open GlobalTheory.ProjVar.Var
variable {F : Type} [Field F] (Y : Var F)
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.ProjVar.Var
theorem _root_.solution : Set.range Y.ι =
    ProjectiveSpectrum.zeroLocus (ProjSpace.grading F Y.N) Y.coneIdeal := by
  have h := ((genericPoint_spec Y.X).image Y.ι.continuous).def
  rw [Set.image_univ, Y.ι.isClosedEmbedding.isClosed_range.closure_eq] at h
  refine h.symm.trans ((ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure
    (ProjSpace.grading F Y.N) _).symm.trans ?_)
  exact congrArg (fun J : HomogeneousIdeal (ProjSpace.grading F Y.N) =>
    ProjectiveSpectrum.zeroLocus (ProjSpace.grading F Y.N) J)
      (ProjectiveSpectrum.vanishingIdeal_singleton _)
end GlobalTheory.ProjVar.Var
