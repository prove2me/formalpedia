-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HyperbolicDecompositionLaw.stabilizer_image_hyperbolic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T13:18:31.866718+00:00
-- url     : https://prove2.me/submissions/fc668b86-b079-44c2-af9b-98ddf7f428b3

import Mathlib
import Definitions.hex_4f.hex_7d.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SphericalSplitting_SphericalEisensteinGrowth
import Definitions.hex_a2.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabilizerImageNoDualComponent
import Theorems.hex_9f.hex_e6.Thm_GlobalTheory_CompanionTheory_HyperbolicDecompositionLaw_stabilizer_image_no_dual_component
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.RegSW PositivityTheory.RegularEisensteinLemmas
open GlobalTheory.Core.Rk.SWLaw (zeroSp)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HyperbolicDecompositionLaw
variable {D : D7} {T T₀ T' : HSp D} {r : ℕ}
namespace GlobalTheory.CompanionTheory.HyperbolicDecompositionLaw
theorem _root_.solution (d : HypDec T T₀ r) (p : stab d) :
    mt T p ⬝ d.j0 = d.jX ⬝ (d.pX ⬝ (mt T p ⬝ d.j0)) + d.j0 ⬝ (d.p0 ⬝ (mt T p ⬝ d.j0)) := by
  have h : (d.jX ⬝ d.pX + d.j0 ⬝ d.p0 + d.jY ⬝ d.pY) ⬝ (mt T p ⬝ d.j0) = mt T p ⬝ d.j0 := by
    rw [d.sum_eq_one, Matrix.one_mul]
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc d.jX, Matrix.mul_assoc d.j0, Matrix.mul_assoc d.jY, stabilizer_image_no_dual_component,
    Matrix.mul_zero, add_zero] at h
  exact h.symm
end GlobalTheory.CompanionTheory.HyperbolicDecompositionLaw
