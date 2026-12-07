-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSCoord.coord_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:11:52.687011+00:00
-- url     : https://prove2.me/submissions/16cbe89d-442b-4330-b0b5-5aa21b697f90

import Mathlib
import Definitions.hex_de.hex_cc.Def_GroundTheory_AutomorphicForms_HaarSK
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_15.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingBottomRowOrbits
import Theorems.hex_60.hex_8d.Thm_GlobalTheory_CompanionTheory_RSCoord_coord_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact adelicBorel)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSCoord
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.RSCoord
theorem _root_.solution : Ad3.R.G2a := by
  intro μ 𝓕 mK 𝓓 h
  haveI := h.haar
  haveI := h.right
  haveI := h.haarK
  haveI := h.probK
  exact coord_of μ mK
end GlobalTheory.CompanionTheory.RSCoord
