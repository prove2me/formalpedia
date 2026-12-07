-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnfoldingAlt.TrLevel.ti_finEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:53:04.201062+00:00
-- url     : https://prove2.me/submissions/af0c01fe-539c-4cb7-a761-ce69b572ca99

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_84.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenSubgroupTransposeInvCompat
import Theorems.hex_f8.hex_eb.Thm_P2M_GlobalTheory_CompanionTheory_UnfoldingAlt_TrLevel_ti_one__a997a97cec38
import Theorems.hex_5d.hex_7e.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TrLevel_prodEquiv_ti
import Theorems.hex_f3.hex_be.Thm_GroundTheory_Automorphic_AutomorphicForm_prodEquiv_finEmb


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
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt GlobalTheory.CompanionTheory.UnfoldingAlt.TrLevel
namespace GlobalTheory.CompanionTheory.UnfoldingAlt.TrLevel
theorem _root_.solution (u : AdelicGLn.FiniteAdelicGL ℚ 3) :
    ti (finEmb ℚ 3 u) = finEmb ℚ 3 (ti u) := by
  apply (AdelicGLn.prodEquiv ℚ 3).injective
  rw [prodEquiv_ti, prodEquiv_finEmb, prodEquiv_finEmb, ti_one']
end GlobalTheory.CompanionTheory.UnfoldingAlt.TrLevel
