-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_UnfoldingAlt_LiftTV_U__tr_cb674b007cdc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:11:44.483476+00:00
-- url     : https://prove2.me/submissions/b1b3eae4-80f5-4df7-87b1-4bf033d3977b

import Mathlib
import Definitions.hex_21.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSpaceTransposeInverseStatement
import Definitions.hex_32.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchSmoothCompTransposeInvStatement
import Definitions.hex_b5.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieActionCompTransposeInvStatement
import Definitions.hex_d2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModerateGrowthCompTransposeInvStatement
import Definitions.hex_22.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalCompTransposeInvStatement
import Definitions.hex_94.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerCompTransposeInvStatement
import Definitions.hex_e2.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTransformPropertiesStatement
import Definitions.hex_78.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransposeInvPropertiesStatement
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_ca.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransposeInverseLiftArchimedeanSmooth
import Theorems.hex_c6.hex_70.Thm_P2M_GlobalTheory_CompanionTheory_UnfoldingAlt_LiftTV_U__e_0503c344bdeb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt GlobalTheory.CompanionTheory.UnfoldingAlt.LiftTV
namespace GlobalTheory.CompanionTheory.UnfoldingAlt.LiftTV
theorem _root_.solution {V : Submodule ℂ (G3 → ℂ)} (U : V →ₗ[ℂ] archSmooth ℚ 3) (W : V) (h : tr W.1 ∈ tV V) :
    U' U ⟨tr W.1, h⟩ = S (U W) :=
  U'_e U W
end GlobalTheory.CompanionTheory.UnfoldingAlt.LiftTV
