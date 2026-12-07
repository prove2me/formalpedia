-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnfoldingAlt.LiftTV.left_ti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:27:59.49339+00:00
-- url     : https://prove2.me/submissions/69a91b73-2769-4b7d-b552-107eb8507569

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
import Theorems.hex_82.hex_46.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_LiftTV_ti_mul
import Theorems.hex_e9.hex_95.Thm_GlobalTheory_CompanionTheory_TransposeInverse_ti_mul
import Theorems.hex_c1.hex_18.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TiWhit_ti_mul
import Theorems.hex_04.hex_1a.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_Ti_ti_mul
import Theorems.hex_03.hex_9a.Thm_GlobalTheory_T_transposeInv_properties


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
theorem _root_.solution {φ : G3 → ℂ} (h : IsLeftInvariant φ) : IsLeftInvariant (fun g : G3 => φ (ti g)) := by
  intro γ g
  show φ (ti (dia γ * g)) = φ (ti g)
  rw [ti_mul, GlobalTheory.T.transposeInv_properties.2.1 γ]
  exact h (ti γ) (ti g)
end GlobalTheory.CompanionTheory.UnfoldingAlt.LiftTV
