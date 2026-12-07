-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnfoldingAlt.TrLevel.prodEquiv_ti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:53:10.557555+00:00
-- url     : https://prove2.me/submissions/a85c6eb9-b861-4203-851c-8009fda6531a

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_84.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenSubgroupTransposeInvCompat
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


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
theorem _root_.solution (x : G3) :
    AdelicGLn.prodEquiv ℚ 3 (ti x) =
      (ti (AdelicGLn.prodEquiv ℚ 3 x).1, ti (AdelicGLn.prodEquiv ℚ 3 x).2) := by
  have h : AdelicGLn.prodEquiv ℚ 3 x⁻¹ = (AdelicGLn.prodEquiv ℚ 3 x)⁻¹ := map_inv _ _
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · refine Matrix.ext fun a b => ?_
    have h1 : ((AdelicGLn.prodEquiv ℚ 3 x)⁻¹).1 b a = ((x⁻¹ : G3) b a).1 := by rw [← h]; rfl
    exact h1.symm
  · refine Matrix.ext fun a b => ?_
    have h1 : ((AdelicGLn.prodEquiv ℚ 3 x)⁻¹).2 b a = ((x⁻¹ : G3) b a).2 := by rw [← h]; rfl
    exact h1.symm
end GlobalTheory.CompanionTheory.UnfoldingAlt.TrLevel
