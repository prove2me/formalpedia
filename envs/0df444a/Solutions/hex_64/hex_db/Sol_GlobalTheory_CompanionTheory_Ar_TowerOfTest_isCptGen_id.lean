-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TowerOfTest.isCptGen_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:02:20.189131+00:00
-- url     : https://prove2.me/submissions/2bcef2bd-5bb8-469f-a7dd-0e58b1cd1670

import Mathlib
import Definitions.hex_42.hex_ab.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SplitComps
import Definitions.hex_7c.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializes
import Definitions.hex_ae.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SplitCompsOfIsTowerOf
import Theorems.hex_7d.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_TowerOfTest_spec_inj
import Theorems.hex_9e.hex_43.Thm_GlobalTheory_CompanionTheory_Ar_CptInh_spec_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TowerOfTest
open AlgebraicGeometry CategoryTheory Limits NumberField GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
namespace GlobalTheory.CompanionTheory.Ar.TowerOfTest
theorem _root_.solution (K : Type) [Field K] : IsCptGen (𝟙 (Spec (CommRingCat.of K))) := by
  have hb : Function.Bijective (Scheme.stalkClosedPointTo (𝟙 (Spec (CommRingCat.of K)))).hom :=
    (ConcreteCategory.isIso_iff_bijective _).1 (by
      unfold Scheme.stalkClosedPointTo
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ (by erw [Scheme.Hom.stalkMap_id]; exact IsIso.id _) inferInstance)
  exact ⟨hb, fun p => hb.1.comp (CptInh.spec_inj _ p.2)⟩
end GlobalTheory.CompanionTheory.Ar.TowerOfTest
