-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TowerOfTest.not_splitOver_complex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:53:45.681929+00:00
-- url     : https://prove2.me/submissions/0383569b-04a8-4867-ba8c-f638bd01664c

import Mathlib
import Definitions.hex_42.hex_ab.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SplitComps
import Definitions.hex_7c.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializes
import Definitions.hex_ae.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SplitCompsOfIsTowerOf
import Theorems.hex_d8.hex_e1.Thm_GlobalTheory_CompanionTheory_Ar_TowerOfTest_splitOver_field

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
theorem _root_.solution : ¬ SplitOver (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℂ))) (RingHom.id ℚ) := by
  rw [splitOver_field]
  intro h
  have hI : IsAlgebraic ℤ Complex.I := by
    refine ⟨Polynomial.X ^ 2 + 1, ?_, by simp⟩
    exact (Polynomial.monic_X_pow_add_C (1 : ℤ) two_ne_zero).ne_zero
  obtain ⟨b, hb⟩ := h _ hI
  have := congrArg Complex.im hb
  simp at this
end GlobalTheory.CompanionTheory.Ar.TowerOfTest
