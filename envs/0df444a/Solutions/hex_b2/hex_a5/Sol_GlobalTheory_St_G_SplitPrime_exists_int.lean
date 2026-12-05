-- Prove2me | solution 1 for GlobalTheory.St.G.SplitPrime.exists_int
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:27:26.292524+00:00
-- url     : https://prove2.me/submissions/f3792ecb-03f0-490a-bc40-c2e7fb3babe1

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_03.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmFieldSplitCompletelyPlaceStructure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.SplitPrime
open Formalism.MainNotions.Gaps.LevGap Formalism.MainNotions.Gaps.LG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution (y : 𝓞 E) (hy : ∃ b, algebraMap F E b = (y : E)) :
    ∃ b : 𝓞 F, algebraMap (𝓞 F) (𝓞 E) b = y := by
  obtain ⟨b, hb⟩ := hy
  have hint : IsIntegral ℤ b := by
    have h1 : IsIntegral ℤ (algebraMap F E b) := hb ▸ RingOfIntegers.isIntegral_coe y
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ F E) (algebraMap F E).injective).mp h1
  refine ⟨⟨b, hint⟩, ?_⟩
  apply RingOfIntegers.ext
  exact hb
