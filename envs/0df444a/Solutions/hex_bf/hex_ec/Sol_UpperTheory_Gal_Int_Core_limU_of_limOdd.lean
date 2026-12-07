-- Prove2me | solution 1 for UpperTheory.Gal.Int.Core.limU_of_limOdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:36:57.218713+00:00
-- url     : https://prove2.me/submissions/1b7aea4b-31aa-45a3-91b5-74c1eace1f0e

import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRegAlgTwistOfHalfIntegral
import Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HasLevelOffOf
import Definitions.hex_e5.hex_b5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_AllCoreOf
import Definitions.hex_ff.hex_01.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_ThreeApartOf
import Definitions.hex_86.hex_36.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_CrystallineDescent_LimOddOfLimWU3
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.CongL GlobalTheory.RealGal
open UpperTheory.V.Af (FrobEig algSat RepIso)
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Int UpperTheory.Gal.Int.Core
namespace UpperTheory.Gal.Int.Core
theorem _root_.solution (hC : GlobalTheory.CongPhi.ClosedPhi) (h : LimOdd) : LimU := by
  intro E Ω _ _ _ _ _ _ l _ ι a ha d hd T hT U hU w₀ v' h1 h2 h3 h4 h5
  obtain ⟨r, hc, hs, f1, f2, f3⟩ := h E Ω l ι a ha d hd T hT U hU w₀ v' h1 h2 h3 h4 h5
  refine ⟨r, hc, hs, f1, f2, fun w hw a1 a2 B hB P AI ht A hA O _ _ _ Bw hBw σ n => ?_⟩
  obtain ⟨C, J, hCJ, hJ⟩ := f3 w hw a1 a2 B hB P AI ht A hA O Bw hBw σ
  have := hC E Ω l ι a ha.pos P AI ht w A hA O Bw hBw J r hc hs C hCJ σ _ hJ n
  rwa [RingEquiv.apply_symm_apply] at this
end UpperTheory.Gal.Int.Core
