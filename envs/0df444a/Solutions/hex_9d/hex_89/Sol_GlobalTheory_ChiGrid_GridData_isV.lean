-- Prove2me | solution 1 for GlobalTheory.ChiGrid.GridData.isV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:32:31.266357+00:00
-- url     : https://prove2.me/submissions/fea2b2ed-e54e-4ef8-ba52-45b701570dbf

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_a7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CmHostImaginaryGeneratorNeZero
import Definitions.hex_41.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.ChiGrid
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.SignedHC Formalism.L2.Host Formalism.L2.DIV
variable {T : Type}
open GlobalTheory.ChiGrid.GridData
variable {L : LevCh D T} {sc : Consts} (G : GridData L sc)
namespace GlobalTheory.ChiGrid.GridData
theorem _root_.solution {X : Node} (h : X.InRange D.R.m) (h0 : ∀ j, X ≠ .grid 0 j) : (G.node X).IsV (X.rank D) (X.neg D.R.m) := by
  rcases X with ⟨_ | i, j⟩ | i | _ | j
  · exact absurd rfl (h0 j)
  · exact G.sp.V_is (i + 1) j (by omega) h.1 h.2
  · exact G.sp.P_is i h
  · have := G.sp.P_is D.R.m le_rfl
    rw [Nat.sub_self] at this
    show (G.sp.P D.R.m).IsV (rankP D D.R.m + 0 * (D.R.t + 1)) 0
    rwa [zero_mul, add_zero]
  · exact G.sp.X_is (j + 1) (by omega) h
end GlobalTheory.ChiGrid.GridData
