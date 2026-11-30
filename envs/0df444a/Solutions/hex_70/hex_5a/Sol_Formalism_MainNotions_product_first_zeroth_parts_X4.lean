-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.X4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:15:02.943196+00:00
-- url     : https://prove2.me/submissions/8b622d74-a7b2-4e6e-b1ce-43d8b7f47c3c

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_7b.hex_e6.Thm_Formalism_MainNotions_product_first_zeroth_parts_sT_cast
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
open Formalism.LogVandermondeBounds.product_first_zeroth_parts (pair opU opD nmV nmP trV trP opGs opGsStar opFF diaP diaV)
variable (D : D7) (u : D.what₂.Word)
attribute [instance] Unf.LcFin
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
attribute [instance] FreeT.XFin FreeT.act
variable {D u}
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution (h : LevelChainUOperatorCommutation D u) : ∀ i, i < D.R.m → ∀ v, ∀ φ ∈ (D.fm u).Fi i,
    Uop D u (i + 1) v (KT D u i φ) = ((D.mem u).A.T : ℂ) ^ sT D.R • KT D u i (Uop D u i v φ) := by
  intro i hi v φ hφ
  rw [h i hi v φ hφ, ← sT_cast, Real.rpow_natCast]; push_cast; rfl
end Formalism.MainNotions.product_first_zeroth_parts
