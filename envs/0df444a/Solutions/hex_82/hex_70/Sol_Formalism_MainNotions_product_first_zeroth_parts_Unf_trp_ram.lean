-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.Unf.trp_ram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:58:07.104683+00:00
-- url     : https://prove2.me/submissions/1b39f482-279d-4451-a6f1-f19a9044a03f

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_2b.hex_b0.Thm_Formalism_MainNotions_product_first_zeroth_parts_Unf_ext_Q
import Theorems.hex_8d.hex_d4.Thm_Formalism_MainNotions_product_first_zeroth_parts_Unf_Q_trp
import Theorems.hex_2d.hex_9f.Thm_Formalism_MainNotions_product_first_zeroth_parts_Unf_nmV_zero
import Theorems.hex_00.hex_6f.Thm_Formalism_LogVandermondeBounds_product_first_zeroth_parts_ramified_lattice_operator_identity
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
open Formalism.MainNotions.product_first_zeroth_parts.Unf
variable {i : ℕ} {v : (D.mem u).A.vT} (H : Unf D u i v)
include H
variable {φ : Fn D u i} (hφ : φ ∈ (D.fm u).Fi i) (hN : Nm D u i v φ = 0)
include hφ hN
namespace Formalism.MainNotions.product_first_zeroth_parts.Unf
theorem _root_.solution (hU : Uop D u i v φ ∈ (D.fm u).Fi i) : trp D u i v φ = 0 := by
  apply H.ext_Q; intro Λ x hx; funext y
  rw [H.Q_trp hφ hU Λ hx, ((Formalism.LogVandermondeBounds.product_first_zeroth_parts.ramified_lattice_operator_identity _ _ ℂ).1 _ (H.nmV_zero hφ hN Λ y)).2.1, map_zero]; rfl
end Formalism.MainNotions.product_first_zeroth_parts.Unf
