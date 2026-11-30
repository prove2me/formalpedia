-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.Unf.UD_ram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:53:38.52223+00:00
-- url     : https://prove2.me/submissions/5887f633-f41a-40e4-a774-a0d6b1675d6e

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_a0.hex_58.Thm_Formalism_MainNotions_product_first_zeroth_parts_Unf_ext_P
import Theorems.hex_99.hex_12.Thm_Formalism_MainNotions_product_first_zeroth_parts_two_le_N
import Theorems.hex_87.hex_66.Thm_Formalism_MainNotions_product_first_zeroth_parts_Unf_cardC
import Theorems.hex_23.hex_06.Thm_Formalism_MainNotions_product_first_zeroth_parts_Unf_P_UD
import Theorems.hex_90.hex_c5.Thm_Formalism_MainNotions_product_first_zeroth_parts_Unf_nmP_eq_zero_of_ne_zero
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
theorem _root_.solution (hD : Dop D u i v φ ∈ (D.fm u).Fi i) :
    Uop D u i v (Dop D u i v φ) = ((D.mem u).A.T : ℂ) ^ (D.R.N i - 1) • φ := by
  apply H.ext_P; intro Λ f hf; funext y
  rw [H.P_UD hφ hD Λ hf,
    ((Formalism.LogVandermondeBounds.product_first_zeroth_parts.ramified_lattice_operator_identity _ _ ℂ).2 _ (H.nmP_eq_zero_of_ne_zero hφ hN Λ y)).2.2 (two_le_N D.R i) f hf, map_smul, cardC]
  rfl
end Formalism.MainNotions.product_first_zeroth_parts.Unf
