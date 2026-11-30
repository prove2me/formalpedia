-- Prove2me | solution 1 for GlobalTheory.CompareInert.Wp_subset_Wfrac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:33:21.230926+00:00
-- url     : https://prove2.me/submissions/97911bcf-aed0-4200-89f2-477603546dec

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_60.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoeffRenameEquiv
import Definitions.hex_22.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralSubst
import Definitions.hex_c3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPowDivFactorialLe
import Definitions.hex_d1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimeOfLiesOver
import Definitions.hex_20.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DatumCurveIntegralUnitDiscModel
import Definitions.hex_cb.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralWOfMulEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Classical
open GlobalTheory.IndefiniteRowSideFullHecke
open GlobalTheory GlobalTheory.CompareInert
open Formalism.MainNotions.GL3Theta
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompareInert
theorem _root_.solution {x : ℂ_[l]} (hx : x ∈ Wp l) : x ∈ product_zeroth_first_parts.Wfrac l := by
  refine closure_mono (s := ((Subring.closure {ζ : ℂ_[l] | ∃ n : ℕ, 0 < n ∧ Nat.Coprime n l ∧ ζ ^ n = 1} : Subring ℂ_[l]) : Set ℂ_[l])) ?_ hx
  intro y hy
  have hle : Subring.closure {ζ : ℂ_[l] | ∃ n : ℕ, 0 < n ∧ Nat.Coprime n l ∧ ζ ^ n = 1} ≤
      (Algebra.adjoin ℚ_[l] (product_zeroth_first_parts.rootsPrimeTo l)).toSubring :=
    Subring.closure_le.2 fun ζ hζ => Algebra.subset_adjoin hζ
  exact hle hy
end GlobalTheory.CompareInert
