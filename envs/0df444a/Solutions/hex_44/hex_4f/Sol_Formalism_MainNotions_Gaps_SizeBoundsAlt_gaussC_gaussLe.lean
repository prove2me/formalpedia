-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.SizeBoundsAlt.gaussC_gaussLe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:14:25.305682+00:00
-- url     : https://prove2.me/submissions/c93f8a7f-c94b-4b6d-b161-57257e45c2a9

import Mathlib
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_b5.hex_8b.Def_Formalism_FilteredPoleLength_LocalDescentLevels_InvFromBlocksApplyZero
import Definitions.hex_b9.hex_08.Def_Formalism_PeriodIntegrals_Transference
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_51.hex_a1.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxDet
import Definitions.hex_cc.hex_69.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PairedCharacterCondition
import Definitions.hex_be.hex_9d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LogSupSumLeOfNonvanishingDetLimit
import Theorems.hex_1e.hex_d1.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_val_le_one_iff
import Theorems.hex_7d.hex_36.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_gc_coeff_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.SizeBoundsAlt
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {ι : Type}
namespace Formalism.MainNotions.Gaps.SizeBoundsAlt
theorem _root_.solution {M : Submodule (𝓞 K) V} {ρ : ℕ} {z : Fin ρ → (ι →₀ ℕ) →₀ V} (hz : ∀ k β, z k β ∈ M) :
    GaussLe M z (fun la => (gaussC M z la : ℝ)) := by
  intro la φ hφ β hβ
  have h0 : 0 ≤ vAdd la ((detPoly φ z).coeff β) := (val_le_one_iff la hβ).mp (gc_coeff_int hz la φ hφ β)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
  have hle : gaussC M z la ≤ n := Nat.sInf_le ⟨φ, β, hφ, hβ, hn⟩
  rw [hn]
  show ((gaussC M z la : ℕ) : ℝ) ≤ (((n : ℕ) : ℤ) : ℝ)
  exact_mod_cast hle
end Formalism.MainNotions.Gaps.SizeBoundsAlt
