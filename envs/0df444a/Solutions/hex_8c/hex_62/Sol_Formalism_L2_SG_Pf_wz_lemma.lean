-- Prove2me | solution 1 for Formalism.L2.SG.Pf.wz_lemma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:06:34.393334+00:00
-- url     : https://prove2.me/submissions/880ba4f9-585a-4778-a29c-ef957d09177b

import Mathlib
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Definitions.hex_64.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOp
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
import Definitions.hex_a2.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionB
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped TensorProduct
namespace Formalism.L2.SG.Pf
theorem _root_.solution (γ δ : WithZero (Multiplicative ℤ)) (h : γ < 1) (hδ : ∀ k : ℕ, δ ≤ γ ^ k) : δ = 0 := by
  by_contra hδ0
  obtain ⟨d, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ0
  rcases eq_or_ne γ 0 with hγ | hγ
  · have := hδ 1
    rw [hγ, pow_one] at this
    exact WithZero.coe_ne_zero (le_antisymm this zero_le')
  obtain ⟨t, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  have ht : Multiplicative.toAdd t < 0 := by
    have h1 : t < 1 := by exact_mod_cast h
    exact h1
  have hk := hδ ((-(Multiplicative.toAdd d)).toNat + 1)
  rw [← WithZero.coe_pow, WithZero.coe_le_coe] at hk
  have h2 : Multiplicative.toAdd d ≤ (((-(Multiplicative.toAdd d)).toNat + 1 : ℕ) : ℤ) * Multiplicative.toAdd t := by
    have := Multiplicative.toAdd_le.2 hk
    rwa [toAdd_pow, nsmul_eq_mul] at this
  have h3 : (0 : ℤ) ≤ ((-(Multiplicative.toAdd d)).toNat : ℤ) := Nat.cast_nonneg _
  have h4 : -(Multiplicative.toAdd d) ≤ ((-(Multiplicative.toAdd d)).toNat : ℤ) := Int.self_le_toNat _
  push_cast at h2
  nlinarith
end Formalism.L2.SG.Pf
