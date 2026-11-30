-- Prove2me | solution 1 for GlobalTheory.HOneTwoLevel.l_mem_max
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T06:31:36.496756+00:00
-- url     : https://prove2.me/submissions/10144236-1202-4bbb-bc68-0dafa989af71

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_c6.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalCohomologyVanishesTameInertiaNoFixedStatement
import Definitions.hex_0a.hex_47.Def_Formalism_SharpRestriction_LevelLetterCocycles_CohomologyScalarsVanish_PfCohScalarsVanish
import Definitions.hex_2b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_H1H2LocalDuality
import Theorems.hex_02.hex_af.Thm_Formalism_ResultantValuation_ParabolicCounting_smul_def


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HOneTwoLevel
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition Topology
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
namespace GlobalTheory.HOneTwoLevel
theorem _root_.solution (N : NData R H what₂) (i : N.Loc) :
    ((N.l i : ℕ) : N.O i) ∈ IsLocalRing.maximalIdeal (N.O i) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have hl : ((N.l i : ℕ) : ℤ_[N.l i]) ∈ IsLocalRing.maximalIdeal ℤ_[N.l i] := by
    rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.subset_span rfl
  have hle : (⊤ : Submodule ℤ_[N.l i] (N.O i)) ≤ IsLocalRing.maximalIdeal ℤ_[N.l i] • ⊤ := by
    intro x _
    have hx : x = ((N.l i : ℕ) : ℤ_[N.l i]) • (((hu.unit⁻¹ : (N.O i)ˣ) : N.O i) * x) := by
      rw [Algebra.smul_def, map_natCast, ← mul_assoc]
      have : ((N.l i : ℕ) : N.O i) * ((hu.unit⁻¹ : (N.O i)ˣ) : N.O i) = 1 := by
        exact hu.mul_val_inv
      rw [this, one_mul]
    rw [hx]; exact Submodule.smul_mem_smul hl trivial
  have hjac : IsLocalRing.maximalIdeal ℤ_[N.l i] ≤ Ideal.jacobson ⊥ :=
    (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
  have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _
    (Module.finite_def.1 inferInstance) hle hjac
  have h1 : (1 : N.O i) ∈ (⊤ : Submodule ℤ_[N.l i] (N.O i)) := trivial
  rw [hbot, Submodule.mem_bot] at h1
  exact one_ne_zero h1
end GlobalTheory.HOneTwoLevel
