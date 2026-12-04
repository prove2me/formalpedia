-- Prove2me | solution 1 for Formalism.L2.Col.card_orbits_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:39:21.539732+00:00
-- url     : https://prove2.me/submissions/a9400a63-74a7-44bb-956b-15360fdd2dde

import Mathlib
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_c0.hex_d7.Def_Formalism_LocalToGlobal_Columns_Inputs
import Definitions.hex_e3.hex_ba.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DimensionMassJointBound
import Definitions.hex_df.hex_fe.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_OneAddInvPowLeExpOne
import Definitions.hex_cf.hex_07.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_FactorialProductRearrangement
import Definitions.hex_cb.hex_0d.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SumWeightsOverPrimeLeHalfDegree
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
namespace Formalism.L2.Col
theorem _root_.solution (Γ Y : Type) [Group Γ] [Finite Γ] [Finite Y] [MulAction Γ Y]
    (hfree : ∀ y : Y, MulAction.stabilizer Γ y = ⊥) :
    (Nat.card (MulAction.orbitRel.Quotient Γ Y) : ℝ) = ((Nat.card Γ : ℕ) : ℝ)⁻¹ * (Nat.card Y : ℕ) := by
  classical
  haveI := Fintype.ofFinite Γ
  haveI := Fintype.ofFinite Y
  haveI : Fintype (MulAction.orbitRel.Quotient Γ Y) := Fintype.ofFinite _
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group Γ Y
  have hfix : ∀ g : Γ, g ≠ 1 → Fintype.card (MulAction.fixedBy Y g) = 0 := by
    intro g hg
    rw [Fintype.card_eq_zero_iff]
    constructor
    rintro ⟨y, hy⟩
    apply hg
    have h1 : g ∈ MulAction.stabilizer Γ y := hy
    rw [hfree y] at h1
    exact h1
  have hsum : ∑ g : Γ, Fintype.card (MulAction.fixedBy Y g) = Fintype.card Y := by
    rw [Finset.sum_eq_single (1 : Γ)]
    · exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun y => one_smul Γ y)
    · intro g _ hg
      exact hfix g hg
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hsum] at hB
  have hΓ : (Fintype.card Γ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hB]
  push_cast
  field_simp
end Formalism.L2.Col
