-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.lone_jump
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:12:00.503808+00:00
-- url     : https://prove2.me/submissions/d31aafc4-acc6-4971-b25c-090ceb1d721d

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_78.hex_af.Thm_Formalism_MainNotions_LiftingTheory_lone_DdR_le
import Theorems.hex_b1.hex_0c.Thm_Formalism_MainNotions_LiftingTheory_lone_DdR_inf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Module TensorProduct
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
variable (ρ : Representation LL G V) (hρ : ∀ g x, ρ g x = x)
include hρ
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution [FiniteDimensional Qp V] (τ : K →ₐ[Qp] LL) (a : ℤ) (h : IsJumpV PD ρ τ a) :
    a = 0 := by
  by_contra ha
  apply h
  unfold FildR
  rcases lt_or_gt_of_ne ha with h1 | h1
  · have e1 : DdRE PD ρ τ ≤ FilV PD (LL := LL) (V := V) (a + 1) :=
      le_trans inf_le_left (lone_DdR_le PD ρ hρ (a + 1) (by omega))
    have e2 : DdRE PD ρ τ ≤ FilV PD (LL := LL) (V := V) a :=
      le_trans inf_le_left (lone_DdR_le PD ρ hρ a (by omega))
    rw [inf_eq_left.2 e1, inf_eq_left.2 e2]
  · have e : ∀ c : ℤ, 1 ≤ c → DdRE PD ρ τ ⊓ FilV PD (LL := LL) (V := V) c = ⊥ := by
      intro c hc
      rw [eq_bot_iff]
      rintro x ⟨hx1, hx2⟩
      exact lone_DdR_inf PD ρ hρ c hc x hx1.1 hx2
    rw [e (a + 1) (by omega), e a (by omega)]
end Formalism.MainNotions.LiftingTheory
