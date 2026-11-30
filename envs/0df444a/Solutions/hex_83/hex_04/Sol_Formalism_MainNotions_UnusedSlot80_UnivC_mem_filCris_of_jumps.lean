-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.UnivC.mem_filCris_of_jumps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:40:45.769144+00:00
-- url     : https://prove2.me/submissions/ead2034e-7f4c-46e4-ae8f-3e5963925c7f

import Mathlib
import Definitions.hex_c4.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfFrame
import Definitions.hex_5a.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_PsCoprimeOf
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Theorems.hex_73.hex_27.Thm_Formalism_MainNotions_UnusedSlot80_UnivC_filV_anti
import Theorems.hex_17.hex_97.Thm_Formalism_MainNotions_UnusedSlot80_UnivC_filV_exh
import Theorems.hex_57.hex_fd.Thm_P2M_Formalism_MainNotions_UnusedSlot80_UnivC___DdRE_6afb1fc4214e
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
import Theorems.hex_8e.hex_24.Thm_Formalism_CL_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_22.hex_a2.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingIdentities_DetPolyCore_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UnivC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
variable (ρ : Representation LL G V)
namespace Formalism.MainNotions.UnusedSlot80.UnivC
theorem _root_.solution (τ₀ : K₀ →ₐ[Qp] LL) (τ : K →ₐ[Qp] LL)
    (hover : ∀ x : K₀, τ (algebraMap K₀ K x) = τ₀ x)
    (hsurj : Function.Surjective (algebraMap K₀ K)) (u : ℤ)
    (hj : ∀ a, IsJumpV PD ρ τ a → u ≤ a) {y : V ⊗[Qp] B} (hy : y ∈ DcrisL PD ρ τ₀) :
    y ∈ FilCris PD ρ u := by
  have hD := ι_DdRE ρ τ₀ τ hover hsurj hy
  obtain ⟨a, ha⟩ := filV_exh (PD := PD) (LL := LL) (V := V) (ιV PD (LL := LL) (V := V) y)
  refine Submodule.mem_inf.mpr ⟨(Submodule.mem_inf.mp hy).1, ?_⟩
  show ιV PD (LL := LL) (V := V) y ∈ FilV PD (LL := LL) (V := V) u
  rcases le_or_gt u a with hua | hau
  · exact filV_anti hua ha
  · have key : ∀ k : ℤ, a ≤ k → k ≤ u → ιV PD (LL := LL) (V := V) y ∈ FildR PD ρ τ k := by
      intro k hak
      induction k, hak using Int.le_induction with
      | base => intro _; exact Submodule.mem_inf.mpr ⟨hD, ha⟩
      | succ k hak ih =>
        intro hk
        have hnj : ¬ IsJumpV PD ρ τ k := fun h => by have := hj k h; omega
        unfold IsJumpV at hnj
        rw [not_not.mp hnj]
        exact ih (by omega)
    exact (Submodule.mem_inf.mp (key u hau.le le_rfl)).2
end Formalism.MainNotions.UnusedSlot80.UnivC
