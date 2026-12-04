-- Prove2me | solution 1 for GlobalTheory.Pst.finite_jumps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:42:29.732481+00:00
-- url     : https://prove2.me/submissions/f2d63930-cdd2-4b70-8947-bc28c3ce1b2c

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_de.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemFiniteCocyclesIffBcrisTensorCoboundary
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Theorems.hex_a7.hex_f8.Thm_GlobalTheory_Pst_finrank_filDR_succ_le
import Theorems.hex_e2.hex_79.Thm_GlobalTheory_Pst_isJumpV_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.CoeffExt
open Formalism.MainNotions.N (mapRep iotaOQ LocTie)
open GlobalTheory GlobalTheory.Pst
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
variable {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)
variable [FiniteDimensional LL ↥(DdR PD ρ)]
namespace GlobalTheory.Pst
theorem _root_.solution (τ : K →ₐ[Qp] LL) : {a | IsJumpV PD ρ τ a}.Finite := by
  let f : ℤ → ℕ := fun a => finrank LL ↥(FildR PD ρ τ a)
  have hf : Antitone f := antitone_int_of_succ_le (finrank_filDR_succ_le PD ρ τ)
  have hlt : ∀ a b, IsJumpV PD ρ τ a → a < b → f b < f a := fun a b ha hab => by
    have h1 := (isJumpV_iff PD ρ τ a).1 ha
    have h2 : f b ≤ f (a + 1) := hf hab
    have h3 : f (a + 1) ≤ f a := hf (by omega)
    have h4 : (f a : ℤ) - f (a + 1) ≠ 0 := h1
    omega
  refine Set.Finite.of_finite_image (f := f) ((Set.finite_Iic (finrank LL ↥(DdR PD ρ))).subset ?_) ?_
  · rintro _ ⟨a, -, rfl⟩
    exact Submodule.finrank_mono (le_trans inf_le_left inf_le_left : FildR PD ρ τ a ≤ DdR PD ρ)
  · intro a ha b hb hab
    rcases lt_trichotomy a b with h | h | h
    · exact absurd hab (hlt a b ha h).ne'
    · exact h
    · exact absurd hab (hlt b a hb h).ne
end GlobalTheory.Pst
