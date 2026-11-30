-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.lone_DdR_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:02:44.068416+00:00
-- url     : https://prove2.me/submissions/ebf8a0ef-04e4-481a-9fb3-a743bcf4083b

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_e4.hex_3b.Thm_Formalism_MainNotions_LiftingTheory_lone_decomp
import Theorems.hex_35.hex_33.Thm_Formalism_MainNotions_LiftingTheory_lone_K_inter
import Theorems.hex_eb.hex_18.Thm_Formalism_MainNotions_LiftingTheory_lone_coord_FilV
import Theorems.hex_5e.hex_23.Thm_Formalism_MainNotions_LiftingTheory_lone_coord_DdR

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
theorem _root_.solution [FiniteDimensional Qp V] (a : ℤ) (ha : 1 ≤ a) (x : V ⊗[Qp] BdR)
    (hx : x ∈ DdR PD ρ) (hx' : x ∈ FilV PD (LL := LL) (V := V) a) : x = 0 := by
  let b := Module.finBasis Qp V
  rw [lone_decomp b x]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨c, hc⟩ := lone_coord_DdR PD ρ hρ b i x hx
  have h0 : c = 0 := lone_K_inter PD c a ha (by rw [hc]; exact lone_coord_FilV PD b i a x hx')
  rw [← hc, h0, map_zero, TensorProduct.tmul_zero]
end Formalism.MainNotions.LiftingTheory
