-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.UnivF.codim_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:41:34.21354+00:00
-- url     : https://prove2.me/submissions/d0309cbc-03cd-44d8-9682-ea886de74b3b

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
import Theorems.hex_14.hex_e8.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_sum_mult
import Theorems.hex_33.hex_6f.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_fildR_eq_top_of
import Theorems.hex_5c.hex_36.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_fildR_const
import Theorems.hex_da.hex_7a.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_finrank_filCris

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module Submodule
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UnivF
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module TensorProduct Submodule
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)
namespace Formalism.MainNotions.UnusedSlot80.UnivF
theorem _root_.solution (τ : K →ₐ[Qp] LL) (τ₀ : K₀ →ₐ[Qp] LL) (hdim : finrank LL ↥(DdRE PD ρ τ) = finrank LL V)
    (hF : ∀ a, FildR PD ρ τ a = (FilCris PD ρ a ⊓ DcrisL PD ρ τ₀).map (ιV PD (LL := LL) (V := V)))
    (η b S : ℕ) (hηb : η < b)
    (hJ : JumpsInV PD ρ τ (Set.Icc (b : ℤ) (b + S) ∪ Set.Icc (-(η : ℤ)) η)) :
    (finrank LL V : ℤ) - finrank LL ↥(FilCris PD ρ b ⊓ DcrisL PD ρ τ₀) =
      ∑ a ∈ Finset.Icc (-(η : ℤ)) η, multV PD ρ τ a := by
  rw [sum_mult PD ρ τ η, finrank_filCris PD ρ τ τ₀ hF]
  have h1 : FildR PD ρ τ (-(η : ℤ)) = DdRE PD ρ τ := by
    refine fildR_eq_top_of PD ρ τ _ fun a ha => ?_
    rcases hJ a ha with h | h
    · have := h.1; omega
    · exact h.1
  have h2 : FildR PD ρ τ b = FildR PD ρ τ ((η : ℤ) + 1) := by
    refine fildR_const PD ρ τ _ _ (by omega) fun a ha hle => ?_
    rcases hJ a ha with h | h
    · exact h.1
    · have := h.2; omega
  rw [h1, h2, hdim]
end Formalism.MainNotions.UnusedSlot80.UnivF
