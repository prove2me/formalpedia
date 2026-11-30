-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln17.filtration_below_jumps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:22:02.3388+00:00
-- url     : https://prove2.me/submissions/1186b269-e875-44ed-9938-c222fb990af2

import Mathlib
import Definitions.hex_52.hex_0a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcGamLiftCore
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
import Definitions.hex_42.hex_ab.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_FinrankEqOneOfBijectiveBis
import Theorems.hex_f3.hex_56.Thm_Formalism_MainNotions_N_Ln17_filtration_exhaustive
import Theorems.hex_1a.hex_10.Thm_Formalism_MainNotions_N_Ln17_filtration_up_to_jumps
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b2.hex_47.Thm_Formalism_MainNotions_UnusedSlot80_LevR_filCris_anti


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln17
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Module
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.Ln17
theorem _root_.solution (T : LocLat G Qp LL O) (i : ZMod n) (τ : K →ₐ[Qp] LL)
    (hover : ∀ x : K₀, τ (algebraMap K₀ K x) = W.emb i x) (hsurj : Function.Surjective (algebraMap K₀ K))
    (u : ℤ) (hJ : ∀ a, IsJumpV PD T.ρ τ a → u ≤ a) {x : T.V ⊗[Qp] B}
    (hxD : x ∈ DcrisL PD T.ρ (W.emb i)) : x ∈ FilCris PD T.ρ u := by
  obtain ⟨u₀, hu₀⟩ := filtration_exhaustive (PD := PD) (LL := LL) (ιV PD (LL := LL) (V := T.V) x)
  have hx0 : x ∈ FilCris PD T.ρ u₀ := ⟨hxD.1, hu₀⟩
  by_cases hle : u ≤ u₀
  · exact Formalism.MainNotions.UnusedSlot80.LevR.filCris_anti T.ρ hle hx0
  · have := filtration_up_to_jumps W T i τ hover hsurj hxD u₀ hx0 (u - u₀).toNat
      (fun a ha _ => by have := hJ a ha; omega)
    rwa [show u₀ + ((u - u₀).toNat : ℤ) = u by omega] at this
end Formalism.MainNotions.N.Ln17
