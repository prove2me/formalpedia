-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.liftb_mem_jumpSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:25:41.82806+00:00
-- url     : https://prove2.me/submissions/979ae025-be24-4223-ba15-4c806bdb4e28

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_b2.hex_4e.Thm_Formalism_MainNotions_LiftingTheory_liftb_le_Mmax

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
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O]
attribute [local instance] liftb_modZ
attribute [local instance] liftb_towZO liftb_towZA
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution [NeZero n] (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
    (Mi hi : ZMod n → ℕ) (hJ : JumpsLet W T Mi hi) (a : ℤ) (τ : K →ₐ[Qp] LL)
    (ha : IsJumpV PD T.ρ τ a) : a ∈ jumpSet W T (Mmax n Mi) (Mmax n hi) := by
  classical
  obtain ⟨i, hi'⟩ := W.emb_bij.2 (τ.comp (IsScalarTower.toAlgHom Qp K₀ K))
  have h := hJ i τ hi'.symm a ha
  unfold jumpSet
  refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, τ, ha⟩
  · have : ((Mi i : ℕ) : ℤ) ≤ (Mmax n Mi : ℤ) := by exact_mod_cast liftb_le_Mmax Mi i
    linarith [h.1]
  · have : ((hi i : ℕ) : ℤ) ≤ (Mmax n hi : ℤ) := by exact_mod_cast liftb_le_Mmax hi i
    linarith [h.2]
end Formalism.MainNotions.LiftingTheory
