-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.liftb_kills_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:43:31.93313+00:00
-- url     : https://prove2.me/submissions/990756e9-d7a7-41e4-a2f1-8faff7380384

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_44.hex_a5.Thm_Formalism_MainNotions_LiftingTheory_liftb_letE_mem
import Theorems.hex_e3.hex_9f.Thm_Formalism_MainNotions_LiftingTheory_liftb_split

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
theorem _root_.solution [NeZero n] (W : LocWach PD LL O v n) {T₁ T₂ : LocLat G Qp LL O}
    (F : LatHom T₁.L T₂.L) (a : LetA O n) (h : ∀ i, Kills W F i a) :
    ∀ y ∈ W.N T₂, ∃ x ∈ W.N T₁, W.map F x = a • y := by
  intro y hy
  have : ∀ i : ZMod n, ∃ x ∈ W.N T₁, W.map F x = a • ((letE i : LetA O n) • y) := by
    intro i
    obtain ⟨x, hx, hxe⟩ := h i _ (liftb_letE_mem W T₂ i hy)
    exact ⟨x, liftb_Nl_le W T₁ i hx, hxe⟩
  choose x hx hxe using this
  refine ⟨∑ i, x i, Submodule.sum_mem _ (fun i _ => hx i), ?_⟩
  rw [map_sum, Finset.sum_congr rfl (fun i _ => hxe i), ← Finset.smul_sum, ← liftb_split W T₂ y]
end Formalism.MainNotions.LiftingTheory
