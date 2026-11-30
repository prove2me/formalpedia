-- Prove2me | solution 1 for P2M_Formalism_MainNotions_LiftingTheory_lifta_coker__f4ab49d364f9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:51:24.16485+00:00
-- url     : https://prove2.me/submissions/4bd3915f-82e5-4b73-8781-cfdc71d2cbf2

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_18.hex_a7.Thm_Formalism_MainNotions_LiftingTheory_lifta_avg_fix
import Theorems.hex_4d.hex_5c.Thm_Formalism_MainNotions_LiftingTheory_lifta_avg_N
import Theorems.hex_84.hex_89.Thm_Formalism_MainNotions_LiftingTheory_lifta_avg_map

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
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (W : LocWach PD LL O v n) {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L)
    (d : O) (hd : d * (W.DelF.card : O) = 1) (k : ℕ)
    (h : ∀ y ∈ W.N T₂, ∃ x ∈ W.N T₁, W.map F x = k • y) :
    ∀ y ∈ W.NΔ T₂, ∃ x ∈ W.NΔ T₁, W.map F x = k • y := by
  intro y hy
  obtain ⟨x, hx, hxe⟩ := h y hy.1
  refine ⟨lifta_avg W T₁ d x, lifta_avg_N W T₁ d x hx, ?_⟩
  rw [lifta_avg_map, hxe, map_nsmul, lifta_avg_fix W T₂ d hd y hy.2]
end Formalism.MainNotions.LiftingTheory
