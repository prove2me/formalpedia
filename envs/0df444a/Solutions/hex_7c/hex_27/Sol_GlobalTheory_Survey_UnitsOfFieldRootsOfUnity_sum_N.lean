-- Prove2me | solution 1 for GlobalTheory.Survey.UnitsOfFieldRootsOfUnity.sum_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:54:20.255076+00:00
-- url     : https://prove2.me/submissions/1cc036f9-6335-4aab-9ca9-20bab5783fde

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_b8.hex_6b.Def_Formalism_CoboundaryTransfers_Statement
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_13.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_UnitDualParts
import Definitions.hex_27.hex_da.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_UnitsOfFieldDD
import Theorems.hex_0e.hex_b1.Thm_GlobalTheory_Survey_UnitsOfFieldRootsOfUnity_latHom_ext
import Theorems.hex_e4.hex_d7.Thm_GlobalTheory_Survey_UnitsOfFieldRootsOfUnity_map_of_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.UnitsOfFieldRootsOfUnity
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.UnitDualParts
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n} {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA]
    [Algebra O RW] {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : RA}
namespace GlobalTheory.Survey.UnitsOfFieldRootsOfUnity
theorem _root_.solution {T T' T'' : LocLat G Qp LL O} (hT : IsCrys PD T.ρ)
    (hT' : IsCrys PD T'.ρ) (hT'' : IsCrys PD T''.ρ)
    (i : LatHom T.L T''.L) (i' : LatHom T'.L T''.L) (h : IsSumLat i i') (x : W.DD T) (y : W.DD T') :
    W.map i x + W.map i' y ∈ W.N T'' ↔ (x ∈ W.N T ∧ y ∈ W.N T') := by
  have e1 : ∀ a, (pr₁ i i' h).f (i.f a) = a := fun a => by
    have := (sumEquiv i i' h).symm_apply_apply (a, 0)
    rw [sumEquiv_apply, map_zero, add_zero] at this
    simp [pr₁, this]
  have e2 : ∀ a, (pr₁ i i' h).f (i'.f a) = 0 := fun a => by
    have := (sumEquiv i i' h).symm_apply_apply (0, a)
    rw [sumEquiv_apply, map_zero, zero_add] at this
    simp [pr₁, this]
  have e3 : ∀ a, (pr₂ i i' h).f (i.f a) = 0 := fun a => by
    have := (sumEquiv i i' h).symm_apply_apply (a, 0)
    rw [sumEquiv_apply, map_zero, add_zero] at this
    simp [pr₂, this]
  have e4 : ∀ a, (pr₂ i i' h).f (i'.f a) = a := fun a => by
    have := (sumEquiv i i' h).symm_apply_apply (0, a)
    rw [sumEquiv_apply, map_zero, zero_add] at this
    simp [pr₂, this]
  constructor
  · intro hz
    have h1 := W.map_N (pr₁ i i' h) hT'' hT _ hz
    have h2 := W.map_N (pr₂ i i' h) hT'' hT' _ hz
    rw [map_add, ← W.map_comp, ← W.map_comp] at h1 h2
    rw [show latComp (pr₁ i i' h) i = latId T from latHom_ext e1, W.map_id,
      map_of_zero (latComp (pr₁ i i' h) i') e2, add_zero] at h1
    rw [show latComp (pr₂ i i' h) i' = latId T' from latHom_ext e4, W.map_id,
      map_of_zero (latComp (pr₂ i i' h) i) e3, zero_add] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨hx, hy⟩
    exact (W.N T'').add_mem (W.map_N i hT hT'' x hx) (W.map_N i' hT' hT'' y hy)
end GlobalTheory.Survey.UnitsOfFieldRootsOfUnity
