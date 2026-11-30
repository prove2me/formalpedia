-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.dop_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:59:52.085166+00:00
-- url     : https://prove2.me/submissions/be4ee33d-96b2-4e4a-b05c-7757b82b139e

import Definitions.hex_2e.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LemGBInImgIff
import Definitions.hex_38.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_AevalDopMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Polynomial
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
private theorem π₀_cancel (hπ : IsUnit (algebraMap (LetA O n) W.EE W.π₀)) {T : LocLat G Qp LL O}
    {a b : W.DD T} (h : W.π₀ • a = W.π₀ • b) : a = b := by
  obtain ⟨u, hu⟩ := hπ
  have ha : W.π₀ • a = (u : W.EE) • a := by rw [hu, algebraMap_smul]
  have hb : W.π₀ • b = (u : W.EE) • b := by rw [hu, algebraMap_smul]
  calc a = (↑u⁻¹ : W.EE) • ((u : W.EE) • a) := by rw [smul_smul, Units.inv_mul, one_smul]
    _ = (↑u⁻¹ : W.EE) • ((u : W.EE) • b) := by rw [← ha, h, hb]
    _ = b := by rw [smul_smul, Units.inv_mul, one_smul]
end Formalism.MainNotions.N.FrobeniusPowerSeries
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Polynomial
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution (hπ : IsUnit (algebraMap (LetA O n) W.EE W.π₀)) {T₁ T₂ : LocLat G Qp LL O}
    (F : LatHom T₁.L T₂.L)
    (dop₁ : W.DD T₁ →ₗ[O] W.DD T₁) (hd₁ : ∀ y, W.π₀ • dop₁ y = W.γ T₁ y - y)
    (dop₂ : W.DD T₂ →ₗ[O] W.DD T₂) (hd₂ : ∀ y, W.π₀ • dop₂ y = W.γ T₂ y - y) (y : W.DD T₁) :
    W.map F (dop₁ y) = dop₂ (W.map F y) := by
  apply π₀_cancel W hπ
  have hs : ∀ z : W.DD T₁, W.π₀ • W.map F z = W.map F (W.π₀ • z) := fun z => by
    rw [← algebraMap_smul W.EE W.π₀ (W.map F z), ← map_smul, algebraMap_smul]
  rw [hs, hd₁, hd₂, map_sub]
  congr 1
  exact W.map_γ F W.gam y
end Formalism.MainNotions.N.FrobeniusPowerSeries
