-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Hodge.Nerve.nerveCx_shortExact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T04:08:21.920709+00:00
-- url     : https://prove2.me/submissions/5c88bc4f-62f8-4d27-b41d-c44207638883

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Definitions.hex_d3.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CubeResApply
import Definitions.hex_a3.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NaturalDegreeZeroHomologyIsoStatement
import Definitions.hex_05.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoinducedNerveAcyclicStatement
import Definitions.hex_d4.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoinducedCechAcyclicStatement
import Definitions.hex_31.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NerveCechDegreeZeroCompatibleStatement
import Definitions.hex_3d.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainCohomologyNerveHomologyEquivStatement
import Definitions.hex_bd.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechStructureSheafComparisonStatement
import Definitions.hex_02.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsToCoindShortExact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.Nerve
namespace GlobalTheory.CompanionTheory.Hodge.Nerve
theorem _root_.solution {R : Type} [CommRing R] {C : Type} [Category.{0} C]
    (S : ShortComplex (C ⥤ ModuleCat.{0} R))
    (hS : ∀ a : C, (S.map ((evaluation _ _).obj a)).ShortExact) : (S.map nerveCx).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun p ↦ ?_
  refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · change Function.Exact ((nerveCx.map S.f).f p).hom ((nerveCx.map S.g).f p).hom
    have h := fun a : C ↦ (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (hS a).exact
    intro y
    constructor
    · intro hy
      choose x hx using fun c : Fin (p + 1) ⥤ C ↦ (h _ (y c)).1 (congrFun hy c)
      exact ⟨x, funext hx⟩
    · rintro ⟨x, rfl⟩
      exact funext fun c ↦ (h _ _).2 ⟨x c, rfl⟩
  · change Function.Injective ((nerveCx.map S.f).f p).hom
    exact fun x y hxy ↦ funext fun c ↦ (hS _).moduleCat_injective_f (congrFun hxy c)
  · change Function.Surjective ((nerveCx.map S.g).f p).hom
    intro y
    choose x hx using fun c : Fin (p + 1) ⥤ C ↦ (hS _).moduleCat_surjective_g (y c)
    exact ⟨x, funext hx⟩
end GlobalTheory.CompanionTheory.Hodge.Nerve
