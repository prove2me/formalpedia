-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Hodge.Nerve.exists_toCoind_shortExact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T04:33:23.634409+00:00
-- url     : https://prove2.me/submissions/b8860a20-48b9-47f5-b57d-14e2ceb00a56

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
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SheafLES.map_id



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.Nerve
namespace GlobalTheory.CompanionTheory.Hodge.Nerve
theorem _root_.solution {R : Type} [CommRing R] {P : Type} [SemilatticeInf P]
    (G : Pᵒᵖ ⥤ ModuleCat.{0} R) :
    ∃ (Q : Pᵒᵖ ⥤ ModuleCat.{0} R) (p : (coind fun b ↦ G.obj (op b)) ⟶ Q) (w : toCoind G ≫ p = 0),
      ∀ a : Pᵒᵖ, ((ShortComplex.mk _ _ w).map ((evaluation _ _).obj a)).ShortExact := by
  have : Mono (toCoind G) := by
    refine (NatTrans.mono_iff_mono_app _).2 fun a ↦ (ModuleCat.mono_iff_injective _).2 fun x y h ↦ ?_
    have h1 := congrFun h ⟨a.unop, le_rfl⟩
    have e : ∀ z : G.obj a, (G.map (homOfLE (le_refl a.unop)).op).hom z = z := fun z ↦ by
      have : (homOfLE (le_refl a.unop)).op = 𝟙 a := rfl
      rw [this, G.map_id]
      rfl
    exact (e x).symm.trans (h1.trans (e y))
  have hS : (ShortComplex.mk _ _ (cokernel.condition (toCoind G))).ShortExact :=
    { exact := ShortComplex.exact_cokernel _ }
  exact ⟨_, _, _, fun a ↦ hS.map_of_exact _⟩
end GlobalTheory.CompanionTheory.Hodge.Nerve
