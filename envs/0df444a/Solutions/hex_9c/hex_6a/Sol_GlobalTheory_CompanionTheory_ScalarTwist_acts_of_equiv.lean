-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ScalarTwist.acts_of_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:05:32.419473+00:00
-- url     : https://prove2.me/submissions/b22d0607-dbfc-4777-a895-bf112db0f373

import Mathlib
import Definitions.hex_10.hex_bb.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CentredSegments_IrreducibleUnif
import Definitions.hex_da.hex_75.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_TemperedProducts_CentredSegSqInt
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_df.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__StandardFunctorsFiniteLength_93eb2991d501e04b
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_a5.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralCharacterTwistPowDegree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult ValuativeRel Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ScalarTwist
namespace GlobalTheory.CompanionTheory.ScalarTwist
theorem _root_.solution {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (φ : ρ.Equiv σ) {g : G} {c : ℂ}
    (h : ∀ v, ρ g v = c • v) (w : W) : σ g w = c • w := by
  obtain ⟨v, rfl⟩ := φ.toLinearEquiv.surjective w
  show σ g (φ.toIntertwiningMap v) = c • φ.toIntertwiningMap v
  rw [← φ.toIntertwiningMap.isIntertwining, h, map_smul]
end GlobalTheory.CompanionTheory.ScalarTwist
