-- Prove2me | solution 1 for GlobalTheory.SiegelWeilMiddle.Model.hypotheses_inhabited
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:20:59.739011+00:00
-- url     : https://prove2.me/submissions/3084f931-3546-4f64-a647-97e3dbc62be2

import Mathlib
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_96.hex_4e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitaryConvergent_6cdf70ad939a5ece
import Definitions.hex_c3.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_FirstClauseRankZero
import Definitions.hex_20.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfIsotropicSignature
import Definitions.hex_cc.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumOfSplittingCharacters
import Definitions.hex_d7.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDoubledGroupSelfDualLattice
import Definitions.hex_6e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledCartanInvolutionCommuteMaximalCompact
import Definitions.hex_d0.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAdelicMajorantFrameForCartanInvolutions
import Definitions.hex_8c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaFunNeZero
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_ef.hex_f7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_BoundedCommutantVacua
import Definitions.hex_09.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AllHypothesesInhabited_2cb8bcb89ae81f05
import Theorems.hex_1b.hex_59.Thm_GlobalTheory_SiegelWeilMiddle_Model_range_inhabited
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6e.Thm_GlobalTheory_Doubling_exists_isMaj
import Theorems.hex_6e.hex_fb.Thm_GlobalTheory_SiegelFormula_Model_data_exist
import Theorems.hex_2d.hex_10.Thm_GlobalTheory_ThetaMean_Model_zero_vec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero GlobalTheory.ThetaMean GlobalTheory.SiegelFormula.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SiegelWeilMiddle GlobalTheory.SiegelWeilMiddle.Model
variable {D : D7}
namespace GlobalTheory.SiegelWeilMiddle.Model
theorem _root_.solution (H : GlobalTheory.Published.WeilRepresentationUnitaryPair) (D : D7) :
    ∃ (ψ : AddChar (AF D.host.F) ℂ) (A B : HSp D) (χB : (AE D)ˣ →* Circle)
      (ω : GA D (dblSp A) × GA D B →* Module.End ℂ (WO (dblSp A) B → ℂ)) (a : GL (Fin A.rank) (AE D))
      (μ : Measure (WO A B)) (𝓨 : Set (WO A B)) (ν : Measure (GA D B)),
      0 < Formalism.MainNotions.SchurIrreducible.wittIdx B ∧ A.rank < B.rank ∧ B.rank ≤ 2 * A.rank ∧ A.rank + Formalism.MainNotions.SchurIrreducible.wittIdx B < B.rank ∧
        IsWeilDatumO ψ (dblSp A) B 1 χB ω ∧ IsMaj A a ∧ IsCovolOne (ratL B A) μ 𝓨 ∧ ν.IsHaarMeasure ∧
        (∃ f, IsThetaFunO ψ (dblSp A) B f ∧ f ≠ 0) ∧ ∃ f, IsThetaFunO ψ (dblSp A) B f ∧ IsKFinVec ω (Khat A a) f := by
  obtain ⟨A, B, h0, h1, h2, h3⟩ := (range_inhabited D).1
  obtain ⟨m, ψ, χ, ω, f, μ, 𝓨, hm, hω, hf, hf0, hμ⟩ := data_exist H A B
  obtain ⟨a, ha⟩ := exists_isMaj A
  exact ⟨ψ, A, B, χ, ω, a, μ, 𝓨, m, h0, h1, h2, h3, hω, ha, hμ, hm, ⟨f, hf, hf0⟩,
    0, GlobalTheory.ThetaMean.Model.zero_vec ψ _ B ω _⟩
end GlobalTheory.SiegelWeilMiddle.Model
