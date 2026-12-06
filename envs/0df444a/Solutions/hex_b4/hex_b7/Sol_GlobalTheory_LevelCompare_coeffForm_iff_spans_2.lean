-- Prove2me | solution 2 for GlobalTheory.LevelCompare.coeffForm_iff_spans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T22:28:02.452061+00:00
-- url     : https://prove2.me/submissions/5b673a80-c1c6-4285-afc4-8f41aa2a8ada

import Mathlib
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GradedSeries
import Definitions.hex_d8.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfSumSmul
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanIsLinesOfGraded
import Definitions.hex_a0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffEqOfApply
import Definitions.hex_79.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AntitoneFiltrationExistsAdaptedLinearIndepSet
import Definitions.hex_00.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentWachLetterBasisFiltration
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachWeierstrassTestAndDensity
import Definitions.hex_05.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLevelExpansionAtRootOfUnity
import Definitions.hex_d3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupIndepDdRE
import Definitions.hex_3e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqOfExhaustive
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_da.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeAtLevelsIffUpToLevel
import Theorems.hex_c2.hex_19.Thm_P2M_GlobalTheory_LevelCompare_finite__Di_d79822f0d1e0
import Theorems.hex_bb.hex_ff.Thm_GlobalTheory_LevelCompare_low_iff
import Theorems.hex_7f.hex_7c.Thm_GlobalTheory_LevelCompare_low_guard_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelCompare
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.DeltaInvariantLattices TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries GlobalTheory.WachTie GlobalTheory.SenLines
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (i : ZMod n) (ζ : LL)
omit i ζ
namespace GlobalTheory.LevelCompare
theorem _root_.solution [CharZero LL] (hT : IsCrys PD T.ρ) (Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop)
    (hPt : ∀ i ζ τ, Pt i ζ τ → (SpanAt W T i ζ τ ↔ CoeffAt W T i ζ τ)) :
    p4 W Pt T ↔ ∀ i ζ, (∀ j : ℕ, j < W.s → IsPrimitiveRoot ζ (PD.p ^ j) →
      Nlev W T i ζ = shiftSer 0 (toDR (PD := PD) T (Dlet W T i))) ∧ ∀ τ, Pt i ζ τ → SpanAt W T i ζ τ := by
  have := fun i => finite_ιDi W T i hT
  constructor
  · rintro ⟨h1, h2⟩ i ζ
    refine ⟨fun j hj hζ => ?_, fun τ hτ => (hPt i ζ τ hτ).2 (h2 i ζ τ hτ)⟩
    obtain ⟨g1, g2⟩ := (low_guard_iff W i ζ).1 ⟨j, hj, hζ⟩
    exact (low_iff W T i ζ).2 (h1 i ζ g1 g2)
  · intro h
    refine ⟨fun i ζ g1 g2 => ?_, fun i ζ τ hτ => (hPt i ζ τ hτ).1 ((h i ζ).2 τ hτ)⟩
    obtain ⟨j, hj, hζ⟩ := (low_guard_iff W i ζ).2 ⟨g1, g2⟩
    exact (low_iff W T i ζ).1 ((h i ζ).1 j hj hζ)
end GlobalTheory.LevelCompare
