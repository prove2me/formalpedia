-- Prove2me | solution 1 for GlobalTheory.LevelCompare.low_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:42:20.724904+00:00
-- url     : https://prove2.me/submissions/59e4e963-5790-4a2f-8bdf-e4190e9c73a7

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
import Theorems.hex_57.hex_6c.Thm_GlobalTheory_LevelCompare_levN_letE
import Theorems.hex_c3.hex_3b.Thm_GlobalTheory_LevelCompare_serSpan_eq_std_iff
import Theorems.hex_13.hex_90.Thm_GlobalTheory_LevelCompare_toDR_Dlet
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
theorem solution [FiniteDimensional LL ↥(ιDi W T i)] :
    Nlev W T i ζ = shiftSer 0 (toDR (PD := PD) T (Dlet W T i)) ↔
      (∀ (x : ↥(W.N T)) (k : ℤ), W.levN T i ζ ((letE i : LetA O n) • x) k ∈ ιDi W T i ∧
        (k < 0 → W.levN T i ζ x k = 0)) ∧
      Submodule.span LL (Set.range fun x : ↥(W.N T) => W.levN T i ζ ((letE i : LetA O n) • x) 0) =
        ιDi W T i := by
  rw [toDR_Dlet, Nlev, serSpan_eq_std_iff _ _ (by rintro _ ⟨x, rfl⟩; exact W.levN_supp T i ζ x),
    ← Set.range_comp]
  simp only [levN_letE]
  refine and_congr_left' ⟨fun h x k => ⟨(h _ ⟨x, rfl⟩).2 k, (h _ ⟨x, rfl⟩).1 k⟩, ?_⟩
  rintro h _ ⟨x, rfl⟩
  exact ⟨fun k => (h x k).2, fun k => (h x k).1⟩
