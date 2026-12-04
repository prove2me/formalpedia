-- Prove2me | solution 1 for GlobalTheory.TopSteps.FinSummand.finrank_h1fT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:31:18.164561+00:00
-- url     : https://prove2.me/submissions/debe5240-3d42-43af-abdb-da761be1bd96

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_bc.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoboundaryMemBlochKatoCocycles
import Definitions.hex_04.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NatCastPowNeZero
import Definitions.hex_66.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankSplit
import Definitions.hex_35.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsComplOfSaturated
import Definitions.hex_eb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantsStableLatticeModIrreducibleEqBot
import Theorems.hex_3f.hex_d8.Thm_GlobalTheory_BlochKatoRank_rank_subquotient_eq
import Theorems.hex_3c.hex_32.Thm_GlobalTheory_H1fGeneratorBoundAlt_exists_smul_fun_mem
import Theorems.hex_b3.hex_48.Thm_GlobalTheory_H1fGeneratorBoundAlt_exists_smul_mem
import Theorems.hex_3c.hex_f3.Thm_UpperTheory_Reformulated_B_Ue16_exists_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TopSteps GlobalTheory.TopSteps.FinSummand
open Module TensorProduct
open GlobalTheory.AdmLoc Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL]
variable {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
  {ρ : Representation LL G V}
variable [Module O V] [IsScalarTower O LL V] [IsDomain O] [IsFractionRing O LL]
variable [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V]
namespace GlobalTheory.TopSteps.FinSummand
theorem _root_.solution [CompactSpace G] (L : Lattice (O := O) ρ) (hT : IsOpen (L.T : Set V)) :
    finrank O ↥(latticeFiniteCohomology PD L) = finrank LL (FiniteCohomology PD ρ) := by
  refine congrArg Cardinal.toNat (GlobalTheory.BlochKatoRank.rank_subquotient_eq (K := LL) LinearMap.id (latticeCocycles L) (latticeCoboundaries L)
    (latticeFiniteCocycles PD L) (finiteCocycles PD ρ) (B1 ρ) (fun a ha => ha.2) ?_ ?_ ?_)
  · rintro _ ⟨x, -, rfl⟩
    exact ⟨x, rfl⟩
  · rintro a ⟨x, hx⟩
    obtain ⟨m, hm, h⟩ := GlobalTheory.H1fGeneratorBoundAlt.exists_smul_mem L x
    refine ⟨m, hm, m • x, h, ?_⟩
    rw [map_smul]
    exact congrArg (m • ·) hx
  · intro c hc
    obtain ⟨a, ha, h⟩ := GlobalTheory.H1fGeneratorBoundAlt.exists_smul_fun_mem L hT c hc.1.1
    have h1 : a • c ∈ (finiteCocycles PD ρ).restrictScalars O :=
      Submodule.smul_mem ((finiteCocycles PD ρ).restrictScalars O) a hc
    exact ⟨a, ha, a • c, ⟨h1.1, fun g _ => h g⟩, ⟨⟨h1.1, fun g _ => h g⟩, h1⟩, rfl⟩
end GlobalTheory.TopSteps.FinSummand
