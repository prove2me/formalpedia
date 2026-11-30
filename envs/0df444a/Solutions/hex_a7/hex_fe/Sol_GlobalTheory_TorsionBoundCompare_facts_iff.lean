-- Prove2me | solution 1 for GlobalTheory.TorsionBoundCompare.facts_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:24:12.093135+00:00
-- url     : https://prove2.me/submissions/da9f2d2f-2983-4078-87fb-43f29ab2a7e8

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerWindowSums
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Definitions.hex_bb.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeRhamJumpDescentStatement
import Definitions.hex_4b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisUniformizerRingStableStatement
import Definitions.hex_ad.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntegersFiniteExtensionOpenStatement
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsoluteGaloisMemFixingSubgroupMaxUnramified
import Theorems.hex_86.hex_e0.Thm_GlobalTheory_TorsionBoundCompare_mk_mem_H1fD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionBoundCompare
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.SelmerFiniteUnramified
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {ψ : G →* LLˣ} (L : Lattice (O := O) (charRep ψ))
namespace GlobalTheory.TorsionBoundCompare
theorem _root_.solution (hle : HfD PD L ≤ divisibleCocycles L) (I : Subgroup G) (e d : ℕ) :
    Facts PD L I e d ↔ ((0 < e → HfZero PD L) ∧ (e = 0 → HfUnram PD L I)) ∧
      ∀ n, TorsLenLe PD L PD.p n ((d + 1) * n) := by
  rw [and_comm]
  refine and_congr Iff.rfl (and_congr (imp_congr_right fun _ => ?_) (imp_congr_right fun _ => ?_))
  · rw [HfZero, Submodule.eq_bot_iff]
    refine ⟨fun h x hx => ?_, fun h => le_antisymm (fun c hc => ?_) le_sup_right⟩
    · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [mk_mem_H1fD, h] at hx
      exact (Submodule.Quotient.mk_eq_zero _).mpr hx
    · exact (Submodule.Quotient.mk_eq_zero ((BD L).comap (divisibleCocycles L).subtype)).mp
        (h _ ((mk_mem_H1fD PD ⟨c, hle hc⟩).mpr hc))
  · refine ⟨fun h z => ?_, fun h c => ⟨fun hc => ⟨hle hc, ?_⟩, fun ⟨hc, hx⟩ => ?_⟩⟩
    · rw [mk_mem_H1fD, h]
      exact and_iff_right z.2
    · exact (h ⟨c, hle hc⟩).mp ((mk_mem_H1fD PD _).mpr hc)
    · exact (mk_mem_H1fD PD ⟨c, hc⟩).mp ((h ⟨c, hc⟩).mpr hx)
end GlobalTheory.TorsionBoundCompare
