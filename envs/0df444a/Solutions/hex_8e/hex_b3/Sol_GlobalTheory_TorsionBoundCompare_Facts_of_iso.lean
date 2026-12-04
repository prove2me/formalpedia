-- Prove2me | solution 1 for GlobalTheory.TorsionBoundCompare.Facts.of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:43:38.946309+00:00
-- url     : https://prove2.me/submissions/7162c829-4730-4356-bd04-1e3d73c9049d

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerWindowSums
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Definitions.hex_bb.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeRhamJumpDescentStatement
import Definitions.hex_4b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisUniformizerRingStableStatement
import Definitions.hex_ad.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntegersFiniteExtensionOpenStatement
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsoluteGaloisMemFixingSubgroupMaxUnramified
import Theorems.hex_d1.hex_6b.Thm_GlobalTheory_TorsionBoundCompare_qpost_inv
import Theorems.hex_fa.hex_95.Thm_GlobalTheory_TorsionBoundCompare_qpost_HfD
import Theorems.hex_cb.hex_c6.Thm_GlobalTheory_TorsionBoundCompare_length_le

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
    {O : Type} [CommRing O] [Algebra O LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    [Module O V] [IsScalarTower O LL V] {ρ : Representation LL G V}
    [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V]
    {V' : Type} [AddCommGroup V'] [Module LL V'] [Module Qp V'] [IsScalarTower Qp LL V']
    [Module O V'] [IsScalarTower O LL V'] {ρ' : Representation LL G V'}
    [TopologicalSpace V'] [ContinuousAdd V'] [ContinuousConstSMul LL V']
    {L : Lattice (O := O) ρ} {L' : Lattice (O := O) ρ'}
namespace GlobalTheory.TorsionBoundCompare
namespace Facts
theorem _root_.solution {F : LatHom L L'} {F' : LatHom L' L} (h : ∀ x, F'.f (F.f x) = x)
    {I : Subgroup G} {e d : ℕ} (H : Facts PD L' I e d) : Facts PD L I e d := by
  refine ⟨fun n => (length_le PD h _).trans (H.1 n), fun he => le_antisymm (fun c hc => ?_) le_sup_right,
    fun he c => ⟨fun hc => ?_, fun ⟨hc, x, hx⟩ => ?_⟩⟩
  · rw [← qpost_inv h c]
    exact qpost_BD F' _ (H.2.1 he ▸ qpost_HfD PD F c hc)
  · obtain ⟨h1, x, hx⟩ := (H.2.2 he _).mp (qpost_HfD PD F c hc)
    rw [← qpost_inv h c]
    refine ⟨qpost_Z1D F' _ h1, qmap F' x, fun g hg => ?_⟩
    change qmap F' (qpost F c g) = _
    rw [hx g hg, map_sub, qmap_act]
  · rw [← qpost_inv h c]
    refine qpost_HfD PD F' _ ((H.2.2 he _).mpr ⟨qpost_Z1D F c hc, qmap F x, fun g hg => ?_⟩)
    change qmap F (c g) = _
    rw [hx g hg, map_sub, qmap_act]
end Facts
end GlobalTheory.TorsionBoundCompare
