-- Prove2me | solution 1 for GlobalTheory.RankOneReduction.pull_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:30:31.351028+00:00
-- url     : https://prove2.me/submissions/48c783ec-28a4-42d8-9606-10bc5968ea98

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_b6.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsPresOfRealD
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_31.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionReduction
import Definitions.hex_2c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankOneReductionFrobeniusPullbackEqShift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RankOneReduction
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
variable {k : Type} [Field k]
variable {m : ℕ}
namespace GlobalTheory.RankOneReduction
theorem _root_.solution {l : ℕ} (R : RingPG k l) (f : Vc k m →ₗ[k] Vc k m) (hf : Semi R.φ f) (x : Vc k m) :
    pull f (Submodule.span k⟦X⟧ {x}) = Submodule.span k⟦X⟧ {f x} := by
  unfold pull
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    obtain ⟨b, hb⟩ := R.φ_int c
    refine Submodule.mem_span_singleton.mpr ⟨b, ?_⟩
    change (b : k⸨X⸩) • f x = f ((c : k⸨X⸩) • x)
    rw [hf, hb]
  · exact Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨x, Submodule.mem_span_singleton_self x, rfl⟩)
end GlobalTheory.RankOneReduction
