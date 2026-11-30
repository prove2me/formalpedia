-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FcConcT.exists_Dm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:43:54.448605+00:00
-- url     : https://prove2.me/submissions/7ef41926-b1b2-4ebc-b545-c04b1fee31fe

import Mathlib
import Definitions.hex_65.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosureOperatorFacts
import Definitions.hex_b0.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConcentrationTimeBound
import Theorems.hex_49.hex_e6.Thm_GlobalTheory_CompanionTheory_FcConcT_sob_memLp
import Theorems.hex_54.hex_b7.Thm_P2M_GlobalTheory_CompanionTheory_FcConcT_cls_zero__8c17951490a5
import Theorems.hex_4d.hex_f6.Thm_GlobalTheory_CompanionTheory_FcConcT_cpt_comb
import Theorems.hex_3e.hex_4b.Thm_GlobalTheory_CompanionTheory_FcCls_cls_add_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FcConcT
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open GlobalTheory.CompanionTheory.FcCls
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} [MeasurableSpace (G n)] [BorelSpace (G n)] {μ : Measure (G n)} [μ.IsHaarMeasure]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
namespace GlobalTheory.CompanionTheory.FcConcT
theorem _root_.solution (hLg : LgFacts) (hU : Unimod) (hR : RCalc) (hOps : SobOps) (hCpt : CptSob) :
    ∃ D : Submodule ℂ (Lp V 2 μ), ∀ x, x ∈ D ↔
      ∃ f : Mat n → V, ContDiffOn ℝ ∞ f (GLs n) ∧ Cpt f ∧ cls μ f = x := by
  have sob : ∀ f : Mat n → V, ContDiffOn ℝ ∞ f (GLs n) → Cpt f → Sob μ f :=
    fun f hc hp => (hCpt n μ V hLg hR f hc hp).1
  have z : Cpt (0 : Mat n → V) := ⟨0, fun _ _ _ => rfl⟩
  refine ⟨{ carrier := {x | ∃ f : Mat n → V, ContDiffOn ℝ ∞ f (GLs n) ∧ Cpt f ∧ cls μ f = x},
            add_mem' := ?_, zero_mem' := ⟨0, contDiffOn_const, z, cls_zero'⟩, smul_mem' := ?_ },
    fun x => Iff.rfl⟩
  · rintro _ _ ⟨f, hc, hp, rfl⟩ ⟨f', hc', hp', rfl⟩
    have hf := sob f hc hp
    have hf' := sob f' hc' hp'
    refine ⟨(1 : ℂ) • f + f', ((hOps n μ V hLg hU hR f hf).2.2.2.1 1 f' hf').1.1,
      cpt_comb 1 hp hp', ?_⟩
    rw [cls_add_smul μ 1 (sob_memLp hf) (sob_memLp hf'), one_smul]
  · rintro a _ ⟨f, hc, hp, rfl⟩
    have hf := sob f hc hp
    have h0 := sob 0 contDiffOn_const z
    refine ⟨a • f + 0, ((hOps n μ V hLg hU hR f hf).2.2.2.1 a 0 h0).1.1, cpt_comb a hp z, ?_⟩
    rw [cls_add_smul μ a (sob_memLp hf) (sob_memLp h0), cls_zero', add_zero]
end GlobalTheory.CompanionTheory.FcConcT
