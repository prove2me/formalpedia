-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstGelf_gelf_mem_pairSpan_90456c39c166
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:04:36.990272+00:00
-- url     : https://prove2.me/submissions/9e69fc42-df00-49ba-94d0-762fc902ebf3

import Mathlib
import Definitions.hex_be.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemFormsOnOfMemSpan
import Definitions.hex_09.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicConstantTermParabolic
import Definitions.hex_42.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocompactStandardParabolicUnipotentRadicalWittFrStatement
import Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntegrableOnFundamentalDomainOfCocompact
import Definitions.hex_4d.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConstantTermSmoothModerateGrowth
import Theorems.hex_88.hex_3c.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstGelf_word_mem_pairSpan_1d053f30b59c
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.ConstGelf
open MeasureTheory GlobalTheory.SiegelSet GlobalTheory.Mem.AutSpace GlobalTheory.SphSmooth
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D}
namespace GlobalTheory.CompanionTheory.Hypotheses₂.ConstGelf
theorem _root_.solution (hθ : IsInfFam θ) {φ c : GA D V → ℂ} (hφ : φ ∈ SmFun θ V) (hc : c ∈ SmFun θ V) (τ : D.what₂.Tau)
    (k : ℕ) : (gelf θ V τ k φ, gelf θ V τ k c) ∈ pairSpan V φ c := by
  have e : (gelf θ V τ k φ, gelf θ V τ k c) = ∑ idx : Fin (k + 1) → Fin V.rank,
      ((List.ofFn fun a : Fin (k + 1) => RderC θ V τ (Matrix.single (idx a) (idx (a + 1)) 1)).foldr (fun f acc => f acc) φ,
        (List.ofFn fun a : Fin (k + 1) => RderC θ V τ (Matrix.single (idx a) (idx (a + 1)) 1)).foldr (fun f acc => f acc) c) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]; rfl
    · rw [Prod.snd_sum]; rfl
  rw [e]
  refine Submodule.sum_mem _ fun idx _ => word_mem_pairSpan hθ hφ hc τ _ fun A hA => ?_
  obtain ⟨a, rfl⟩ := (List.mem_ofFn' _ _).1 hA
  exact ⟨_, rfl⟩
end GlobalTheory.CompanionTheory.Hypotheses₂.ConstGelf
