-- Prove2me | solution 1 for GlobalTheory.span_image_eigAt_of_basis
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:43:51.751966+00:00
-- url     : https://prove2.me/submissions/ab65cdf7-3a78-4202-affb-0515f5f37293

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_5e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigAtInfRangeNeBotOfMemSpan
import Definitions.hex_22.hex_84.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanImageMaxGenEigenspace
import Theorems.hex_06.hex_a0.Thm_GlobalTheory_ScalarExtEig_finiteDimensional_of_basis
import Theorems.hex_35.hex_6e.Thm_GlobalTheory_ScalarExtEig_span_image_bot
import Theorems.hex_16.hex_35.Thm_GlobalTheory_ScalarExtEig_span_image_iInf
import Theorems.hex_dc.hex_34.Thm_GlobalTheory_ScalarExtEig_span_image_iSup
import Theorems.hex_de.hex_dc.Thm_GlobalTheory_ScalarExtEig_span_image_maxGenEigenspace
import Theorems.hex_82.hex_f1.Thm_GlobalTheory_ScalarExtEig_span_image_top
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
section Eig
variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
variable {op : I → End K V}
end Eig
end Formalism.L2.Col
end
end
section
noncomputable section
namespace Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
section Eig
variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
variable {op : I → End K V}
end Eig
end Formalism.L2.Col
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Col
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory
open GlobalTheory.ScalarExtEig
theorem solution : ∀ {K V W I ι : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module ℂ W] [Finite ι] (σ : K →+* ℂ) (j : V →ₛₗ[σ] W) (b : Module.Basis ι K V) (op : I → Module.End K V) (opC : I → Module.End ℂ W), LinearIndependent ℂ (fun k => j (b k)) → Submodule.span ℂ (Set.range fun k => j (b k)) = ⊤ → (∀ i x, j (op i x) = opC i (j x)) → (∀ s : I → K, Submodule.span ℂ (j '' (Formalism.L2.Col.eigAt op s : Set V)) = Formalism.L2.Col.eigAt opC (fun i => σ (s i))) ∧ (∀ Q : (I → K) → Prop, Submodule.span ℂ (j '' (Formalism.L2.Col.eigSum op Q : Set V)) = Formalism.L2.Col.eigSum opC (fun x => ∃ s, Q s ∧ x = fun i => σ (s i))) ∧ (Formalism.L2.Col.PairComm op → Formalism.L2.Col.SplitOver op → ∀ x, Formalism.L2.Col.Occurs opC x → ∃ s, Formalism.L2.Col.Occurs op s ∧ x = fun i => σ (s i)) := by
  intro K V W I ι _ _ _ _ _ _ σ j b op opC hli hsp hop
  have h1 : ∀ s : I → K, Submodule.span ℂ (j '' (eigAt op s : Set V))
      = eigAt opC (fun i => σ (s i)) := by
    intro s
    rw [eigAt, span_image_iInf j b hli hsp, eigAt]
    exact iInf_congr fun i => span_image_maxGenEigenspace j b hli hsp (op i) (opC i) (hop i) (s i)
  refine ⟨h1, fun Q => ?_, fun hc hs x hx => ?_⟩
  · unfold eigSum
    simp_rw [span_image_iSup, h1]
    apply le_antisymm
    · exact iSup₂_le fun s hs => le_iSup₂_of_le (f := fun (y : I → ℂ) (_ : ∃ s, Q s ∧ y = fun i => σ (s i)) => eigAt opC y) _ ⟨s, hs, rfl⟩ le_rfl
    · refine iSup₂_le fun y hy => ?_
      obtain ⟨s, hs, rfl⟩ := hy
      exact le_iSup₂_of_le (f := fun (s : I → K) (_ : Q s) => eigAt opC (fun i => σ (s i))) s hs le_rfl
  · by_contra hno
    push_neg at hno
    have hcC : PairComm opC := by
      intro i k
      show opC i * opC k = opC k * opC i
      refine LinearMap.ext_on_range hsp fun m => ?_
      have := congrArg (fun g => j (g (b m))) (hc i k).eq
      simpa [Module.End.mul_apply, hop] using this
    haveI := finiteDimensional_of_basis b
    have htop : (⊤ : Submodule ℂ W) ≤ ⨆ (y : I → ℂ) (_ : y ≠ x), eigAt opC y := by
      rw [← span_image_top j b hsp, ← iSup_eigAt_eq_top hc hs, span_image_iSup]
      refine iSup_le fun s => ?_
      by_cases hs0 : Occurs op s
      · rw [h1]
        exact le_iSup₂_of_le (f := fun (y : I → ℂ) (_ : y ≠ x) => eigAt opC y) _ (hno s hs0).symm le_rfl
      · rw [Occurs, not_not] at hs0
        rw [hs0, span_image_bot]
        exact bot_le
    exact hx (disjoint_top.1 (((iSupIndep_eigAt hcC) x).mono_right htop))
