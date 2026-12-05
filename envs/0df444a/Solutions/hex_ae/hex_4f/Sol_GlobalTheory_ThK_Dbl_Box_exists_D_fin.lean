-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Box.exists_D_fin
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:13:07.029324+00:00
-- url     : https://prove2.me/submissions/4de74700-733b-4925-aa65-1ebb82d0bf79

import Mathlib
import Definitions.hex_93.hex_b2.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinA
import Definitions.hex_17.hex_fa.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinB
import Theorems.hex_bd.hex_7e.Thm_GlobalTheory_ThK_Dbl_Box_DP_add
import Theorems.hex_30.hex_04.Thm_GlobalTheory_ThK_Dbl_Box_DP_add_left
import Theorems.hex_b1.hex_c1.Thm_GlobalTheory_ThK_Dbl_Box_DP_smul
import Theorems.hex_68.hex_18.Thm_GlobalTheory_ThK_Dbl_Box_DP_smul_left
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Box
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl.Dense
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {ψ : AddChar (AF F) ℂ}
variable {T : Module.End ℂ ((κ → AF F) → ℂ)} {g : (κ → AF F) × (κ → AF F) → (κ → AF F) × (κ → AF F)}
theorem solution (N : Submodule ℂ ((κ → AF F) → ℂ)) [FiniteDimensional ℂ N] (hN : N ≤ schA F κ) :
    ∃ N' : Submodule ℂ ((κ → AF F) → ℂ), FiniteDimensional ℂ N' ∧ ∀ a L, ∀ Φ ∈ N, DP a L Φ ∈ N' := by
  let b := Module.finBasis ℝ ((κ → mixedEmbedding.mixedSpace F) × ((κ → mixedEmbedding.mixedSpace F) →L[ℝ] ℝ))
  let l : _ → N →ₗ[ℂ] ((κ → AF F) → ℂ) := fun i =>
    ⟨⟨fun Φ => DP (b i).1 (b i).2 Φ.1, fun Φ Ψ => DP_add (hN Φ.2) (hN Ψ.2) _ _⟩, fun c Φ => DP_smul (hN Φ.2) c _ _⟩
  refine ⟨⨆ i, LinearMap.range (l i), inferInstance, fun a L Φ hΦ => ?_⟩
  have : ∀ q ∈ Submodule.span ℝ (Set.range b), DP q.1 q.2 Φ ∈ ⨆ i, LinearMap.range (l i) := fun q hq => by
    induction hq using Submodule.span_induction with
    | mem q h => obtain ⟨i, rfl⟩ := h; exact Submodule.mem_iSup_of_mem i ⟨⟨Φ, hΦ⟩, rfl⟩
    | zero => convert Submodule.zero_mem _; funext z; simp [DP]
    | add x y _ _ hx hy => rw [Prod.fst_add, Prod.snd_add, DP_add_left]; exact add_mem hx hy
    | smul t q _ h => rw [Prod.smul_fst, Prod.smul_snd, DP_smul_left]; exact Submodule.smul_mem _ _ h
  exact this (a, L) (b.span_eq ▸ trivial)
