-- Prove2me | solution 1 for GlobalTheory.DetInv.surjective_of_pow_mem_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:12:50.326154+00:00
-- url     : https://prove2.me/submissions/65fc4ef9-10c9-4c40-b9ab-525c3f1953d3

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_a6.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantFrameComparisonStatement
import Definitions.hex_6d.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaProjectionStatement
import Definitions.hex_3d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaProjectionIntertwiningStatement
import Definitions.hex_17.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTensorExists
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomsDvrCardEqFinrank
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Definitions.hex_24.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrAlphaDeterminantProperty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv
namespace GlobalTheory.DetInv
theorem _root_.solution {C V ι : Type} [Field C] [AddCommGroup V] [Module C V]
    [Finite ι] {N : ℕ} (Φ : V →ₗ[C] (ι → Fin N → C)) (x : ι → C) (hx : Function.Injective x)
    (h : ∀ (i : Fin N) (k : ℕ),
      (fun σ => (Pi.single i (x σ ^ k) : Fin N → C)) ∈ LinearMap.range Φ) :
    Function.Surjective Φ := by
  classical
  haveI := Fintype.ofFinite ι
  have h1 : ∀ (i : Fin N) (c : ι → C),
      (fun σ => (Pi.single i (c σ) : Fin N → C)) ∈ LinearMap.range Φ := by
    intro i c
    set Q := Lagrange.interpolate Finset.univ x c with hQ
    have e : (fun σ => (Pi.single i (c σ) : Fin N → C)) =
        ∑ k ∈ Finset.range (Q.natDegree + 1),
          Q.coeff k • fun σ => (Pi.single i (x σ ^ k) : Fin N → C) := by
      funext σ j
      have hc : c σ = ∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k * x σ ^ k := by
        rw [← Polynomial.eval_eq_sum_range, hQ,
          Lagrange.eval_interpolate_at_node c hx.injOn (Finset.mem_univ σ)]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs
      · exact hc
      · simp
    rw [e]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (h i k)
  intro y
  have e : y = ∑ i : Fin N, fun σ => (Pi.single i (y σ i) : Fin N → C) := by
    funext σ j
    simp [Finset.sum_apply, Pi.single_apply]
  have : y ∈ LinearMap.range Φ := by
    rw [e]
    exact Submodule.sum_mem _ fun i _ => h1 i _
  exact this
end GlobalTheory.DetInv
