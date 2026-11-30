-- Prove2me | solution 1 for GlobalTheory.CoordinateEmbeddingSplits.Splits.fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:10:12.013929+00:00
-- url     : https://prove2.me/submissions/9a75989f-f948-4f94-8659-d05f818814bf

import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_10.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousOfMem
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.CoordinateEmbeddingSplits
variable {G : Type} [Mul G]
namespace GlobalTheory.CoordinateEmbeddingSplits
namespace Splits
theorem _root_.solution {A : Subalgebra ℂ (G → ℂ)} {p : G → ℂ} (h : Splits A p) :
    ∃ (m : ℕ) (a b : Fin m → G → ℂ), (∀ i, a i ∈ A ∧ b i ∈ A) ∧
      ∀ x k, p (x * k) = ∑ i, a i x * b i k := by
  obtain ⟨ι, _, a, b, hab, h⟩ := h
  refine ⟨Fintype.card ι, fun i => a ((Fintype.equivFin ι).symm i), fun i => b ((Fintype.equivFin ι).symm i),
    fun i => hab _, fun x k => ?_⟩
  rw [h]
  exact (Equiv.sum_comp (Fintype.equivFin ι).symm fun i => a i x * b i k).symm
end Splits
end GlobalTheory.CoordinateEmbeddingSplits
