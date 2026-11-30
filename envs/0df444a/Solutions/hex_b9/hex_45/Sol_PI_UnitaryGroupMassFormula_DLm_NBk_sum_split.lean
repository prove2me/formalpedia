-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.NBk.sum_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:05:06.83197+00:00
-- url     : https://prove2.me/submissions/fb197863-b4e8-4d31-bab0-d27f152d3620

import Definitions.hex_20.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundVDefs
import Definitions.hex_99.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundV

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.DLm
open PI.UnitaryGroupMassFormula.DLm.NBk
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.DLm.NBk
theorem _root_.solution {M : Type*} [AddCommMonoid M] (f : Fin (2 * r + k + 1) → M) :
    ∑ i, f i = ∑ a : Fin r, f (eI k r a) + ∑ j : Fin (k + 1), f (wI k r j) + ∑ a : Fin r, f (esI k r a) := by
  have hinj : Function.Injective
      (Sum.elim (eI k r) (Sum.elim (wI k r) (esI k r)) : Fin r ⊕ (Fin (k + 1) ⊕ Fin r) → Fin (2 * r + k + 1)) := by
    rintro (a | j | a) (b | i | b) h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Fin.ext_iff, eI_val, wI_val, esI_val, Sum.inl.injEq,
        Sum.inr.injEq, reduceCtorEq] at h ⊢ <;>
      omega
  have hbij : Function.Bijective
      (Sum.elim (eI k r) (Sum.elim (wI k r) (esI k r)) : Fin r ⊕ (Fin (k + 1) ⊕ Fin r) → Fin (2 * r + k + 1)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  rw [← Fintype.sum_bijective _ hbij (fun x => f (Sum.elim (eI k r) (Sum.elim (wI k r) (esI k r)) x)) f
    (fun _ => rfl)]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, add_assoc]
end PI.UnitaryGroupMassFormula.DLm.NBk
