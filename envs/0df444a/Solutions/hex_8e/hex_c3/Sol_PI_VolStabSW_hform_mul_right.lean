-- Prove2me | solution 1 for PI.VolStabSW.hform_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:00:52.235877+00:00
-- url     : https://prove2.me/submissions/e941f5b8-ebe4-49d5-9c0c-26890920f5df

import Mathlib
import Definitions.hex_2b.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensHL
import Definitions.hex_c7.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DensVDx
import Definitions.hex_e2.hex_85.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensHH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PI.VolFromSW
  Matrix
variable {A : Type} [CommRing A] (s : A →+* A)
namespace PI.VolStabSW
theorem _root_.solution {M a : ℕ} (Jm : Matrix (Fin M) (Fin M) A) (Y : Fin a → Fin M → A)
    (C : Matrix (Fin a) (Fin a) A) (i j : Fin a) :
    Formalism.UG.hform s Jm (Y i) (fun l => ∑ k, C j k * Y k l) =
      ∑ k, Formalism.UG.hform s Jm (Y i) (Y k) * C j k := by
  calc Formalism.UG.hform s Jm (Y i) (fun l => ∑ k, C j k * Y k l)
      = ∑ p, ∑ q, ∑ k, s (Y i p) * Jm p q * (C j k * Y k q) := by
        simp only [Formalism.UG.hform, Finset.mul_sum]
    _ = ∑ p, ∑ k, ∑ q, s (Y i p) * Jm p q * (C j k * Y k q) :=
        Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ k, ∑ p, ∑ q, s (Y i p) * Jm p q * (C j k * Y k q) := Finset.sum_comm
    _ = ∑ k, Formalism.UG.hform s Jm (Y i) (Y k) * C j k := by
        simp only [Formalism.UG.hform, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ =>
          Finset.sum_congr rfl fun q _ => by ring
end PI.VolStabSW
