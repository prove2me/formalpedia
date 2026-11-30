-- Prove2me | solution 1 for PI.VolStabSW.intA_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:15:07.622826+00:00
-- url     : https://prove2.me/submissions/5678b2f8-8a08-41a3-a29a-8f79d6c8ac9c

import Mathlib
import Definitions.hex_2b.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensHL
import Definitions.hex_c7.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DensVDx
import Definitions.hex_e2.hex_85.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensHH
import Theorems.hex_82.hex_f7.Thm_PI_VolStabSW_intA_zero
import Theorems.hex_49.hex_eb.Thm_PI_VolStabSW_intA_add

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {d : ℕ}
  (b : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F))
variable {b v}
namespace PI.VolStabSW
theorem _root_.solution {ι : Type} (t : Finset ι) (f : ι → Fv F v ⊗[F] E) (hf : ∀ i ∈ t, intA b v (f i)) :
    intA b v (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using intA_zero
  | insert x t hx ih =>
    rw [Finset.sum_insert hx]
    exact intA_add (hf x (Finset.mem_insert_self x t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
end PI.VolStabSW
