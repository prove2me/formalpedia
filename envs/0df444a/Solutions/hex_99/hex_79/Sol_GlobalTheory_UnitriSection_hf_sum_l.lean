-- Prove2me | solution 1 for GlobalTheory.UnitriSection.hf_sum_l
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:38:43.103591+00:00
-- url     : https://prove2.me/submissions/4d1a41e3-abb5-43a4-a3b6-88665d9320d1

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_13.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousUnitriangularSection
import Theorems.hex_29.hex_d8.Thm_GlobalTheory_UnitriSection_hf_add_l
import Theorems.hex_c5.hex_09.Thm_GlobalTheory_UnitriSection_hf_smul_l

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
noncomputable section
open GlobalTheory GlobalTheory.UnitriSection
open Matrix
variable {A : Type} [CommRing A] {n : ℕ} (s : A →+* A) (J : Matrix (Fin n) (Fin n) A)
namespace GlobalTheory.UnitriSection
theorem _root_.solution {ι : Type} (t : Finset ι) (c : ι → A) (x : ι → Fin n → A) (z : Fin n → A) :
    Formalism.UG.hform s J (∑ i ∈ t, c i • x i) z = ∑ i ∈ t, s (c i) * Formalism.UG.hform s J (x i) z := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Formalism.UG.hform]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hf_add_l, hf_smul_l, ih]
end GlobalTheory.UnitriSection
