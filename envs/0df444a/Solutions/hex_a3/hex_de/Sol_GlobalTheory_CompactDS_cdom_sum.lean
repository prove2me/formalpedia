-- Prove2me | solution 1 for GlobalTheory.CompactDS.cdom_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:19:43.312419+00:00
-- url     : https://prove2.me/submissions/037a524a-d75c-4568-81b9-cb06e222dd3d

import Mathlib
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasModelOfAntitone
import Theorems.hex_9e.hex_88.Thm_GlobalTheory_CompactDS_cdom_refl
import Theorems.hex_3f.hex_61.Thm_GlobalTheory_CompactDS_cdom_add
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.Mem.Vol
open scoped TensorProduct InnerProductSpace Kronecker
open GlobalTheory GlobalTheory.CompactDS
variable {N : ℕ}
namespace GlobalTheory.CompactDS
theorem _root_.solution {ε : Fin N → Bool} {T : Type} (s : Finset T) {μ Λ : T → Fin N → ℝ}
    (h : ∀ t, CDom ε (μ t) (Λ t)) : CDom ε (∑ t ∈ s, μ t) (∑ t ∈ s, Λ t) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact cdom_refl _ _
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact cdom_add (h a) ih
end GlobalTheory.CompactDS
