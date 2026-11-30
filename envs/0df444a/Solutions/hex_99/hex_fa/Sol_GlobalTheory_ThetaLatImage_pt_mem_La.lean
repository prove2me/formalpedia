-- Prove2me | solution 1 for GlobalTheory.ThetaLatImage.pt_mem_La
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:00:36.687201+00:00
-- url     : https://prove2.me/submissions/cefe1324-cb72-46c7-a93a-316b895356a8

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_38.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeImageRationalHomLattice
import Theorems.hex_be.hex_18.Thm_GlobalTheory_ThetaLatImage_pt_zero
import Theorems.hex_2f.hex_b2.Thm_GlobalTheory_ThetaLatImage_pt_add
import Theorems.hex_15.hex_a7.Thm_GlobalTheory_ThetaLatImage_pt_smulK
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
open GlobalTheory GlobalTheory.ThetaLatImage
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {N N' : ℕ}
namespace GlobalTheory.ThetaLatImage
theorem _root_.solution {L : Lat D N} {L' : Lat D N'} {z : Matrix (Fin N') (Fin N) D.host.E}
    (hz : z ∈ RL D cc L L') (o : 𝓞 D.host.E) :
    pt D (tor0 D cc δ) δ (o • z) ∈ La D (tor0 D cc δ) L L' := by
  induction hz using Submodule.span_induction generalizing o with
  | mem z hz =>
    obtain ⟨t, ht, A, hA, rfl⟩ := hz
    induction ht using Submodule.span_induction generalizing o with
    | mem t ht =>
      obtain ⟨c, hc, a, ha, rfl⟩ := ht
      rw [mul_smul, smul_comm, ← pt_smulK]
      exact AddSubgroup.subset_closure ⟨_, AddSubgroup.subset_closure ⟨c, hc, rfl⟩, _,
        Submodule.smul_mem _ o (Submodule.subset_span ⟨a, ha, A, hA, rfl⟩), rfl⟩
    | zero => rw [zero_smul, smul_zero, pt_zero]; exact zero_mem _
    | add t t' _ _ h h' => rw [add_smul, smul_add, pt_add]; exact add_mem (h o) (h' o)
    | smul o' t _ h => rw [smul_assoc, smul_smul]; exact h _
  | zero => rw [smul_zero, pt_zero]; exact zero_mem _
  | add t t' _ _ h h' => rw [smul_add, pt_add]; exact add_mem (h o) (h' o)
  | smul o' t _ h => rw [smul_smul]; exact h _
end GlobalTheory.ThetaLatImage
