-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.cc_edge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:43:42.288212+00:00
-- url     : https://prove2.me/submissions/5a8618e9-7f1e-44ab-b4da-4bf8c98e4d4b

import Definitions.hex_25.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudDefs
import Definitions.hex_9b.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ResidueClassCountOfTensorBasisInclusion
import Definitions.hex_19.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CcDualWtAnti
import Theorems.hex_2e.hex_bb.Thm_Formalism_MainNotions_flipOneThree_Pf_cc_D_one
import Theorems.hex_cd.hex_6b.Thm_Formalism_MainNotions_flipOneThree_Pf_cc_D_mul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_12.hex_35.Thm_Formalism_MainNotions_flipOneThree_Pf_edgeLat_RS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility
variable {p n' : ℕ} (R : RS p n') {m : ℕ}
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (e : Edge R.W R.Qq (m + 1)) (he : IsEdge p n' 1 e) :
    ∃ G : Fin n' → Matrix (Fin (m + 1)) (Fin (m + 1)) R.Kf, (∀ s, IsUnit (G s).det) ∧
      (fun s : Fin n' => extO R.O R.ι R.σ s.val e.src) = famD R.O G 1 ∧
      (fun s : Fin n' => LeAt p R.ι R.σ R.w s.val e) = famD R.O G (algebraMap R.O R.Kf R.w) ∧
      (fun s : Fin n' => extO R.O R.ι R.σ s.val e.tgt) =
        famD R.O G (algebraMap R.O R.Kf R.w * algebraMap R.O R.Kf R.w) := by
  obtain ⟨gs, hg, h1, h2, h3⟩ := edgeLat_RS R e he
  refine ⟨fun s => gs s.val, fun s => hg _, ?_, ?_, ?_⟩
  · funext s
    unfold famD
    rw [cc_D_one, mul_one, h1]
  · funext s
    unfold famD
    rw [h2]
  · funext s
    unfold famD
    rw [h3, Matrix.mul_assoc, cc_D_mul]
end Formalism.MainNotions.flipOneThree.Pf
