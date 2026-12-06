-- Prove2me | solution 2 for GlobalTheory.SelfDualDetNorm.detId_normOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T22:22:42.43475+00:00
-- url     : https://prove2.me/submissions/afcf4046-e059-473f-9734-10dfb443df09

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_3a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelDetIdealSelfDualNormOne
import Theorems.hex_72.hex_c5.Thm_GlobalTheory_SelfDualDetNorm_star_eq_conj
import Theorems.hex_b0.hex_2f.Thm_GlobalTheory_SelfDualDetNorm_isSdLat_of_isSDLat
import Theorems.hex_23.hex_01.Thm_Formalism_L2_Indef_IndefRows_detId
import Theorems.hex_59.hex_70.Thm_GlobalTheory_CharValCompare_normOne_detI


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker
open GlobalTheory GlobalTheory.SelfDualDetNorm
namespace GlobalTheory.SelfDualDetNorm
theorem _root_.solution : ∀ (D : D7) (N : ℕ) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)),
    StandardLatticesGL3.SD D L → TaylorLogMetric.N1 D (TaylorLogMetric.detId D (StandardLatticesGL3.stdL D N) L) := by
  intro D N L hL
  letI := D.host.cmStar
  obtain ⟨J, hJ, hIJ⟩ := GlobalTheory.CharValCompare.normOne_detI (isSdLat_of_isSDLat L hL)
  refine ⟨J, fun x => by rw [hJ, star_eq_conj]; exact Iff.rfl, ?_⟩
  exact hIJ
end GlobalTheory.SelfDualDetNorm
