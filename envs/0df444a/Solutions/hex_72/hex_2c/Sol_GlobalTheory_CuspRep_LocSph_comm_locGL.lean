-- Prove2me | solution 1 for GlobalTheory.CuspRep.LocSph.comm_locGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:49:06.479052+00:00
-- url     : https://prove2.me/submissions/19f59231-3441-4574-b49c-b153054a7d60

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_42.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFixedOfMemISup
import Theorems.hex_63.hex_70.Thm_GlobalTheory_CuspRep_LocSph_gl_ext
import Theorems.hex_97.hex_cb.Thm_GlobalTheory_CuspRep_pLoc_locGL_of_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep Topology Matrix Filter
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.LocSph
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace GlobalTheory.CuspRep.LocSph
theorem _root_.solution (w : HeightOneSpectrum (𝓞 E)) (k : GL (Fin a) (Af E))
    (hk : GeneralLinearGroup.map (pLoc E w) k = 1) (g : GL (Fin a) (w.adicCompletion E)) :
    k * locGL E a w g = locGL E a w g * k := by
  refine gl_ext fun v => ?_
  rw [map_mul, map_mul]
  by_cases h : v = w
  · subst h; rw [hk, one_mul, mul_one]
  · rw [pLoc_locGL_of_ne h, one_mul, mul_one]
end GlobalTheory.CuspRep.LocSph
