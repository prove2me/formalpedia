-- Prove2me | solution 1 for GlobalTheory.UnipKill.hypRot_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T17:39:23.979239+00:00
-- url     : https://prove2.me/submissions/87659d28-0df4-4a3c-9554-9e249cc811b2

import Mathlib
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Definitions.hex_1c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryStabilizerScalingIsotropic
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.FD NumberField GlobalTheory.UnipKill
open GlobalTheory GlobalTheory.UnipKill
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
namespace GlobalTheory.UnipKill
theorem _root_.solution (X : Data E N) {s : E} (hs : IsIntegral ℤ s) {v : Fin N → E}
    (hv : v ∈ X.Λ) : s • v ∈ X.Λ := by
  have : s • v = (⟨s, hs⟩ : 𝓞 E) • v := by
    rw [← algebraMap_smul E (⟨s, hs⟩ : 𝓞 E) v]; rfl
  rw [this]; exact X.Λ.smul_mem _ hv
end GlobalTheory.UnipKill
