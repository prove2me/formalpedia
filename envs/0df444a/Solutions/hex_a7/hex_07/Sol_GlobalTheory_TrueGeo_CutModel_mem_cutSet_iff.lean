-- Prove2me | solution 1 for GlobalTheory.TrueGeo.CutModel.mem_cutSet_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T18:55:13.27281+00:00
-- url     : https://prove2.me/submissions/f7d4f666-6cc7-416d-8f78-ab4433425ae9

import Mathlib
import Definitions.hex_b3.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTangent
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_c9.hex_46.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsTangentOrigin
import Theorems.hex_3a.hex_30.Thm_GlobalTheory_TrueGeo_CutModel_valAt_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.ProjVar GlobalTheory.ProjSpace Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.CutModel
variable {F : Type} [Field F] [NumberField F] (Y : Var F) (E : Type) [Field E] [NumberField E] [Algebra F E] {n : ℕ}
  (w : Fin n → Y.Fn) (c : Fin Y.dim → Fin n → 𝓞 E)
omit [NumberField F] [NumberField E]
namespace GlobalTheory.TrueGeo.CutModel
theorem _root_.solution (y : GeomPt Y E) {k : Fin n} (hk : GenAt Y w (below y.1) k) :
    y ∈ cutSet Y E w c ↔ ∀ i, ∑ l, coef Y E c i l * valAt y.1 (w l / w k) = 0 := by
  refine ⟨fun h => h k hk, fun h k' hk' i => ?_⟩
  have e (l) : valAt y.1 (w l / w k') = valAt y.1 (w l / w k) * valAt y.1 (w k / w k') := by
    rw [← valAt_mul _ (hk.2 l) (hk'.2 k)]
    rw [div_mul_div_cancel₀ hk.1]
  rw [Finset.sum_congr rfl fun l _ => by rw [e l, ← mul_assoc], ← Finset.sum_mul, h i, zero_mul]
end GlobalTheory.TrueGeo.CutModel
