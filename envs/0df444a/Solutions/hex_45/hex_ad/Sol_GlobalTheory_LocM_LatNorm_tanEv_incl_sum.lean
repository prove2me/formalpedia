-- Prove2me | solution 1 for GlobalTheory.LocM.LatNorm.tanEv_incl_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T23:41:17.049016+00:00
-- url     : https://prove2.me/submissions/31ef1e95-f7c7-413d-987e-b8a68d159124

import Mathlib
import Definitions.hex_51.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsPrincipalMapDifferent
import Definitions.hex_48.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDROfAllStepsHold
import Definitions.hex_76.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepHoldsLocalTangentFrames
import Definitions.hex_d9.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsMapUnique
import Definitions.hex_4c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepAt
import Definitions.hex_b1.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeStepFrameFiber
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_aa.hex_9b.Thm_GlobalTheory_LocM_tanEv_add
import Theorems.hex_eb.hex_cc.Thm_GlobalTheory_LocM_tanEv_smul
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.LatNorm
open GlobalTheory.Twist (resM app_resM)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
namespace GlobalTheory.LocM.LatNorm
theorem _root_.solution {B : Mdl Y i₀} (L : Lat B) {k : Type} [CommRing k] {x : Sp k ⟶ B.X}
    {v : Sp (DualNumber k) ⟶ B.t.G.left} (hv : IsTanAtG B.t x v) {O : B.X.Opens} (hO : ⊤ ≤ x ⁻¹ᵁ O) {n : ℕ}
    (c : Fin n → Γ(B.X, O)) (s : Fin n → Γ(L.N.toMod, O)) :
    tanEv B.t hv hO (L.N.incl.app O (∑ i, c i • s i)) =
      ∑ i, (Scheme.ΓSpecIso (.of k)).hom (x.appLE O ⊤ hO (c i)) * tanEv B.t hv hO (L.N.incl.app O (s i)) := by
  let f : Γ(B.om, O) →+ k := AddMonoidHom.mk' (tanEv B.t hv hO) (tanEv_add B.t hv hO)
  have e : tanEv B.t hv hO (L.N.incl.app O (∑ i, c i • s i)) = f (L.N.incl.app O (∑ i, c i • s i)) := rfl
  rw [e, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Scheme.Modules.Hom.app_smul]
  exact tanEv_smul B.t hv hO _ _
end GlobalTheory.LocM.LatNorm
