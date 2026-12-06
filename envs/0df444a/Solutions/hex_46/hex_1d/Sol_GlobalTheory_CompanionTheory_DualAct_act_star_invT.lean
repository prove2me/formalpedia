-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DualAct.act_star_invT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T20:45:44.244053+00:00
-- url     : https://prove2.me/submissions/e93049d9-849e-47cb-ba9a-7279ebad59be

import Mathlib
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_2e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartStarInvT
import Theorems.hex_33.hex_63.Thm_GlobalTheory_CompanionTheory_DualAct_invT_infGL
import Theorems.hex_b0.hex_20.Thm_GlobalTheory_CompanionTheory_DualAct_invT_finGL
import Theorems.hex_16.hex_81.Thm_GlobalTheory_CompanionTheory_DualAct_invT_toUnits
import Theorems.hex_99.hex_0b.Thm_GlobalTheory_CompanionTheory_DualAct_lieD_star_invT
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair GlobalTheory.DiscSpec GlobalTheory.SmGL GlobalTheory.ThetaPull
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DualAct
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CompanionTheory.DualAct
theorem _root_.solution (o : Op E a) (φ ψ χ : Sm E a)
    (hψ : ∀ g, ψ.1 g = star (φ.1 (invT a (Ad E) g)))
    (hχ : ∀ g, χ.1 g = star ((act (invTOp o) φ).1 (invT a (Ad E) g))) :
    act o ψ = χ := by
  refine Subtype.ext <| funext fun g => ?_
  rw [hχ]
  cases o with
  | fin k =>
    change ψ.1 (g * finGL E a k) = star (φ.1 (invT a (Ad E) g * finGL E a (invT a (Af E) k)))
    rw [hψ, map_mul, invT_finGL]
  | cpt k =>
    change ψ.1 (g * infGL E a (Unitary.toUnits k)) =
      star (φ.1 (invT a (Ad E) g * infGL E a (Unitary.toUnits (barK k))))
    rw [hψ, map_mul, invT_infGL, invT_toUnits]
  | lie X =>
    have e : ψ.1 = fun g => star (φ.1 (invT a (Ad E) g)) := funext hψ
    change lieD X ψ.1 g = star (lieD (toL (-(Matrix.of X)ᵀ)) φ.1 (invT a (Ad E) g))
    rw [e, lieD_star_invT X φ.2 g]
end GlobalTheory.CompanionTheory.DualAct
