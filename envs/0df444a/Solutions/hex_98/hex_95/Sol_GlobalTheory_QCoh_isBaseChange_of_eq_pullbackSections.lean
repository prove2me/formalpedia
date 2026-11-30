-- Prove2me | solution 1 for GlobalTheory.QCoh.isBaseChange_of_eq_pullbackSections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:16:44.903682+00:00
-- url     : https://prove2.me/submissions/c01c05ee-9e3a-4ee4-bc7a-da66b05608f9

import Mathlib
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsQuasicoherentOfForallExistsAffine
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_1d.hex_6d.Thm_GlobalTheory_QCoh_appLEModule_smul
import Theorems.hex_b1.hex_8a.Thm_GlobalTheory_QCoh_isBaseChange_pullbackSections
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply


attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite TensorProduct
universe u
noncomputable section
open GlobalTheory GlobalTheory.QCoh
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (G : Y.Modules) {U : X.Opens} {V : Y.Opens}
variable [G.IsQuasicoherent]
namespace GlobalTheory.QCoh
theorem _root_.solution (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (e : U ≤ f ⁻¹ᵁ V) [alg : Algebra Γ(Y, V) Γ(X, U)]
    [mod : Module Γ(Y, V) Γ((Scheme.Modules.pullback f).obj G, U)]
    [IsScalarTower Γ(Y, V) Γ(X, U) Γ((Scheme.Modules.pullback f).obj G, U)]
    (halg : ∀ r, algebraMap Γ(Y, V) Γ(X, U) r = f.appLE V U e r)
    (l : Γ(G, V) →ₗ[Γ(Y, V)] Γ((Scheme.Modules.pullback f).obj G, U))
    (hl : ∀ s, l s = pullbackSections f G e s) : IsBaseChange Γ(X, U) l := by
  obtain rfl : mod = appLEModule f _ e := Module.ext' _ _ fun r s ↦ by
    rw [appLEModule_smul, ← halg, algebraMap_smul]
  obtain rfl : alg = appLEAlgebra f e := Algebra.algebra_ext _ _ halg
  letI := appLEModule f ((Scheme.Modules.pullback f).obj G) e
  obtain rfl : l = pullbackSections f G e := LinearMap.ext hl
  exact isBaseChange_pullbackSections f G hU hV e
end GlobalTheory.QCoh
