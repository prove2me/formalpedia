-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.ArtinRees.exists_const_of_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:49:38.827159+00:00
-- url     : https://prove2.me/submissions/36a0be4e-b82a-4128-84c2-01a63142d718

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_e0.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecsMapArrow
import Definitions.hex_ce.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSections
import Definitions.hex_d7.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectPullbackSections
import Definitions.hex_0c.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesSubobject
import Theorems.hex_c3.hex_e3.Thm_GroundTheory_Arith_SchemeCoh_app_smul
import Theorems.hex_42.hex_24.Thm_GroundTheory_Arith_SchemeCoh_injective_app_of_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.ArtinRees
variable {X : Scheme.{0}} {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) [X.Over (Spec (.of A))]
namespace GlobalTheory.CompanionTheory.GE.ArtinRees
theorem _root_.solution {E : X.Modules} (D : Subobject E) (V : X.Opens)
    [IsNoetherianRing Γ(X, V)] [Module.Finite Γ(X, V) Γ(E, V)] :
    ∃ k : ℕ, ∀ (n : ℕ) (x : Γ((D : X.Modules), V)), D.arrow.app V x ∈
        (Ideal.map (toFunctions (A := A) V) (I ^ (n + k)) • ⊤ : Submodule Γ(X, V) Γ(E, V)) →
      x ∈ (Ideal.map (toFunctions (A := A) V) (I ^ n) • ⊤ :
        Submodule Γ(X, V) Γ((D : X.Modules), V)) := by
  let φ : Γ((D : X.Modules), V) →ₗ[Γ(X, V)] Γ(E, V) :=
    { toFun := D.arrow.app V
      map_add' := map_add _
      map_smul' := Scheme.Modules.Hom.app_smul D.arrow }
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul (Ideal.map (toFunctions (A := A) V) I)
    (LinearMap.range φ)
  refine ⟨k, fun n x hx ↦ ?_⟩
  rw [Ideal.map_pow] at hx ⊢
  have h1 : φ x ∈ (Ideal.map (toFunctions (A := A) V) I) ^ (n + k) • (⊤ : Submodule Γ(X, V) Γ(E, V)) ⊓
      LinearMap.range φ := ⟨hx, ⟨x, rfl⟩⟩
  rw [hk (n + k) (by omega), Nat.add_sub_cancel] at h1
  have h2 : (Ideal.map (toFunctions (A := A) V) I) ^ n •
      ((Ideal.map (toFunctions (A := A) V) I) ^ k • (⊤ : Submodule Γ(X, V) Γ(E, V)) ⊓ LinearMap.range φ) ≤
      ((Ideal.map (toFunctions (A := A) V) I) ^ n • (⊤ : Submodule Γ(X, V) Γ((D : X.Modules), V))).map φ := by
    rw [Submodule.map_smul'', Submodule.map_top]
    exact Submodule.smul_mono le_rfl inf_le_right
  obtain ⟨y, hy, hyx⟩ := h2 h1
  rwa [injective_app_of_mono D.arrow V hyx] at hy
end GlobalTheory.CompanionTheory.GE.ArtinRees
