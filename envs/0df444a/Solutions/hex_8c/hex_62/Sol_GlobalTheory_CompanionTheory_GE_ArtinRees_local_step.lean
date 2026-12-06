-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.ArtinRees.local_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T19:47:29.299746+00:00
-- url     : https://prove2.me/submissions/50eec1c7-6abf-412b-8fa0-df569e838d9d

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_e0.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecsMapArrow
import Definitions.hex_ce.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSections
import Definitions.hex_d7.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectPullbackSections
import Definitions.hex_0c.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesSubobject
import Theorems.hex_0c.hex_30.Thm_GlobalTheory_CompanionTheory_GE_ArtinRees_resF_mem_pow
import Theorems.hex_0d.hex_4c.Thm_GlobalTheory_CompanionTheory_GE_ArtinRees_exists_res_eq_of_mem_pow
import Theorems.hex_5a.hex_90.Thm_GlobalTheory_CompanionTheory_GE_ArtinRees_isUnit_resO_basicOpen
import Theorems.hex_c3.hex_e3.Thm_GroundTheory_Arith_SchemeCoh_app_smul
import Theorems.hex_00.hex_35.Thm_GroundTheory_Arith_SchemeCoh_resF_app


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
theorem _root_.solution {E : X.Modules} [E.IsQuasicoherent] (D : Subobject E)
    [(D : X.Modules).IsQuasicoherent] {V : X.Opens} (hV : IsAffineOpen V) (k : ℕ)
    (hk : ∀ (n : ℕ) (x : Γ((D : X.Modules), V)), D.arrow.app V x ∈
        (Ideal.map (toFunctions (A := A) V) (I ^ (n + k)) • ⊤ : Submodule Γ(X, V) Γ(E, V)) →
      x ∈ (Ideal.map (toFunctions (A := A) V) (I ^ n) • ⊤ :
        Submodule Γ(X, V) Γ((D : X.Modules), V)))
    (f : Γ(X, V)) (n : ℕ) (x : Γ((D : X.Modules), X.basicOpen f))
    (hx : D.arrow.app _ x ∈ (Ideal.map (toFunctions (A := A) (X.basicOpen f)) (I ^ (n + k)) • ⊤ :
      Submodule Γ(X, X.basicOpen f) Γ(E, X.basicOpen f))) :
    x ∈ (Ideal.map (toFunctions (A := A) (X.basicOpen f)) (I ^ n) • ⊤ :
      Submodule Γ(X, X.basicOpen f) Γ((D : X.Modules), X.basicOpen f)) := by
  set u := resO (X.basicOpen_le f) f with hu
  obtain ⟨e₁, y', hy', hr₁⟩ := exists_res_eq_of_mem_pow I E hV f (n + k) _ hx
  obtain ⟨e₂, d', hd'⟩ := qcoh_exists_res_eq (D : X.Modules) hV f x
  have h0 : resF E (X.basicOpen_le f) (f ^ e₁ • D.arrow.app V d' - f ^ e₂ • y') = 0 := by
    rw [map_sub, resF_smul, resF_smul, resF_app, hd', Scheme.Modules.Hom.app_smul, hr₁, map_pow,
      map_pow, ← hu, smul_smul, smul_smul, mul_comm, sub_self]
  obtain ⟨e₃, he₃⟩ := qcoh_exists_pow_smul_eq_zero E hV f _ h0
  rw [smul_sub, sub_eq_zero] at he₃
  have hmem : D.arrow.app V (f ^ e₃ • f ^ e₁ • d') ∈
      (Ideal.map (toFunctions (A := A) V) (I ^ (n + k)) • ⊤ : Submodule Γ(X, V) Γ(E, V)) := by
    rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul, he₃]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hy')
  have h2 := resF_mem_pow I (D : X.Modules) (X.basicOpen_le f) n _ (hk n _ hmem)
  rw [resF_smul, resF_smul, hd', map_pow, map_pow, ← hu] at h2
  have hU : IsUnit (u ^ e₃ * u ^ e₁ * u ^ e₂) :=
    (((isUnit_resO_basicOpen f).pow e₃).mul ((isUnit_resO_basicOpen f).pow e₁)).mul
      ((isUnit_resO_basicOpen f).pow e₂)
  rw [smul_smul, smul_smul] at h2
  exact (Submodule.smul_mem_iff_of_isUnit _ hU).mp h2
end GlobalTheory.CompanionTheory.GE.ArtinRees
