-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwUnit.fac_descent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:57:12.334238+00:00
-- url     : https://prove2.me/submissions/ded96fbf-be44-43bf-8679-cf029011847f

import Mathlib
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum
import Definitions.hex_1d.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriUnipotentDatum
import Theorems.hex_60.hex_9d.Thm_GlobalTheory_CompanionTheory_IwUnit_fac_unique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.IwGLV
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwUnit
variable {G : Type*} [Group G]
namespace GlobalTheory.CompanionTheory.IwUnit
theorem _root_.solution (θ : G →* G) {A B C P : Subgroup G} (hB : B ≤ P) (hC : C ≤ P) (hAP : A ⊓ P = ⊥)
    (hBC : B ⊓ C = ⊥) (tA : ∀ x ∈ A, θ x ∈ A) (tB : ∀ x ∈ B, θ x ∈ B) (tC : ∀ x ∈ C, θ x ∈ C)
    {a b c : G} (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C) (h : θ (a * b * c) = a * b * c) :
    θ a = a ∧ θ b = b ∧ θ c = c :=
  fac_unique hB hC hAP hBC (tA _ ha) ha (tB _ hb) hb (tC _ hc) hc (by rwa [map_mul, map_mul] at h)
end GlobalTheory.CompanionTheory.IwUnit
