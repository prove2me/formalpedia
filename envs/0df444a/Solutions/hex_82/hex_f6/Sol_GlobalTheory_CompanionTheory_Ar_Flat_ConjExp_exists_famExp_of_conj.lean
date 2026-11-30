-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ConjExp.exists_famExp_of_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:26:17.781163+00:00
-- url     : https://prove2.me/submissions/77178725-ef05-40b3-9480-a00802e02658

import Mathlib
import Definitions.hex_b0.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DifferentiableOnStarStar
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_62.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FamilyExponentialConjugate
import Theorems.hex_08.hex_fd.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ConjExp_mem_per_famExpOfConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ConjExp
open Filter Topology GlobalTheory.CompanionTheory.Ar.Flat.Conj
local notation "κ" => spMap (starRingEnd ℂ)
local notation "δ" => spMap (dualMap (starRingEnd ℂ))
variable {R : Type} [CommRing R] {n : ℕ}
variable {G : Over (Sp R)} [GrpObj G] {g : ℕ} {M : LieModel G (𝟙 (Sp R)) (Fin g → R)} {ρ : ℝ}
  {ψ : (Fin n → ℂ) → (R →+* ℂ)}
variable (e' : Flat.FamExp G M (Metric.ball 0 ρ) (conjPts ψ))
namespace GlobalTheory.CompanionTheory.Ar.Flat.ConjExp
theorem _root_.solution : ∀ (R : Type) [CommRing R] (G : Over (Sp R)) [GrpObj G] (g n : ℕ) (M : LieModel G (𝟙 (Sp R)) (Fin g → R)) (ρ : ℝ) (ψ : (Fin n → ℂ) → (R →+* ℂ)) (e' : Flat.FamExp G M (Metric.ball 0 ρ) (Flat.Conj.conjPts ψ)), ∃ e : Flat.FamExp G M (Metric.ball 0 ρ) ψ, ∀ b p, p ∈ e.per b ↔ star p ∈ e'.per (star b) :=
  fun _ _ _ _ _ _ _ _ _ e' => ⟨famExpOfConj e', mem_per_famExpOfConj e'⟩
end GlobalTheory.CompanionTheory.Ar.Flat.ConjExp
