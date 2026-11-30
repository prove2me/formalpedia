-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Ar_ArchBd_eval__div_eq_zero_4788bc993c2f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:55:45.106381+00:00
-- url     : https://prove2.me/submissions/d20f877b-f54e-4ff1-bf32-d1b4199790c9

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
import Definitions.hex_29.hex_88.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GfForms
import Definitions.hex_75.hex_67.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArchimedeanValueBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ArchBd
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.ArchBd
theorem _root_.solution {S R T : Type} [CommRing S] [CommRing R] [Field T] (α : S →+* R) (β : S →+* T)
    (hk : ∀ f, α f = 0 → β f = 0) (P : Polynomial S) (t : R) (r s : S) (ht : P.eval₂ α t = 0)
    (hts : α s * t = α r) (hs : β s ≠ 0) : P.eval₂ β (β r / β s) = 0 := by
  have h1 : (Polynomial.scaleRoots P s).eval₂ α (α r) = 0 := by
    rw [← hts, Polynomial.scaleRoots_eval₂_mul, ht, mul_zero]
  rw [Polynomial.eval₂_at_apply] at h1
  have h2 := hk _ h1
  rw [← Polynomial.eval₂_at_apply, show β r = β s * (β r / β s) by field_simp,
    Polynomial.scaleRoots_eval₂_mul] at h2
  exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ hs)
end GlobalTheory.CompanionTheory.Ar.ArchBd
