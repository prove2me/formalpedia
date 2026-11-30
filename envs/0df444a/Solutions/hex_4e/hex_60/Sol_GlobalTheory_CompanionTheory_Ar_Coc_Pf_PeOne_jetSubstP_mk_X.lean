-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Coc.Pf.PeOne.jetSubstP_mk_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:56:21.454758+00:00
-- url     : https://prove2.me/submissions/417f150e-9188-4b13-bee5-7c4c65b66495

import Mathlib
import Definitions.hex_65.hex_88.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JetLeftMem
import Definitions.hex_3c.hex_de.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermFrobeniusTorsionJetStatement
import Definitions.hex_f4.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermFrobeniusTorsionSection

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Coc
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Coc GlobalTheory.CompanionTheory.Ar.Coc.Pf GlobalTheory.CompanionTheory.Ar.Coc.Pf.PeOne
namespace GlobalTheory.CompanionTheory.Ar.Coc.Pf.PeOne
theorem _root_.solution {S : Type} [CommRing S] {κ κ' : Type} (m : ℕ) (φ : κ → MvPolynomial κ' S) (i : κ) :
    jetSubstP m φ (Ideal.Quotient.mk _ (MvPolynomial.X i)) =
      Ideal.Quotient.mk _ (φ i - MvPolynomial.C (MvPolynomial.constantCoeff (φ i))) := by
  show Ideal.Quotient.mk _ (MvPolynomial.aeval _ (MvPolynomial.X i)) = _
  rw [MvPolynomial.aeval_X]
end GlobalTheory.CompanionTheory.Ar.Coc.Pf.PeOne
