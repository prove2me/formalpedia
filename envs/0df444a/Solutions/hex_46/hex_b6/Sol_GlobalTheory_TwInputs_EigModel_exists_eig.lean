-- Prove2me | solution 1 for GlobalTheory.TwInputs.EigModel.exists_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:22:21.056877+00:00
-- url     : https://prove2.me/submissions/4de4000a-84ee-460a-a904-300f2729d969

import Mathlib
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_75.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivSupOfIsotypicPartsInternalDirectSum
import Definitions.hex_f9.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsTripleForOfOff
import Definitions.hex_49.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MeetsReferenceOfMeetsAll

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwInputs GlobalTheory.TwInputs.EigModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.IntegralHeckeForms Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open GlobalTheory.Triple (heckeVal satake muBase)
variable {D : D7}
variable {cf : CharFrame D} {Rw : RowSide D} {Sb : Finset (PlE D.host)} {eig : ℕ → D.what₂.FT → ℕ → PlE D.host → ↥D.LL0}
namespace GlobalTheory.TwInputs.EigModel
theorem _root_.solution (hR : RowParam D Rw) (hS : ∀ k, placesOver D.host.E (D.host.g k) ⊆ (Sb : Set (PlE D.host)))
    (hv : ∀ (j : Fin D.R.m) σ π, D.what₂.isot (j.1 + 1) σ ≠ ⊥ → D.nd.goodRow σ → GlobalTheory.EigTie.IsRowPar Rw σ π →
      ∀ k P, IsSplitPl D.host P → P ∉ Sb → ∃ x : ↥D.LL0, D.what₂.embLL (x : D.what₂.LL) = heckeVal (cf.mu0 j) π k P) :
    ∃ eig, EigTrue D cf Rw Sb eig := by
  have H : ∀ (j : ℕ) σ k P, ∃ x : ↥D.LL0, ∀ j' : Fin D.R.m, j'.1 + 1 = j → D.what₂.isot (j'.1 + 1) σ ≠ ⊥ → D.nd.goodRow σ →
      IsSplitPl D.host P → P ∉ Sb → ∃ π, GlobalTheory.EigTie.IsRowPar Rw σ π ∧
        D.what₂.embLL (x : D.what₂.LL) = heckeVal (cf.mu0 j') π k P := by
    intro j σ k P
    by_cases h : ∃ j' : Fin D.R.m, j'.1 + 1 = j ∧ D.what₂.isot (j'.1 + 1) σ ≠ ⊥ ∧ D.nd.goodRow σ ∧ IsSplitPl D.host P ∧ P ∉ Sb
    · obtain ⟨j', e, h1, h2, h3, h4⟩ := h
      obtain ⟨π, hπ⟩ := hR (j'.1 + 1) (by omega) j'.2 σ h1 h2
      obtain ⟨x, hx⟩ := hv j' σ π h1 h2 hπ k P h3 h4
      refine ⟨x, fun j'' e' _ _ _ _ => ⟨π, hπ, ?_⟩⟩
      obtain rfl : j'' = j' := Fin.ext (by omega)
      exact hx
    · exact ⟨0, fun j' e h1 h2 h3 h4 => (h ⟨j', e, h1, h2, h3, h4⟩).elim⟩
  choose eig heig using H
  refine ⟨eig, fun j σ h1 h2 P hP hP' => ⟨?_, fun k _ _ => ?_⟩⟩
  · obtain ⟨π, hπ⟩ := hR (j.1 + 1) (by omega) j.2 σ h1 h2
    rw [← hπ.2 P hP]
    exact hπ.1.unr P fun k hk => hP' (hS k hk)
  · obtain ⟨π, hπ, e⟩ := heig (j.1 + 1) σ k P j rfl h1 h2 hP hP'
    rw [e, heckeVal, satake, hπ.2 P hP]
end GlobalTheory.TwInputs.EigModel
