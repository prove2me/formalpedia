-- Prove2me | solution 1 for GlobalTheory.TwInputs.EigModel.eig_twist
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:30:15.563799+00:00
-- url     : https://prove2.me/submissions/b9d365db-28cf-484e-b736-c492a0562721

import Mathlib
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_75.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivSupOfIsotypicPartsInternalDirectSum
import Definitions.hex_f9.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsTripleForOfOff
import Definitions.hex_49.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MeetsReferenceOfMeetsAll
import Theorems.hex_ef.hex_88.Thm_GlobalTheory_TwInputs_EigModel_eig_eq_heckeVal
import Theorems.hex_3a.hex_7b.Thm_GlobalTheory_TwInputs_EigModel_heckeVal_mul
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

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
theorem solution (h : EigTrue D cf Rw Sb eig) (l : ℕ) (j : Fin D.R.m) {σ} (h1 : D.what₂.isot (j.1 + 1) σ ≠ ⊥)
    (h2 : D.nd.goodRow σ) {π} (hπ : GlobalTheory.EigTie.IsRowPar Rw σ π) {P} (hP : IsSplitPl D.host P) (hS : P ∉ Sb) {k}
    (hk : 1 ≤ k) (hk' : k ≤ D.R.r) :
    ((((cf.delAt l).val P : ℂˣ) : ℂ)⁻¹) ^ k * D.what₂.embLL (eig (j.1 + 1) σ k P : D.what₂.LL) =
      heckeVal (muBase cf l j) π k P := by
  rw [eig_eq_heckeVal h j h1 h2 hπ hP hS hk hk', muBase, heckeVal_mul]
