-- Prove2me | solution 1 for GlobalTheory.TwInputs.EigModel.all_laws
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:13:30.849083+00:00
-- url     : https://prove2.me/submissions/e2c90fde-9675-4234-9818-74259ad97355

import Mathlib
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_75.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivSupOfIsotypicPartsInternalDirectSum
import Definitions.hex_f9.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsTripleForOfOff
import Definitions.hex_49.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MeetsReferenceOfMeetsAll
import Theorems.hex_94.hex_72.Thm_GlobalTheory_SupLaw_Model_nontrivial_fm
import Theorems.hex_c7.hex_eb.Thm_GlobalTheory_TwInputs_EigModel_commAll
import Theorems.hex_03.hex_12.Thm_GlobalTheory_TwInputs_EigModel_fullAll
import Theorems.hex_8d.hex_b3.Thm_GlobalTheory_TwInputs_EigModel_meetsAll
import Theorems.hex_ef.hex_a8.Thm_GlobalTheory_TwInputs_EigModel_noFormsOff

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
open GlobalTheory.SupLaw.Model
variable (D) (A : ∀ (i : D.ntw.Tw) (j : ℕ), ℕ → PlE D.host → Module.End (KK D i) (Pt D j → KK D i))
  (s : ∀ i : D.ntw.Tw, ℕ → KK D i)
theorem solution : ∃ (D' : D7) (_ : D'.ntw.Tw ≃ D.ntw.Tw),
    (∀ i, ∀ j ∈ Finset.Icc 1 D'.R.m, ∀ b, Nontrivial (D'.nexp.Fm i j b)) ∧
    NoFormsOff D' ∧ MeetsAll D' ∧ CommAll D' ∧ FullAll D' := by
  exact ⟨GlobalTheory.SupLaw.Model.rec D (scal D fun _ k => k) fun _ _ => 1, Equiv.refl _, fun i j hj b => nontrivial_fm D _ _ i j hj b,
    noFormsOff D _ _, meetsAll D _ _, commAll D _ _, fullAll D _ _⟩
