-- Prove2me | solution 1 for GlobalTheory.SelTwistLe.latT_cont
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:27:45.099203+00:00
-- url     : https://prove2.me/submissions/a5068c00-3e3c-4d78-8579-70dc0987940e

import Mathlib
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_c8.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsUnitReprOne
import Definitions.hex_a4.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationLtOneIff
import Definitions.hex_7d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalCoefficientChangeCompare
import Definitions.hex_5a.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthQuotientMaximalIdealPowSmulTop
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NlenLeLenN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.PtCore
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions GlobalTheory.SelBaseChange GlobalTheory.BlochKatoBaseChangeLe
open scoped ENNReal
open GlobalTheory GlobalTheory.SelTwistLe
open Formalism.MainNotions.BlochKatoReduction
variable (D : D7) (i : D.ntw.Tw) (s : D.ntw.Sig i) (k : ℕ) (ψ : Formalism.MainNotions.N.GE D.nd →* (D.ntw.Ok i k)ˣ)
theorem solution (a b : Fin D.R.r) : Continuous fun g => latT D.ntw i s g a b := by
  have h : (fun g => latT D.ntw i s g a b) = fun g =>
      ((D.ntw.chi1 i (D.ntw.jS i s) (D.ntw.side i s) g⁻¹ : (D.ntw.O0 i)ˣ) : D.ntw.O0 i) *
        ((D.ntw.rhoS i s g : GL _ _) : Matrix _ _ _) a b := by
    funext g
    simp [latT, twistM]
  rw [h]
  exact ((D.ntw.twistCharacterFamily_continuous i _ _).comp continuous_inv).mul ((D.ntw.rhoS_cont i s).matrix_elem a b)
