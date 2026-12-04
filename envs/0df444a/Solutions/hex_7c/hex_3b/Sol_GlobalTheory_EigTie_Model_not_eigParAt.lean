-- Prove2me | solution 1 for GlobalTheory.EigTie.Model.not_eigParAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:07:36.119243+00:00
-- url     : https://prove2.me/submissions/20394966-eb57-4feb-82b4-cea16d5497a1

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharpolySmulOfProd
import Definitions.hex_ed.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TripleAtt
import Definitions.hex_8f.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WdOfMono0L
import Definitions.hex_30.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Eps0UnramFrob
import Definitions.hex_61.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicEmbeddingsConjugate
import Definitions.hex_52.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EmbeddingIntegralContinuous
import Definitions.hex_2a.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmallIdealNeBot
import Definitions.hex_95.hex_a3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GoodIdempotentFixesMemGoodTypeSpace
import Theorems.hex_f7.hex_b2.Thm_GlobalTheory_EigTie_EigParAt_exists_row
import Theorems.hex_ed.hex_e9.Thm_GlobalTheory_EigTie_Model_sigTiedAt
import Theorems.hex_cc.hex_98.Thm_GlobalTheory_Triple_IsChars_chiS
import Theorems.hex_28.hex_db.Thm_GlobalTheory_Triple_Reading_nonempty


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EigTie
open NumberField IsDedekindDomain Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open Formalism.MainNotions.IntegralHeckeForms (HkIdx V0 Fm0 eG Eigsp)
open Formalism.MainNotions.BlochKatoReduction.Gen (goodE Tmat eps0 chiS)
open Formalism.L2.Host (HChar CharFrame embLL0)
open GlobalTheory.Triple (Reading embSide muBase heckeVal IsParam IsResidual FbAt jIdx)
open GlobalTheory.TripleGal (HkFrob)
open GlobalTheory.HeightCounting (RowSide)
open GlobalTheory.IndefiniteRowSideFullHecke.RayClassPrimeCounting (IsGaloisRepOf Zbar GalE OnW)
open scoped TensorProduct
variable {D : D7}
open GlobalTheory.EigTie.Model
open Formalism.MainNotions.BlochKatoReduction (scalGL)
variable (D)
variable {D}
namespace GlobalTheory.EigTie.Model
theorem _root_.solution (C : CharFrame D) (Rw : RowSide D) (h : ∀ σ, ¬ D.nd.goodRow σ) (i : D.ntw.Tw) :
    ¬ EigParAt C Rw (X := tw D) (ex D) i := fun H =>
  let s : (tw D).Sig i := (⟨0, by have := D.R.two_le_m; omega⟩, true)
  let ⟨σ, _, hσ, _⟩ := H.exists_row (sigTiedAt D i) s (Reading.nonempty (X := tw D) i true).some
  h σ hσ
end GlobalTheory.EigTie.Model
