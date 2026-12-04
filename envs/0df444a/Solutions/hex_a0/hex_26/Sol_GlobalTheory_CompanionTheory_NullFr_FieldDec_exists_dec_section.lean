-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NullFr.FieldDec.exists_dec_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T17:07:10.825497+00:00
-- url     : https://prove2.me/submissions/ebe2b8cb-0c33-43cb-bac6-d2025473d36c

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_42.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFieldIdemOne
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_03.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompInfSingleInfSelf
import Theorems.hex_2e.hex_eb.Thm_GlobalTheory_CompanionTheory_NullFr_FieldDec_exists_isFieldDec_one
import Theorems.hex_23.hex_a5.Thm_GlobalTheory_CompanionTheory_NullFr_FieldDec_isFieldDec_section
import Theorems.hex_06.hex_59.Thm_GlobalTheory_CompanionTheory_NullFr_FieldDec_nonDiscreteAt_section

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter GlobalTheory.CompanionTheory.NullFr
open scoped NNReal ENNReal Matrix
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NullFr GlobalTheory.CompanionTheory.NullFr.FieldDec
open scoped TensorProduct
open NumberField IsDedekindDomain
variable {A k R : Type} [CommRing A] [CommRing R] (s : R →ₙ+* A) (c : A →+* R)
namespace GlobalTheory.CompanionTheory.NullFr.FieldDec
theorem _root_.solution [TopologicalSpace A] [Field k] [TopologicalSpace k] [(𝓝[≠] (0 : k)).NeBot] [Algebra k R]
    [TopologicalSpace R] [ContinuousSMul k R] [IsArtinianRing R] [IsReduced R] (hs : Continuous s)
    (hcs : ∀ y, c (s y) = y) (hmul : ∀ y z, s y * z = s (y * c z)) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → A), IsFieldDec (s 1) f ∧ ∀ j, NonDiscreteAt (f j) := by
  obtain ⟨ι, _, g, hg⟩ := exists_isFieldDec_one R
  exact ⟨ι, inferInstance, fun i => s (g i), isFieldDec_section s c hcs hmul hg, fun j =>
    nonDiscreteAt_section (k := k) s c hs hcs hmul (hg.field j).idem (hg.field j).ne⟩
end GlobalTheory.CompanionTheory.NullFr.FieldDec
