-- Prove2me | solution 1 for GlobalTheory.RawLift.Eu.finite_mul_liftLevel_mem_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:58:01.995401+00:00
-- url     : https://prove2.me/submissions/4e9c519e-dce8-47c8-977a-9063326d8b3b

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_ec.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TrivialLevelCosetRepresentativeMemLevel
import Definitions.hex_33.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RightTranslateOperatorMulLocalOperatorHasSum
import Theorems.hex_a2.hex_e7.Thm_GlobalTheory_RawLift_Eu_rightTranslatePairingOperator_spec
import Theorems.hex_92.hex_6a.Thm_GlobalTheory_RawLift_Eu_rightTranslatePairingOperator_eq_of_forms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open Classical
noncomputable section
open GlobalTheory GlobalTheory.RawLift GlobalTheory.RawLift.Eu
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.RawLift.Eu
theorem _root_.solution {R : RealDat D A Ks} {i : Fin D.R.m} (hTL : TransLaws R i) {γ k : GA D (Wc D i)}
    (hγ : γ ∈ GfC (Wc D i)) (hk : k ∈ levW R i) (hγk : γ * k ∈ GfC (Wc D i)) : Bop R i (γ * k) = Bop R i γ := by
  apply rightTranslatePairingOperator_eq_of_forms hTL hγk
  intro x y
  have := hTL.2.2.2.1 γ hγ 1 (levW R i).one_mem k hk x y
  rw [one_mul] at this
  rw [this, rightTranslatePairingOperator_spec hTL hγ]
end GlobalTheory.RawLift.Eu
