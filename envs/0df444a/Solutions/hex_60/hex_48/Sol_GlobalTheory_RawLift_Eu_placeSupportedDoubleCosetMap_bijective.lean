-- Prove2me | solution 1 for GlobalTheory.RawLift.Eu.placeSupportedDoubleCosetMap_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:20:36.366483+00:00
-- url     : https://prove2.me/submissions/57b3bcd5-27e5-4a4b-a7bd-e4f48a9898c0

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_ec.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TrivialLevelCosetRepresentativeMemLevel
import Definitions.hex_33.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RightTranslateOperatorMulLocalOperatorHasSum
import Theorems.hex_65.hex_91.Thm_GlobalTheory_RawLift_Eu_placeSupportedLevelCoset_representative_eq
import Theorems.hex_7d.hex_53.Thm_GlobalTheory_RawLift_Eu_placeSupportedLevelCoset_eq_iff
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_RawLift_Model_trivAt_one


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
theorem _root_.solution {R : RealDat D A Ks} {i : Fin D.R.m} {v : HeightOneSpectrum (𝓞 D.host.F)}
    (C : Quotient (dcSetoid R i v) → Finset (GA D (Wc D i)))
    (hCs : ∀ b, ∀ δ ∈ C b, SuppF (Wc D i) (fid D v) δ)
    (hC : ∀ b, IsCosetRep (Wc D i) {k | k ∈ levW R i ∧ SuppF (Wc D i) (fid D v) k} (rep (Quotient.out b)) (C b)) :
    Function.Bijective (dcMap C hCs hC) := by
  constructor
  · rintro ⟨b, δ, hδ⟩ ⟨b', δ', hδ'⟩ h
    replace h : δ⁻¹ * δ' ∈ levW R i := (placeSupportedLevelCoset_eq_iff _ _).mp h
    have hs : SuppF (Wc D i) (fid D v) (δ⁻¹ * δ') := supportedAtAdeleIdempotent_mul_closed _ _ (supportedAtAdeleIdempotent_inv_closed _ _ (hCs b δ hδ)) (hCs b' δ' hδ')
    obtain ⟨-, k₁, ⟨h1l, h1s⟩, k₂, ⟨h2l, h2s⟩, e⟩ := (hC b).1 δ hδ
    obtain ⟨-, l₁, ⟨g1l, g1s⟩, l₂, ⟨g2l, g2s⟩, e'⟩ := (hC b').1 δ' hδ'
    have hbb : b = b' := by
      apply Quotient.out_equiv_out.mp
      refine ⟨l₁⁻¹ * k₁, ⟨mul_mem ((levW R i).inv_mem g1l) h1l, supportedAtAdeleIdempotent_mul_closed _ _ (supportedAtAdeleIdempotent_inv_closed _ _ g1s) h1s⟩,
        k₂ * (δ⁻¹ * δ') * l₂⁻¹, ⟨mul_mem (mul_mem h2l h) ((levW R i).inv_mem g2l),
          supportedAtAdeleIdempotent_mul_closed _ _ (supportedAtAdeleIdempotent_mul_closed _ _ h2s hs) (supportedAtAdeleIdempotent_inv_closed _ _ g2s)⟩, ?_⟩
      rw [e, e']; group
    subst hbb
    have hu := (hC b).2 δ' ⟨l₁, ⟨g1l, g1s⟩, l₂, ⟨g2l, g2s⟩, e'⟩
    have hdd : δ = δ' := hu.unique ⟨hδ, h, hs⟩ ⟨hδ', by rw [inv_mul_cancel]; exact (levW R i).one_mem,
      by rw [inv_mul_cancel]; exact (Model.trivAt_one _ _).2⟩
    subst hdd
    rfl
  · intro x
    obtain ⟨k₁, hk₁, k₂, hk₂, e⟩ := Quotient.mk_out (s := dcSetoid R i v) x
    obtain ⟨γ, ⟨hγC, hγK⟩, -⟩ := (hC (Quotient.mk _ x)).2 (rep x) ⟨k₁, hk₁, k₂, hk₂, e⟩
    refine ⟨⟨Quotient.mk _ x, γ, hγC⟩, ?_⟩
    unfold dcMap
    conv_rhs => rw [← placeSupportedLevelCoset_representative_eq x]
    exact (placeSupportedLevelCoset_eq_iff _ _).mpr hγK.1
end GlobalTheory.RawLift.Eu
