-- Prove2me | solution 1 for GlobalTheory.RawLift.Eu.bop_mul_zop_hasSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:42:41.357378+00:00
-- url     : https://prove2.me/submissions/053e46f6-e6c4-4032-91d1-d042eb810c9f

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_ec.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TrivialLevelCosetRepresentativeMemLevel
import Definitions.hex_33.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RightTranslateOperatorMulLocalOperatorHasSum
import Theorems.hex_41.hex_a5.Thm_GlobalTheory_RawLift_Eu_supportedAtIdempotent_zero_eq_one
import Theorems.hex_53.hex_fe.Thm_GlobalTheory_RawLift_Eu_levelCoset_eq_iff_representative_rel
import Theorems.hex_3e.hex_58.Thm_GlobalTheory_RawLift_Eu_chosenFinitePlaceIdempotent_spec
import Theorems.hex_99.hex_6c.Thm_GlobalTheory_RawLift_Eu_chosenFinitePlaceIdempotent_eq_zero_of_not_exists
import Theorems.hex_60.hex_48.Thm_GlobalTheory_RawLift_Eu_placeSupportedDoubleCosetMap_bijective
import Theorems.hex_a9.hex_1b.Thm_GlobalTheory_RawLift_Eu_localCoefficient_summable_nontrivialCosets
import Theorems.hex_33.hex_82.Thm_GlobalTheory_RawLift_Eu_localCoefficient_fiber_sum_eq
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ae.hex_9a.Thm_GlobalTheory_RawLift_Eu_bop_norm
import Theorems.hex_98.hex_43.Thm_GlobalTheory_RawLift_Eu_bop_one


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
set_option maxHeartbeats 1000000
namespace GlobalTheory.RawLift.Eu
theorem _root_.solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks), ∀ i t, LocSmall R i t → TransLaws R i → LevFix R i t → ∀ (μ : Measure (WO (Vc D i) (Wc D i))) (𝓕 : Set (WO (Vc D i) (Wc D i))), IsCovolOne (ratL (Wc D i) (Vc D i)) μ 𝓕 → (∀ k ∈ levW R i, ∀ g, coef R i t μ 𝓕 (k * g) = coef R i t μ 𝓕 g) → ∀ v, ∀ γ ∈ GfC (Wc D i), HasSum (fun x : Eu.LX R i v => Eu.acoef R i t μ 𝓕 v x • Eu.Bop R i (γ * Eu.rep x)) (Eu.Bop R i γ * Eu.Zop R i t μ 𝓕 v) := by
  intro D G _ _ Pl0 T A Ks _ _ _ R i t hLS hTL hLF μ 𝓕 hμ hleft v γ hγ
  by_cases hex : ∃ f, IsFinIdem D v f
  · have hf : IsFinIdem D v (fid D v) := chosenFinitePlaceIdempotent_spec hex
    have hsa := localCoefficient_summable_nontrivialCosets hLS hμ hf (R := R)
    have hs1 : Summable (fun x : LX R i v => acoef R i t μ 𝓕 v x • Bop R i (rep x)) := by
      refine Summable.of_norm_bounded hsa (fun x => ?_)
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (bop_norm R i _)
    have hs2 : Summable (fun x : LX R i v => acoef R i t μ 𝓕 v x • Bop R i (γ * rep x)) := by
      refine Summable.of_norm_bounded hsa (fun x => ?_)
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (bop_norm R i _)
    have h1 : HasSum (fun x : LX R i v => Bop R i γ * (acoef R i t μ 𝓕 v x • Bop R i (rep x)))
        (Bop R i γ * Zop R i t μ 𝓕 v) := hs1.hasSum.mul_left (Bop R i γ)
    choose C hCs hC using fun b : Quotient (dcSetoid R i v) =>
      hTL.1 v (fid D v) hf (rep (Quotient.out b)) (levelCosetRepresentative_mem_supportedSet (Quotient.out b)).2
    let e := Equiv.ofBijective (dcMap C hCs hC) (placeSupportedDoubleCosetMap_bijective C hCs hC)
    have g1 := (e.hasSum_iff).mpr h1
    have g2 := ((e.summable_iff).mpr hs2).hasSum
    have k1 := g1.sigma (fun b => hasSum_fintype _)
    have k2 := g2.sigma (fun b => hasSum_fintype _)
    have hfib := localCoefficient_fiber_sum_eq (R := R) hTL hLF hleft hf C hCs hC hγ
    have hfun : (fun b => ∑ c : ↥(C b),
          ((fun x : LX R i v => acoef R i t μ 𝓕 v x • Bop R i (γ * rep x)) ∘ e) ⟨b, c⟩) =
        (fun b => ∑ c : ↥(C b),
          ((fun x : LX R i v => Bop R i γ * (acoef R i t μ 𝓕 v x • Bop R i (rep x))) ∘ e) ⟨b, c⟩) :=
      funext fun b => hfib b
    rw [hfun] at k2
    have hk := k2.unique k1
    rw [← hk]
    exact (e.hasSum_iff).mp g2
  · have h0 := chosenFinitePlaceIdempotent_eq_zero_of_not_exists hex
    have hall : ∀ x : LX R i v, rep x = 1 := fun x => supportedAtIdempotent_zero_eq_one _ (h0 ▸ (levelCosetRepresentative_mem_supportedSet x).2)
    haveI : Subsingleton (LX R i v) := ⟨fun x y => (levelCoset_eq_iff_representative_rel x y).mpr (by
      rw [hall x, hall y, inv_one, one_mul]; exact (levW R i).one_mem)⟩
    have hs1 : Summable (fun x : LX R i v => acoef R i t μ 𝓕 v x • Bop R i (rep x)) := Summable.of_finite
    have hF : (fun x : LX R i v => acoef R i t μ 𝓕 v x • Bop R i (γ * rep x)) =
        fun x => Bop R i γ * (acoef R i t μ 𝓕 v x • Bop R i (rep x)) := by
      funext x
      rw [hall x, mul_one, bop_one hTL]
      apply ContinuousLinearMap.ext; intro y
      show (acoef R i t μ 𝓕 v x • Bop R i γ) y = Bop R i γ ((acoef R i t μ 𝓕 v x • (1 : (R.HW i (sg0 D A)).H →L[ℂ] (R.HW i (sg0 D A)).H)) y)
      rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, map_smul]
      rfl
    rw [hF]
    exact hs1.hasSum.mul_left (Bop R i γ)
end GlobalTheory.RawLift.Eu
