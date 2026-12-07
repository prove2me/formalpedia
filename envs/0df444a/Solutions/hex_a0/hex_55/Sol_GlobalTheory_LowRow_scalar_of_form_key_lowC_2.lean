-- Prove2me | solution 2 for GlobalTheory.LowRow.scalar_of_form_key_lowC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:32:15.950734+00:00
-- url     : https://prove2.me/submissions/ee41eeb5-09dc-4b0d-a03a-ec48eb9a2072

import Mathlib
import Definitions.hex_54.hex_ba.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_MassNumeric
import Definitions.hex_48.hex_f6.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_HostTorsionOrderLe
import Definitions.hex_c5.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalDegreeUpperC
import Definitions.hex_72.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearLift
import Definitions.hex_90.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelCOfInnerProductFormula
import Theorems.hex_34.hex_d8.Thm_GlobalTheory_LowRow_inner_HW_lowC
import Theorems.hex_db.hex_6e.Thm_GlobalTheory_LowRow_exists_frames_lowC
import Theorems.hex_cf.hex_86.Thm_GlobalTheory_LowRow_exists_covol_lowC
import Theorems.hex_c0.hex_0e.Thm_GlobalTheory_LowRow_scalar_bound_lowC
import Theorems.hex_b8.hex_6a.Thm_GlobalTheory_LowRow_term_eval_lowC
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_9b.hex_c8.Thm_Formalism_L2_Col_CoefPk_finrank_pos
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_9b.hex_55.Thm_GlobalTheory_AdelicScalar_HMod_mem
import Theorems.hex_1e.hex_42.Thm_GlobalTheory_AdelicScalar_eq_of_value
import Theorems.hex_3b.hex_2f.Thm_GlobalTheory_AdelicScalar_form_algebra
import Theorems.hex_f2.hex_43.Thm_GlobalTheory_AdelicScalar_scalar_adjLev
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar GlobalTheory.LiftRows GlobalTheory.LowRow
noncomputable section
open GlobalTheory GlobalTheory.LowRow
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks}
  {F : Face D A} {i : Fin D.R.m} {t : T} {σ : D.what₂.LL →+* ℂ} {s : ℂ ≃+* ℂ} {P : LevelP R.Pg D.R.r ℂ}
    {cμ cη : (AE D)ˣ →* Circle} {m : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ}
    {ω : GA D (Vc D i) × GA D (Wc D i) →* Module.End ℂ (Datum.WO (Vc D i) (Wc D i) → ℂ)}
    {BW : D.what₂.Tau → Matrix (Fin (Wc D i).rank) (Fin (Wc D i).rank) ℂ} {f₀ f : Datum.WO (Vc D i) (Wc D i) → ℂ}
    {c : CoefA (Vc D i)} {io : LowT (R.MW i σ) →ₗ[ℂ] c.W →ₗ[ℂ] PolF D (Wc D i).rank (Vc D i).rank}
    (hd : IsLiftDataC R F i t σ s P cμ cη m ω BW f₀ f c io)
    {ν : Measure (GA D (Vc D i))} {𝓕 : Set (GA D (Vc D i))} (hν : IsMeasDef (Vc D i) (levV R i t P m) ν 𝓕)
include hd hν
namespace GlobalTheory.LowRow
theorem _root_.solution (h3 : InnerProductFormulaC R F) (h4 : FockCoefficientC R F) (h5 : DeltaNorm D)
    (h6 : FiniteZetaC R F) (h7 : LevelIndexNormC R F) (h8 : MassLower D) (h9 : FormalDegreeUpperC R F) {b : ℝ} (hb : Sizes D i b)
    {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X] (th : X →ₗ[ℂ] (R.HW i σ).H)
    (key : ∀ {μ : @Measure (Datum.WO (Vc D i) (Wc D i)) (Datum.measMx _ _)} {𝓧 : Set (Datum.WO (Vc D i) (Wc D i))}
      (_ : Datum.IsCovolOne (ratL (Wc D i) (Vc D i)) μ 𝓧) {Fr : Frames (Wc D i)} (_ : IsFrames (Wc D i) Fr)
      {mR : ∀ ρ, Measure (Upq (Wc D i) ρ)} (_ : ∀ ρ, Lev.IsMinf (mR ρ)) (v : ∀ ρ, lowT (R.MW i σ) ρ) (_ : ∀ ρ, ‖((v ρ : (R.MW i σ).sm ρ) : (R.MW i σ).H ρ)‖ = 1) (U₁ U₂ : (R.HW i σ).H)
      {κ : Type} [Fintype κ] (b : OrthonormalBasis κ ℂ c.W), inner ℂ (LinearMap.adjoint th U₁) (LinearMap.adjoint th U₂) =
      ((∏ ρ, ((dimK _ _ (kapAt (Wc D i) σ ρ) : ℚ) : ℝ) : ℝ) : ℂ) ^ 2 * ∑ k,
        l2 ν 𝓕 (upLift R i ω (ptAt R i σ BW f (io (PiTensorProduct.tprod ℂ v) (b k))) ((R.HW i σ).e U₁ fun ρ => v ρ))
          (upLift R i ω (ptAt R i σ BW f (io (PiTensorProduct.tprod ℂ v) (b k))) ((R.HW i σ).e U₂ fun ρ => v ρ)))
    (ev : HeightOneSpectrum (𝓞 D.host.E) → List ℤ → ℂ) (hev : typePart R i σ t P ev ≠ ⊥) :
    ∃ l : ℝ, 0 < l ∧ (∀ x ∈ typePart R i σ t P ev, th (adjLev P th x) = (l : ℂ) • x) ∧
      mainTerm D i σ - 8 * (D.R.f : ℝ) * (D.R.nV : ℝ) ^ 2 * Lp D b ≤ Real.log l := by
  have hc : c.Is := hd.2.2.2.2.2.2.2.2.2.1
  obtain ⟨v, -, hv, -⟩ := hd.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨μ, 𝓧, hμ⟩ := exists_covol_lowC hd
  obtain ⟨Fr, hFr, mR, hmR⟩ := exists_frames_lowC R hd.1 i
  obtain ⟨x, hx, hZ⟩ := h6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd μ 𝓧 hμ ev hev
  have hdim : (1 : ℝ) ≤ (Fintype.card (Fin (Module.finrank ℂ c.W)) : ℕ) := by
    have := hc.2.2.2.1
    rw [Fintype.card_fin]
    exact_mod_cast Module.finrank_pos
  obtain ⟨b1, b2⟩ := scalar_bound_lowC hd hν h7 h8 h9 hb hμ hFr hmR v hv x hx _ hdim _ rfl
  refine ⟨_, b1, scalar_adjLev P th _ hev _ _ b1 fun U₁ hU₁ U₂ => ?_, b2⟩
  refine form_algebra _ _ _ _ _ _ _ _ _ _ _ _ _ ((h5 i σ).trans ?_) (key hμ hFr hmR v hv U₁ U₂ (stdOrthonormalBasis ℂ c.W))
    (fun k => term_eval_lowC hd hν h3 h4 hμ hFr hmR v U₁ U₂ _ ((stdOrthonormalBasis ℂ c.W).orthonormal.1 k) _
      (hZ _ hU₁ _ (HMod_mem (hd.1.models.HW i σ) U₂))) (eq_of_value (R.HW i σ) (inner_HW_lowC R hd.1 i σ) U₁ U₂)
  push_cast
  rfl
end GlobalTheory.LowRow
