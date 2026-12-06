-- Prove2me | solution 1 for GlobalTheory.T.adelicLift_scalar_of_innerProductFormula
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:41:31.397751+00:00
-- url     : https://prove2.me/submissions/c58f0727-cab8-4787-a891-3259c10af905

import Mathlib
import Definitions.hex_90.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelCOfInnerProductFormula
import Definitions.hex_c5.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalDegreeUpperC
import Definitions.hex_bf.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLiftScalarOfInnerProductFormulaBis
import Theorems.hex_8a.hex_d8.Thm_Formalism_DoubleCosetMeasures_P_GLRed_relIndex_mul_measure
import Theorems.hex_d2.hex_3c.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_borelHA
import Theorems.hex_08.hex_43.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_measurableMulHA
import Theorems.hex_9b.hex_55.Thm_GlobalTheory_AdelicScalar_HMod_mem
import Theorems.hex_d5.hex_28.Thm_GlobalTheory_AdelicScalar_SizeBounds_sizes
import Theorems.hex_69.hex_d6.Thm_GlobalTheory_AdelicScalar_dLoc_bound
import Theorems.hex_86.hex_43.Thm_GlobalTheory_AdelicScalar_dOff_bound
import Theorems.hex_1e.hex_42.Thm_GlobalTheory_AdelicScalar_eq_of_value
import Theorems.hex_3f.hex_e8.Thm_GlobalTheory_AdelicScalar_eulerOff_lower
import Theorems.hex_3b.hex_2f.Thm_GlobalTheory_AdelicScalar_form_algebra
import Theorems.hex_63.hex_c9.Thm_GlobalTheory_AdelicScalar_hookOf_pos
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_AdelicScalar_isOpen_level
import Theorems.hex_ab.hex_ae.Thm_GlobalTheory_AdelicScalar_one_le_dimK
import Theorems.hex_f2.hex_43.Thm_GlobalTheory_AdelicScalar_scalar_adjLev
import Theorems.hex_0e.hex_5a.Thm_GlobalTheory_DefiniteQuotient_isTotDef_of_posDef
import Theorems.hex_05.hex_52.Thm_GlobalTheory_DefiniteQuotient_posDef_of_signature
import Theorems.hex_cf.hex_86.Thm_GlobalTheory_LowRow_exists_covol_lowC
import Theorems.hex_db.hex_6e.Thm_GlobalTheory_LowRow_exists_frames_lowC
import Theorems.hex_8a.hex_8c.Thm_GlobalTheory_LowRow_exists_isLift_lowC
import Theorems.hex_82.hex_d2.Thm_GlobalTheory_LowRow_form_key_lowC
import Theorems.hex_34.hex_d8.Thm_GlobalTheory_LowRow_inner_HW_lowC
import Theorems.hex_b8.hex_6a.Thm_GlobalTheory_LowRow_term_eval_lowC
import Theorems.hex_da.hex_01.Thm_GlobalTheory_Mass_IsFinProj_measure_toReal
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective
import Theorems.hex_ac.hex_69.Thm_GlobalTheory_Mass_Levels_comap_toLev
import Theorems.hex_a8.hex_f7.Thm_GlobalTheory_Mass_Levels_latStab_compact_open
import Theorems.hex_ba.hex_9a.Thm_GlobalTheory_Mass_Levels_measure_comap_finE
import Theorems.hex_ce.hex_f7.Thm_GlobalTheory_Mass_Levels_toLev_latLev
import Theorems.hex_3f.hex_1a.Thm_GlobalTheory_Mass_coe_swapPts
import Theorems.hex_95.hex_ec.Thm_GlobalTheory_Mass_existsUnique_isFinProj
import Theorems.hex_f7.hex_ab.Thm_GlobalTheory_Mem_Vol_cmData_isCMExt_and_gram_isHermND
import Theorems.hex_cd.hex_58.Thm_UpperTheory_Mu_host_torsionOrder_le
import Theorems.hex_f6.hex_b5.Thm_UpperTheory_Mu_numeric_bound
import Theorems.hex_df.hex_ff.Thm_UpperTheory_Mu_one_le_f
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
open scoped TensorProduct InnerProductSpace
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.VolIndex
open GlobalTheory.Mass GlobalTheory.Mass.Levels
theorem latLev_le_range {D : D7} (V : HSp D) : latLev V ≤ (Lev.finE V).range := by
  obtain ⟨π, hπ, -⟩ := existsUnique_isFinProj D.sp.cm.sig V.gram
  rintro _ ⟨_, ⟨b, -, rfl⟩, rfl⟩
  obtain ⟨g, rfl⟩ := hπ.surjective b
  refine ⟨g, ?_⟩
  change Lev.finE V g =
    ((swapPts (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F) D.sp.cm.sig V.gram (π g) : UA D.sp.cm V.gram) : GL (Fin V.rank) (Lev.EAf D))
  rw [coe_swapPts, hπ g]
  rfl
end GlobalTheory.VolIndex
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
open scoped TensorProduct InnerProductSpace
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.VolIndex
open GlobalTheory.Mass GlobalTheory.Mass.Levels
theorem vol_eq_index_mul_mass : ∀ (D : D7) (V : HSp D) (K : Subgroup (GL (Fin V.rank) (Lev.EAf D))) (ν : Measure (GA D V)) (𝓕 : Set (GA D V)), V.SigOK → V.IsPosDef → K ≤ GlobalTheory.Mass.Levels.latLev V → K.relIndex (GlobalTheory.Mass.Levels.latLev V) ≠ 0 → IsOpen ((K.comap (Lev.finE V) : Subgroup (GA D V)) : Set (GA D V)) → IsMeasDef V K ν 𝓕 → (ν 𝓕).toReal = (K.relIndex (GlobalTheory.Mass.Levels.latLev V) : ℝ) * GlobalTheory.Mass.unitaryMass D.sp.cm.sig V.gram (GlobalTheory.Mass.Levels.latStab V) := by
  intro D V K ν 𝓕 hW hs hK hi ho hν
  have hd : Formalism.UG.IsTotDef D.sp.cm.sig V.gram := GlobalTheory.DefiniteQuotient.isTotDef_of_posDef V fun τ => by
    have := hW (Formalism.BasicNotions.TH.tauE D τ)
    rw [hs] at this
    exact GlobalTheory.DefiniteQuotient.posDef_of_signature this
  obtain ⟨π, hπ, -⟩ := existsUnique_isFinProj D.sp.cm.sig V.gram
  obtain ⟨hc, hL⟩ := latStab_compact_open V
  have := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.measurableMulHA D.sp.cm.sig V.gram
  have := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.borelHA D.sp.cm.sig V.gram
  have := hν.1.1
  have h1 : ν (K.comap (Lev.finE V)) = 1 := measure_comap_finE hν.1
  have hidx : (K.comap (Lev.finE V)).relIndex ((latLev V).comap (Lev.finE V)) = K.relIndex (latLev V) := by
    rw [Subgroup.relIndex_comap, Subgroup.map_comap_eq_self (latLev_le_range V)]
  have : ((K.comap (Lev.finE V)).subgroupOf ((latLev V).comap (Lev.finE V))).FiniteIndex := ⟨hidx.trans_ne hi⟩
  have h2 := Formalism.DoubleCosetMeasures.P.GLRed.relIndex_mul_measure (K.comap (Lev.finE V)) ((latLev V).comap (Lev.finE V))
    (Subgroup.comap_mono hK) ho.measurableSet ν
  rw [hidx, h1, mul_one] at h2
  have hn0 : ((K.relIndex (latLev V) : ℕ) : ENNReal) ≠ 0 := Nat.cast_ne_zero.2 hi
  have hnt : ((K.relIndex (latLev V) : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hcm := GlobalTheory.Mem.Vol.cmData_isCMExt_and_gram_isHermND _ _ D.sp.cm
  have h3 := hπ.measure_toReal hcm.1 (hcm.2 V) hd hc hL (((K.relIndex (latLev V) : ℕ) : ENNReal)⁻¹ • ν)
    (by
      rw [← toLev_latLev, comap_toLev V _ hπ, Measure.smul_apply, ← h2, smul_eq_mul]
      exact ENNReal.inv_mul_cancel hn0 hnt)
    (hν.2.mono (Measure.smul_absolutelyContinuous))
  rw [← h3, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hi)]
end GlobalTheory.VolIndex
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar GlobalTheory.LiftRows GlobalTheory.LowRow
noncomputable section
namespace GlobalTheory.LowRow
variable {D : D7}
section Main
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
variable {R} {F : Face D A} {i : Fin D.R.m} {t : T} {σ : D.what₂.LL →+* ℂ} {s : ℂ ≃+* ℂ} {P : LevelP R.Pg D.R.r ℂ}
    {cμ cη : (AE D)ˣ →* Circle} {m : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ}
    {ω : GA D (Vc D i) × GA D (Wc D i) →* Module.End ℂ (Datum.WO (Vc D i) (Wc D i) → ℂ)}
    {BW : D.what₂.Tau → Matrix (Fin (Wc D i).rank) (Fin (Wc D i).rank) ℂ} {f₀ f : Datum.WO (Vc D i) (Wc D i) → ℂ}
    {c : CoefA (Vc D i)} {io : LowT (R.MW i σ) →ₗ[ℂ] c.W →ₗ[ℂ] PolF D (Wc D i).rank (Vc D i).rank}
    (hd : IsLiftDataC R F i t σ s P cμ cη m ω BW f₀ f c io)
    {ν : Measure (GA D (Vc D i))} {𝓕 : Set (GA D (Vc D i))} (hν : IsMeasDef (Vc D i) (levV R i t P m) ν 𝓕)
include hd hν
theorem scalar_bound_lowC (h7 : LevelIndexNormC R F) (h8 : MassLower D) (h9 : FormalDegreeUpperC R F) {b : ℝ} (hb : Sizes D i b)
    {μ : @Measure (Datum.WO (Vc D i) (Wc D i)) (Datum.measMx _ _)} {𝓧 : Set (Datum.WO (Vc D i) (Wc D i))}
    (hμ : Datum.IsCovolOne (ratL (Wc D i) (Vc D i)) μ 𝓧) {Fr : Frames (Wc D i)} (hFr : IsFrames (Wc D i) Fr)
    {mR : ∀ ρ, Measure (Upq (Wc D i) ρ)} (hmR : ∀ ρ, Lev.IsMinf (mR ρ)) (v : ∀ ρ, lowT (R.MW i σ) ρ)
    (hv : ∀ ρ, ‖((v ρ : (R.MW i σ).sm ρ) : (R.MW i σ).H ρ)‖ = 1) (x : HeightOneSpectrum (𝓞 D.host.E) → Fin D.R.r → ℂ)
    (hx : ∀ w a, ‖x w a‖ ≤ (Ideal.absNorm w.asIdeal : ℝ) ^ (((D.R.r : ℝ) - 1) / 2 - (1 + (D.R.t : ℝ)) / 2))
    (dim : ℝ) (hdim : 1 ≤ dim) (l : ℝ)
    (hl : l = (∏ ρ, ((dimK _ _ (kapAt (Wc D i) σ ρ) : ℚ) : ℝ)) * dim * (ν 𝓕).toReal *
      (∏ ρ, ((hookOf (pW D i ρ) (aPlAt D i σ ρ) : ℝ) * (hookOf (qW D i ρ) (aMiAt D i σ ρ) : ℝ))) * Datum.nrm2 μ 𝓧 f /
      dOff D (finS R t) * (∏ ρ, ∫ b, ‖⟪((v ρ : (R.MW i σ).sm ρ) : (R.MW i σ).H ρ),
        (R.MW i σ).rep ρ (realMat (Wc D i) Fr ρ b) ((v ρ : (R.MW i σ).sm ρ) : (R.MW i σ).H ρ)⟫_ℂ‖ ^ 2 ∂(mR ρ)) *
      ‖eulerOff D (finS R t) x‖) :
    0 < l ∧ mainTerm D i σ - 8 * (D.R.f : ℝ) * (D.R.nV : ℝ) ^ 2 * Lp D b ≤ Real.log l := by
  obtain ⟨a1, a2⟩ := h7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd
  have a3 := a2 μ 𝓧 hμ
  rw [Finset.prod_inv_distrib] at a3
  have hS := dLoc_bound (finS R t)
  have a4 : (levV R i t P m).relIndex (GlobalTheory.Mass.Levels.latLev (Vc D i)) ≠ 0 := fun h => by
    rw [h, Nat.cast_zero, zero_mul] at a3
    exact (inv_pos.2 hS.1).ne a3
  have hp := hd.1.models.vpos i
  have a5 := GlobalTheory.VolIndex.vol_eq_index_mul_mass D (Vc D i) _ ν 𝓕 (D.sp.V_sig _) hp a1 a4 (isOpen_level _ _ _) hν
  obtain ⟨s1, s2, s3, s4, s5⟩ := GlobalTheory.AdelicScalar.SizeBounds.sizes D i b hb
  have a6 := fun ρ => h9 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd Fr hFr ρ (mR ρ) (hmR ρ) (v ρ) (hv ρ)
  have r1 := D.R.rank_add_five_le
  have r2 := D.R.m_add_three_le_k
  have r3 := D.R.two_le_m
  rw [hl, a5]
  exact UpperTheory.Mu.numeric_bound D.R.f D.R.nV D.R.r D.what₂.card_Tau (Lp D b) (3 * (D.R.r : ℝ) * b) _ dim _ _ _ _ _ _ _ _
    (fun ρ => (degAt D i σ ρ : ℝ)) (by unfold Ranks.nV Ranks.r; omega) (by unfold Ranks.nV Ranks.r; omega)
    (by unfold Ranks.r; omega) (UpperTheory.Mu.one_le_f D.R) s1 s2
    (by positivity) s4 (NumberField.Units.torsionOrder_pos _) (UpperTheory.Mu.host_torsionOrder_le D.host) (h8 i hp) hdim a3 (eulerOff_lower _ x hx) (dOff_bound _) hS
    (fun ρ => mul_pos (Nat.cast_pos.2 (hookOf_pos _ _)) (Nat.cast_pos.2 (hookOf_pos _ _)))
    (fun ρ => by exact_mod_cast one_le_dimK i σ ρ) (fun ρ => (a6 ρ).2.1) (fun ρ => ⟨Nat.cast_nonneg _, s5 σ ρ⟩)
    fun ρ => (a6 ρ).2.2
end Main
end GlobalTheory.LowRow
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar GlobalTheory.LiftRows GlobalTheory.LowRow
noncomputable section
namespace GlobalTheory.LowRow
variable {D : D7}
section Scalar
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
theorem scalar_of_form_key_lowC (h3 : InnerProductFormulaC R F) (h4 : FockCoefficientC R F) (h5 : DeltaNorm D)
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
end Scalar
end GlobalTheory.LowRow
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar GlobalTheory.LiftRows GlobalTheory.LowRow
noncomputable section
namespace GlobalTheory.LowRow
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
theorem adelC_of_innerProductFormula (R : RealDat D A Ks) (F : Face D A) :
    LiftIsCuspC R F → SourceLevelLawC R F → InnerProductFormulaC R F → FockCoefficientC R F → DeltaNorm D →
      FiniteZetaC R F → LevelIndexNormC R F → MassLower D → FormalDegreeUpperC R F → AdelC R F := by
  intro h1 h2 h3 h4 h5 h6 h7 h8 h9 hR i b hb t ht σ s hσ P hP cμ cη m hm ω hω BW hBW f₀ f hf hpt c hc io hio ν 𝓕 hν I _ y hy
    HV hV
  have hd : IsLiftDataC R F i t σ s P cμ cη m ω BW f₀ f c io := ⟨hR, ht, hσ, hP, hm, hω, hBW, hf, hpt, hc, hio⟩
  exact ⟨exists_isLift_lowC hd hν HV hV h1, fun th hth =>
    scalar_of_form_key_lowC hd hν h3 h4 h5 h6 h7 h8 h9 hb th fun {_ _} hμ {_} hFr {_} hmR v hv U₁ U₂ {_} _ b =>
      form_key_lowC hd hν HV hV hy h2 h3 th hth v hv U₁ U₂ b hμ hFr hmR⟩
end GlobalTheory.LowRow
end
end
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
set_option maxHeartbeats 1000000
theorem solution : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), LiftIsCuspC R F → SourceLevelLawC R F → InnerProductFormulaC R F → FockCoefficientC R F → DeltaNorm D → FiniteZetaC R F → LevelIndexNormC R F → MassLower D → FormalDegreeUpperC R F → AdelC R F := by
  first | exact @GlobalTheory.LowRow.adelC_of_innerProductFormula | exact GlobalTheory.LowRow.adelC_of_innerProductFormula | (intros; apply GlobalTheory.LowRow.adelC_of_innerProductFormula <;> assumption)
