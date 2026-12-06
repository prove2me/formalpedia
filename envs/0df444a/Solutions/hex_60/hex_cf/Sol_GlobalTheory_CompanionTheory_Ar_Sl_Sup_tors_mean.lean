-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.Sup.tors_mean
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:28:17.25447+00:00
-- url     : https://prove2.me/submissions/7a8d2cde-dc58-48f4-8fdd-a3c26e27f32a

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_70.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_CoordWeak
import Definitions.hex_ba.hex_58.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ThetaFunctionArchimedeanFrameStatement
import Definitions.hex_d7.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ThetaMultiplierQuadraticCharacterStatement
import Definitions.hex_be.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionValueUniqueBaseChangeStatement
import Definitions.hex_34.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFullTorsionNumberFieldStatement
import Definitions.hex_bc.hex_84.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionValueIntegralStatement
import Definitions.hex_74.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TorsionValueNormEqThetaNormStatement
import Definitions.hex_2c.hex_83.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaFunctionEvenBoundStatement
import Definitions.hex_11.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsThetaSupBoundLogMean
import Theorems.hex_a6.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Sup_exists_pt
import Theorems.hex_18.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Sup_nrm_pos_iff
import Theorems.hex_58.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Sup_pow_eq_one_iff
import Theorems.hex_c7.hex_5e.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Sup_pt_eq_iff
import Theorems.hex_fb.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Sup_pt_over
import Theorems.hex_9f.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Sup_sum_comp_algebraMap
import Theorems.hex_68.hex_b7.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Sup_sum_log_norm_nonneg
import Theorems.hex_08.hex_0e.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Sup_tors_transport
import Theorems.hex_a8.hex_df.Thm_GlobalTheory_T_exists_full_torsion_number_field
import Theorems.hex_7e.hex_c9.Thm_GlobalTheory_T_torsion_value_integral
import Theorems.hex_da.hex_66.Thm_GlobalTheory_T_torsion_value_norm_eq_theta_norm
import Theorems.hex_9c.hex_de.Thm_GlobalTheory_T_torsion_value_unique_base_change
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.Sup
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {L : Type} [Field L] [NumberField L]
theorem solution (D : PPData H L) (th : Out.H0 D.t.PP.L 1) (f : ∀ σ, D.Frame σ)
    (θ : (L →+* ℂ) → (Fin D.g → ℂ) → ℂ) (hθ : ∀ σ, (f σ).IsFn th (θ σ)) (b c : (L →+* ℂ) → ℝ)
    (hb : ∀ σ, 0 < b σ)
    (h : ∀ σ, ∀ᶠ m : ℕ in Filter.atTop, ∀ (Ix : Type) [Fintype Ix] (r : Ix → Fin D.g → ℂ),
      (∀ i, (m : ℂ) • r i ∈ (f σ).u.Λ ∧ θ σ (r i) ≠ 0) →
      (∀ w : Fin D.g → ℂ, (m : ℂ) • w ∈ (f σ).u.Λ → θ σ w ≠ 0 → ∃! i, w - r i ∈ (f σ).u.Λ) →
      Nonempty Ix ∧ (Fintype.card Ix : ℝ) * c σ ≤ ∑ i, -Real.log ((f σ).nrm 1 (θ σ) (r i) / b σ)) :
    ∑ σ, c σ ≤ ∑ σ, Real.log (b σ) := by
  obtain ⟨m, hmall, hm1⟩ := ((Filter.eventually_all.2 h).and (Filter.eventually_ge_atTop 1)).exists
  obtain ⟨K, _, _, _, x, hx, hu⟩ := GlobalTheory.T.exists_full_torsion_number_field E H L D m hm1
  have hT0 := fun i => (GlobalTheory.T.torsion_value_unique_base_change E H L D 1 th K _ (x i) m hm1 (hx i))
  choose T hT using fun i => (hT0 i).1.exists
  have hTint := fun i => GlobalTheory.T.torsion_value_integral E H L D th K _ (x i) m (T i) (hT i)
  let res : (K →+* ℂ) → (L →+* ℂ) := fun τ => τ.comp (algebraMap L K)
  have hemb : ∀ τ : K →+* ℂ, spMap τ ≫ spMap ((algebraMap L K).comp (algebraMap (𝓞 L) L)) = emb (res τ) := by
    intro τ
    simp only [emb, res, spMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hpt : ∀ (τ : K →+* ℂ) i, ∃ y : Over.mk (emb (res τ)) ⟶ D.t.G, y.left = spMap τ ≫ (x i).left ∧ y ^ m = 1 ∧
      TorsVal D.t.PP th y m (τ (T i)) := by
    intro τ i
    let p : Over.mk (spMap τ ≫ spMap ((algebraMap L K).comp (algebraMap (𝓞 L) L))) ⟶
        Over.mk (spMap ((algebraMap L K).comp (algebraMap (𝓞 L) L))) := Over.homMk (spMap τ) rfl
    have h1 : TorsVal D.t.PP th (p ≫ x i) m (τ (T i)) := (hT0 i).2 ℂ τ _ (T i) rfl (hT i)
    have h2 : (p ≫ x i) ^ m = 1 := by
      rw [← comp_pow, hx i, comp_one]
    obtain ⟨y, hl, hv, hp⟩ := tors_transport th (hemb τ) (p ≫ x i)
    exact ⟨y, hl, hp m h2, hv _ _ h1⟩
  choose y hyl hy1 hyT using hpt
  have hex := fun τ i => exists_pt (f (res τ)) (y τ i)
  choose r hr using hex
  have hnorm : ∀ (τ : K →+* ℂ) (i) (w : Fin D.g → ℂ), (y τ i).left = (f (res τ)).pt w →
      ‖τ (T i)‖ = (f (res τ)).nrm 1 (θ (res τ)) w ^ (m ^ 2) := fun τ i w hw =>
    GlobalTheory.T.torsion_value_norm_eq_theta_norm E H L D (res τ) (f _) 1 th (θ _) (y τ i) w m (τ (T i)) (hθ _) hw (hyT τ i)
  have hm2 : m ^ 2 ≠ 0 := by positivity
  have hne : ∀ (τ : K →+* ℂ) (i) (w : Fin D.g → ℂ), (y τ i).left = (f (res τ)).pt w →
      (T i ≠ 0 ↔ θ (res τ) w ≠ 0) := by
    intro τ i w hw
    have h1 := hnorm τ i w hw
    rw [← nrm_pos_iff (f (res τ)) 1]
    have h0 : 0 ≤ (f (res τ)).nrm 1 (θ (res τ)) w :=
      mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
    constructor
    · intro hT
      have : 0 < ‖τ (T i)‖ := norm_pos_iff.mpr ((map_ne_zero τ).mpr hT)
      rw [h1] at this
      rcases h0.lt_or_eq with h | h
      · exact h
      · rw [← h, zero_pow hm2] at this
        exact absurd this (lt_irrefl _)
    · intro hp hT
      rw [hT, map_zero, norm_zero] at h1
      exact absurd h1.symm (pow_pos hp _).ne'
  classical
  let Ix : Type := {i // T i ≠ 0}
  letI : Fintype Ix := (inferInstance : Fintype {i // T i ≠ 0})
  have hkey : ∀ τ : K →+* ℂ, Nonempty Ix ∧ (Fintype.card Ix : ℝ) * c (res τ) ≤
      ∑ i : Ix, -Real.log ((f (res τ)).nrm 1 (θ (res τ)) (r τ i.1) / b (res τ)) := by
    intro τ
    refine hmall (res τ) Ix (fun i => r τ i.1) (fun i => ⟨?_, ?_⟩) ?_
    · exact (pow_eq_one_iff (f (res τ)) (y τ i.1) (r τ i.1) (hr τ i.1) m).1 (hy1 τ i.1)
    · exact (hne τ i.1 _ (hr τ i.1)).1 i.2
    · intro w hw hθw
      let yw : Over.mk (emb (res τ)) ⟶ D.t.G := Over.homMk ((f (res τ)).pt w) (pt_over (f (res τ)) w)
      have hyw : yw ^ m = 1 := (pow_eq_one_iff (f (res τ)) yw w rfl m).2 hw
      obtain ⟨i, hi, huniq⟩ := hu ℂ τ (emb (res τ)) yw (hemb τ).symm hyw
      have hi' : (y τ i).left = (f (res τ)).pt w := by rw [hyl]; exact hi.symm
      refine ⟨⟨i, (hne τ i w hi').2 hθw⟩, ?_, ?_⟩
      · exact (pt_eq_iff (f (res τ)) w (r τ i)).1 (hi'.symm.trans (hr τ i))
      · intro j hj
        have h3 := (pt_eq_iff (f (res τ)) w (r τ j.1)).2 hj
        apply Subtype.ext
        apply huniq
        change (f (res τ)).pt w = _
        rw [h3, ← hr τ j.1, hyl]
  have hτ : Nonempty (K →+* ℂ) := Fintype.card_pos_iff.1 (by
    rw [NumberField.Embeddings.card]; exact Module.finrank_pos)
  obtain ⟨τ₀⟩ := hτ
  haveI hIx : Nonempty Ix := (hkey τ₀).1
  have hcard : (0 : ℝ) < Fintype.card Ix := by exact_mod_cast Fintype.card_pos
  have hmr : (0 : ℝ) < (m : ℝ) ^ 2 := by
    have : (0 : ℝ) < m := by exact_mod_cast hm1
    positivity

  have hlog : ∀ (τ : K →+* ℂ) (i : Ix),
      (m : ℝ) ^ 2 * -Real.log ((f (res τ)).nrm 1 (θ (res τ)) (r τ i.1) / b (res τ)) =
        -Real.log ‖τ (T i.1)‖ + (m : ℝ) ^ 2 * Real.log (b (res τ)) := by
    intro τ i
    have hp : 0 < (f (res τ)).nrm 1 (θ (res τ)) (r τ i.1) :=
      (nrm_pos_iff _ 1 _ _).2 ((hne τ i.1 _ (hr τ i.1)).1 i.2)
    rw [hnorm τ i.1 _ (hr τ i.1), Real.log_div hp.ne' (hb _).ne', Real.log_pow]
    push_cast
    ring
  have hsum : ∑ τ : K →+* ℂ, (Fintype.card Ix : ℝ) * ((m : ℝ) ^ 2 * c (res τ)) ≤
      ∑ τ : K →+* ℂ, ∑ i : Ix, (-Real.log ‖τ (T i.1)‖ + (m : ℝ) ^ 2 * Real.log (b (res τ))) := by
    refine Finset.sum_le_sum fun τ _ => ?_
    have h1 := mul_le_mul_of_nonneg_left (hkey τ).2 hmr.le
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun i _ => hlog τ i)] at h1
    calc _ = (m : ℝ) ^ 2 * ((Fintype.card Ix : ℝ) * c (res τ)) := by ring
      _ ≤ _ := h1
  have hprod : ∑ τ : K →+* ℂ, ∑ i : Ix, (-Real.log ‖τ (T i.1)‖ + (m : ℝ) ^ 2 * Real.log (b (res τ))) ≤
      ∑ τ : K →+* ℂ, (Fintype.card Ix : ℝ) * ((m : ℝ) ^ 2 * Real.log (b (res τ))) := by
    have h1 : ∑ τ : K →+* ℂ, ∑ i : Ix, (-Real.log ‖τ (T i.1)‖ + (m : ℝ) ^ 2 * Real.log (b (res τ))) =
        -∑ i : Ix, ∑ τ : K →+* ℂ, Real.log ‖τ (T i.1)‖ +
          ∑ τ : K →+* ℂ, (Fintype.card Ix : ℝ) * ((m : ℝ) ^ 2 * Real.log (b (res τ))) := by
      rw [Finset.sum_comm (f := fun (i : Ix) (τ : K →+* ℂ) => Real.log ‖τ (T i.1)‖), ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    rw [h1]
    have h2 : 0 ≤ ∑ i : Ix, ∑ τ : K →+* ℂ, Real.log ‖τ (T i.1)‖ :=
      Finset.sum_nonneg fun i _ => sum_log_norm_nonneg K (T i.1) (hTint i.1) i.2
    linarith
  have hfin := hsum.trans hprod
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hfin
  have hfin2 := le_of_mul_le_mul_left (le_of_mul_le_mul_left hfin hcard) hmr
  have e1 := sum_comp_algebraMap L K c
  have e2 := sum_comp_algebraMap L K (fun σ => Real.log (b σ))
  have hfin3 : (Module.finrank L K : ℝ) * ∑ σ, c σ ≤ (Module.finrank L K : ℝ) * ∑ σ, Real.log (b σ) := by
    rw [← e1, ← e2]; exact hfin2
  haveI : FiniteDimensional L K := Module.Finite.of_restrictScalars_finite ℚ L K
  have hd : (0 : ℝ) < Module.finrank L K := by exact_mod_cast Module.finrank_pos
  exact le_of_mul_le_mul_left hfin3 hd
