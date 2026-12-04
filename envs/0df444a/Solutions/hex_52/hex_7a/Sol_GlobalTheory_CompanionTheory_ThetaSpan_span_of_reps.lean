-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaSpan.span_of_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T03:08:03.748988+00:00
-- url     : https://prove2.me/submissions/263a426d-f1b3-4c24-9674-53c00886f26a

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_5d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FourierCoeffUnitCubeTranslateOfEntirePeriodic
import Definitions.hex_21.hex_53.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_EntirePeriodicEqZeroOfFourierCoeffEqZero
import Definitions.hex_2d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_CardLePowOfLinearIndependent
import Definitions.hex_b7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsUnitOfLagrangian
import Definitions.hex_9c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_CardLePowOfLinearIndependentThetaPrincipal
import Definitions.hex_8b.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaFunctionSupBound
import Theorems.hex_77.hex_08.Thm_GlobalTheory_CompanionTheory_ThetaSpan_exists_eq_const_mul
import Theorems.hex_75.hex_ef.Thm_GlobalTheory_CompanionTheory_ThetaSpan_exists_reps
import Theorems.hex_2e.hex_34.Thm_GlobalTheory_CompanionTheory_ThetaSpan_card_le_of_unimodular
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_CompanionTheory_ThetaSpan_linearIndependent_of_law
import Theorems.hex_a5.hex_f5.Thm_GlobalTheory_CompanionTheory_ThetaSpan_re_hh_expand
import Theorems.hex_61.hex_0a.Thm_GlobalTheory_CompanionTheory_ThetaSpan_differentiable_tr
import Theorems.hex_20.hex_65.Thm_GlobalTheory_CompanionTheory_ThetaSpan_tr_ne_zero
import Theorems.hex_ef.hex_21.Thm_GlobalTheory_CompanionTheory_ThetaSpan_tr_translate
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaSpan
open Complex Matrix Filter Topology
variable {g : ℕ} {Hm : Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.CompanionTheory.ThetaSpan
theorem _root_.solution (Λ : Submodule ℤ (Fin g → ℂ)) [DiscreteTopology Λ]
    (hs : Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤) (hH : Hm.IsHermitian)
    (hpos : ∀ z : Fin g → ℂ, z ≠ 0 → 0 < (z ⬝ᵥ Hm.mulVec (star z)).re)
    (χ : Λ → ℂ) (hχ : ∀ l, ‖χ l‖ = 1)
    (hint : ∀ l l' : Λ, ∃ k : ℤ, (hh Hm l l').im = k)
    (huni : ∀ w : Fin g → ℂ, (∀ l : Λ, ∃ k : ℤ, (hh Hm w l).im = k) → w ∈ Λ)
    (m : ℕ) (hm : 1 ≤ m) (θ : (Fin g → ℂ) → ℂ) (hθd : Differentiable ℂ θ)
    (hθ : ∀ (l : Λ) w, θ (w + l) =
      χ l * cexp (Real.pi * hh Hm w l + Real.pi / 2 * hh Hm l l) * θ w) (hθ0 : θ ≠ 0)
    {Ix : Type} [Fintype Ix] (r : Ix → Fin g → ℂ) (f : Ix → (Fin g → ℂ) → ℂ)
    (hrep : ∀ w : Fin g → ℂ, (m : ℂ) • w ∈ Λ → ∃ i, w - r i ∈ Λ)
    (hfd : ∀ i, Differentiable ℂ (f i))
    (hnorm : ∀ i w, ‖f i w‖ * Real.exp (-(Real.pi * ((m ^ 2 : ℕ) : ℝ) / 2) * (hh Hm w w).re) =
      ‖θ (r i + (m : ℂ) • w)‖ * Real.exp (-(Real.pi * ((1 : ℕ) : ℝ) / 2) *
        (hh Hm (r i + (m : ℂ) • w) (r i + (m : ℂ) • w)).re))
    (hfl : ∀ i (l : Λ) z, f i (z + l) =
      (χ l * cexp (Real.pi * hh Hm z l + Real.pi / 2 * hh Hm l l)) ^ (m ^ 2) * f i z)
    (F : (Fin g → ℂ) → ℂ) (hFd : Differentiable ℂ F)
    (hFl : ∀ (l : Λ) z, F (z + l) =
      (χ l * cexp (Real.pi * hh Hm z l + Real.pi / 2 * hh Hm l l)) ^ (m ^ 2) * F z) :
    ∃ c : Ix → ℂ, F = ∑ i, c i • f i := by
  have hprop : ∀ i, ∃ c : ℂ, c ≠ 0 ∧ f i = c • tr Hm m θ (r i) := fun i => by
    refine exists_eq_const_mul (hfd i) (differentiable_tr m hθd _)
      (Real.exp (-(Real.pi / 2) * (hh Hm (r i) (r i)).re)) (Real.exp_pos _) (fun w => ?_)
      (tr_ne_zero hm hθ0 _)
    have h := hnorm i w
    rw [re_hh_expand hH] at h
    have hX : ‖f i w‖ = ‖θ (r i + (m : ℂ) • w)‖ * Real.exp (-(Real.pi * ((1 : ℕ) : ℝ) / 2) *
        ((hh Hm (r i) (r i)).re + 2 * m * (hh Hm w (r i)).re + (m : ℝ) ^ 2 * (hh Hm w w).re)) *
        Real.exp ((Real.pi * ((m ^ 2 : ℕ) : ℝ) / 2) * (hh Hm w w).re) := by
      rw [← h, mul_assoc, ← Real.exp_add]
      simp
    have hN : ‖tr Hm m θ (r i) w‖ = ‖θ (r i + (m : ℂ) • w)‖ *
        Real.exp (-(Real.pi * m * (hh Hm w (r i)).re)) := by
      simp only [tr]
      rw [norm_mul, Complex.norm_exp]
      congr 2
      simp
    rw [hX, hN, mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
    congr 2
    push_cast
    ring
  choose c hc0 hfe using hprop
  have hχ0 : ∀ l, χ l ≠ 0 := fun l h => by
    have := hχ l
    rw [h, norm_zero] at this
    exact zero_ne_one this
  obtain ⟨J, _, s, hcard, hinj⟩ := exists_reps Λ hs m hm r hrep
  have hli : LinearIndependent ℂ (fun a => f (s a)) := by
    refine linearIndependent_of_law Λ huni (fun a => r (s a)) hinj _ (fun a => ?_)
      (fun l => (m : ℂ)⁻¹ • (l : Fin g → ℂ))
      (fun l w => χ l * cexp (Real.pi * m * hh Hm w l + Real.pi / 2 * hh Hm l l))
      (fun l w => mul_ne_zero (hχ0 l) (Complex.exp_ne_zero _)) (fun a l w => ?_)
    · rw [hfe]
      exact smul_ne_zero (hc0 _) (tr_ne_zero hm hθ0 _)
    · simp only [hfe, Pi.smul_apply, smul_eq_mul]
      rw [tr_translate Λ hH hm χ hθ]
      ring
  have hsp : F ∈ Submodule.span ℂ (Set.range fun a => f (s a)) := by
    by_contra hF
    let eqv := Fintype.equivFin J
    have h1 : LinearIndependent ℂ (fun k => f (s (eqv.symm k))) :=
      hli.comp _ eqv.symm.injective
    have h2 : F ∉ Submodule.span ℂ (Set.range fun k => f (s (eqv.symm k))) := by
      rwa [show (Set.range fun k => f (s (eqv.symm k))) = Set.range fun a => f (s a) from
        eqv.symm.surjective.range_comp fun a => f (s a)]
    have h3 := linearIndependent_fin_cons.2 ⟨h1, h2⟩
    have h4 := card_le_of_unimodular Λ hs hH hpos χ hχ hint huni (m ^ 2) (Nat.one_le_pow _ _ hm)
      (Fintype.card J + 1) _ (fun k => by
        refine Fin.cases ?_ (fun j => ?_) k
        · simp only [Fin.cons_zero]
          exact ⟨hFd, hFl⟩
        · simp only [Fin.cons_succ]
          exact ⟨hfd _, hfl _⟩) h3
    omega
  have hsp' : F ∈ Submodule.span ℂ (Set.range f) :=
    Submodule.span_mono (Set.range_comp_subset_range s f) hsp
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hsp'
  exact ⟨d, hd.symm⟩
end GlobalTheory.CompanionTheory.ThetaSpan
