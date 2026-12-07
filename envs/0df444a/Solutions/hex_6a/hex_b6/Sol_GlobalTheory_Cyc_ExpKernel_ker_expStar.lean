-- Prove2me | solution 1 for GlobalTheory.Cyc.ExpKernel.ker_expStar
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T01:59:31.978796+00:00
-- url     : https://prove2.me/submissions/7a591746-029e-4c7f-a062-375c01fcf035

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Definitions.hex_f5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormSubLtOneOfFix
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_82.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualExponentialExistsUniqueCyclotomicLevel
import Definitions.hex_ba.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualExponentialImageContainsLattice
import Definitions.hex_bf.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsForallEqPowOfPowEqSelf
import Definitions.hex_34.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaFix
import Definitions.hex_1c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusAndExponentModEq
import Definitions.hex_f3.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDegree
import Definitions.hex_f8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardCocyclesCharRepModPowLeOfDuality
import Definitions.hex_4a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DependentOfCardLe
import Definitions.hex_77.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualExponentialKernelCyclotomicCocycles
import Theorems.hex_aa.hex_ef.Thm_GlobalTheory_Cyc_ExpKernel_cocycles_dependent
import Theorems.hex_20.hex_bd.Thm_GlobalTheory_Cyc_ExpKernel_exists_unramified_hom
import Theorems.hex_0e.hex_99.Thm_GlobalTheory_Cyc_ExpKernel_expStar_congr
import Theorems.hex_e3.hex_68.Thm_GlobalTheory_Cyc_ExpKernel_expStar_sum
import Theorems.hex_73.hex_ed.Thm_GlobalTheory_Cyc_ExpKernel_expStar_unramified
import Theorems.hex_01.hex_c8.Thm_GlobalTheory_Cyc_ExpKernel_expStar_zero
import Theorems.hex_27.hex_b7.Thm_GlobalTheory_Cyc_IsCyc_continuous
import Theorems.hex_f6.hex_fe.Thm_GlobalTheory_Cyc_LiftExp_norm_zpow_sub_one
import Theorems.hex_2e.hex_2e.Thm_GlobalTheory_Cyc_TwistLift_finite_Ks
import Theorems.hex_8a.hex_fd.Thm_GlobalTheory_Cyc_gen_dense
import Theorems.hex_4b.hex_94.Thm_GlobalTheory_ExpDef_expStar_existsUnique
import Theorems.hex_19.hex_5d.Thm_GlobalTheory_ExpImage_expStar_image
import Theorems.hex_dc.hex_bb.Thm_GlobalTheory_ExpImage_one_mem_FilB
import Theorems.hex_1e.hex_9b.Thm_GlobalTheory_InertiaEigenvalues_isActC_galActC
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Cyc.TwistLift GlobalTheory.ExpImage
namespace GlobalTheory.Cyc.ExpKernel
variable {l : ℕ} [Fact l.Prime]
variable {LT : LocTheory} {G : Subgroup (GQ l)} {e : ℕ}
theorem kernel_line (D : Formalism.BasicNotions.D7) (h2 : adm2 D) (h4 : ArchimedeanSignatureMatching D) (K : FinExt l) (s : ℕ)
    (hs : Lev l s) (e : ℕ) (z z₀ : GQ l → ℚ_[l]) (hz : ExpStar D.loc (Gj K s) e z 0)
    (hz₀ : ExpStar D.loc (Gj K s) e z₀ 0) (hne : ∃ σ ∈ Gj K s, z₀ σ ≠ 0) :
    ∃ a : ℚ_[l], ∀ σ ∈ Gj K s, z σ = a * z₀ σ := by
  classical
  haveI := finite_Ks K s
  let v := Module.finBasis ℚ_[l] (Ks K s)
  have hl0 : (l : Om l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have hex : ∀ i, ∃ (a : ℚ_[l]) (w : GQ l → ℚ_[l]), a ≠ 0 ∧
      ExpStar D.loc (Gj K s) e w ((l : Om l) ^ betaE l s e * (a • (v i : Om l))) := by
    intro i
    obtain ⟨a, ha0, ha⟩ := NormedField.exists_norm_lt ℚ_[l] (r := (max ‖(v i : Om l)‖ 1)⁻¹)
      (by positivity)
    obtain ⟨w, -, hw⟩ := GlobalTheory.ExpImage.expStar_image D l K s hs e (a • (v i : Om l))
      ((Ks K s).smul_mem (v i).2) (by
        rw [norm_smul]
        calc ‖a‖ * ‖(v i : Om l)‖ ≤ (max ‖(v i : Om l)‖ 1)⁻¹ * max ‖(v i : Om l)‖ 1 := by
              gcongr; exact le_max_left _ _
          _ = 1 := inv_mul_cancel₀ (by positivity))
    exact ⟨a, w, norm_pos_iff.1 ha0, hw⟩
  choose a w ha hw using hex
  let Z : Option (Option (Fin (Module.finrank ℚ_[l] (Ks K s)))) → GQ l → ℚ_[l] :=
    fun o => o.elim z fun o' => o'.elim z₀ w
  let A : Option (Option (Fin (Module.finrank ℚ_[l] (Ks K s)))) → Om l :=
    fun o => o.elim 0 fun o' => o'.elim 0 fun i => (l : Om l) ^ betaE l s e * (a i • (v i : Om l))
  have hZA : ∀ o, ExpStar D.loc (Gj K s) e (Z o) (A o) := by
    rintro (_ | _ | i)
    exacts [hz, hz₀, hw i]
  obtain ⟨c, hc0, hc⟩ := cocycles_dependent h2 h4 (D.loc l).χQ (D.loc l).χQ_cyc K s hs e
    (by simp) Z (fun o => (hZA o).1)
  have h1 := expStar_congr (expStar_sum Finset.univ Z A c hZA) (z' := fun _ => 0)
    (fun σ hσ => (hc σ hσ).symm)
  have hA : ∑ o, c o • A o = (l : Om l) ^ betaE l s e *
      ((∑ i, (c (some (some i)) * a i) • v i : Ks K s) : Om l) := by
    simp only [Fintype.sum_option, A, Option.elim, smul_zero, zero_add]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul, mul_smul_comm (c _)]
  have h3 := (GlobalTheory.ExpDef.expStar_existsUnique D l K s hs e).2 _ _ 0
    (by rw [hA]; exact mul_mem (zpow_mem (natCast_mem _ _) _) (Subtype.prop _)) (zero_mem _)
    h1 expStar_zero
  rw [hA, mul_eq_zero, or_iff_right (zpow_ne_zero _ hl0), ZeroMemClass.coe_eq_zero] at h3
  have h5 : ∀ i, c (some (some i)) = 0 := fun i =>
    (mul_eq_zero.1 (Fintype.linearIndependent_iff.1 v.linearIndependent _ h3 i)).resolve_right (ha i)
  have h6 : ∀ σ ∈ Gj K s, c none * z σ + c (some none) * z₀ σ = 0 := fun σ hσ => by
    simpa [Fintype.sum_option, Z, h5] using hc σ hσ
  have h7 : c none ≠ 0 := by
    intro h
    obtain ⟨σ, hσ, hσ0⟩ := hne
    have h8 := h6 σ hσ
    rw [h, zero_mul, zero_add] at h8
    apply hc0
    funext o
    rcases o with _ | _ | i
    exacts [h, (mul_eq_zero.1 h8).resolve_right hσ0, h5 i]
  refine ⟨-(c (some none) / c none), fun σ hσ => ?_⟩
  field_simp
  linear_combination h6 σ hσ
end GlobalTheory.Cyc.ExpKernel
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Cyc.TwistLift GlobalTheory.ExpImage
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.ExpKernel
variable {l : ℕ} [Fact l.Prime]
variable {LT : LocTheory} {G : Subgroup (GQ l)} {e : ℕ}
theorem solution : ∀ (D : Formalism.BasicNotions.D7), adm2 D → ArchimedeanSignatureMatching D → ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ), Lev l s → ∀ (e : ℕ) (z : GQ l → ℚ_[l]), ExpStar D.loc (Gj K s) e z 0 → (0 < e → CobOn (Gj K s) (fun σ y => (((D.loc l).χQ σ ^ (-(e : ℤ)) : ℚ_[l]ˣ) : ℚ_[l]) * y) Set.univ z) ∧ (e = 0 → ∀ σ ∈ Gj K s, (∀ x : Om l, ‖x‖ ≤ 1 → ‖σ x - x‖ < 1) → z σ = 0) := by
  intro D h2 h4 l _ K s hs e z hz
  have hχ : IsCyc (D.loc l).χQ := (D.loc l).χQ_cyc
  refine ⟨fun he => ?_, ?_⟩
  · obtain ⟨g₀, hg₀, hg₁⟩ := (gen_dense l _ _ (GlobalTheory.InertiaEigenvalues.isActC_galActC l) hχ K s hs).1
    have h0 : ExpStar D.loc (Gj K s) e
        (fun σ => (((D.loc l).χQ σ ^ (-(e : ℤ)) : ℚ_[l]ˣ) : ℚ_[l]) - 1) 0 := by
      refine ⟨⟨?_, fun _ _ => trivial, fun σ _ τ _ => ?_⟩, 1, one_mem_FilB, fun σ _ => ?_⟩
      · simp only [Units.val_zpow_eq_zpow_val]
        exact ((hχ.continuous.zpow₀ _ fun g => Or.inl (Units.ne_zero _)).sub
          continuous_const).continuousOn
      · simp only [map_mul, mul_zpow, Units.val_mul]
        ring
      · simp
    obtain ⟨a, ha⟩ := kernel_line D h2 h4 K s hs e z _ hz h0 ⟨g₀, hg₀, by
      have h1 := LiftExp.norm_zpow_sub_one l s hs _ hg₁ (-(e : ℤ)) (by omega)
      rw [← norm_pos_iff, Units.val_zpow_eq_zpow_val, h1]
      exact zpow_pos (by exact_mod_cast (Fact.out : l.Prime).pos) _⟩
    exact ⟨a, trivial, fun σ hσ => by rw [ha σ hσ]; ring⟩
  · rintro rfl σ hσ hI
    obtain ⟨u, hu1, hu2, hu3, τ, hτ, hu4⟩ := exists_unramified_hom (l := l) ⟨Ks K s, finite_Ks K s⟩
    obtain ⟨a, ha⟩ := kernel_line D h2 h4 K s hs 0 z (fun σ => (u σ : ℚ_[l])) hz
      (expStar_unramified D ⟨Ks K s, finite_Ks K s⟩ u hu1 hu2 hu3)
      ⟨τ, hτ, fun h => hu4 (PadicInt.coe_eq_zero.1 h)⟩
    rw [ha σ hσ, hu3 σ hI]
    simp
