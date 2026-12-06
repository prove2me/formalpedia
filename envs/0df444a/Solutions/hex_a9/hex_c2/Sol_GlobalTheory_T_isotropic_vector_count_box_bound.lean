-- Prove2me | solution 1 for GlobalTheory.T.isotropic_vector_count_box_bound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:14:15.37693+00:00
-- url     : https://prove2.me/submissions/40886be6-51cf-4df0-ac5f-0174eb7bca21

import Mathlib
import Definitions.hex_75.hex_11.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CountingRationalVectorsBoxBound
import Definitions.hex_3a.hex_c5.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_HypJ
import Definitions.hex_48.hex_a6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CountingRationalVectorsBoxBoundStatement
import Theorems.hex_4d.hex_24.Thm_GlobalTheory_CompanionTheory_AdeleTop_adele_top
import Theorems.hex_c5.hex_7f.Thm_GlobalTheory_CompanionTheory_Adelic_geom_sum_int
import Theorems.hex_19.hex_f5.Thm_GlobalTheory_CompanionTheory_SW_IsoBox_actTup_smul
import Theorems.hex_f6.hex_46.Thm_GlobalTheory_CompanionTheory_SW_IsoBox_continuous_actTup
import Theorems.hex_5f.hex_b8.Thm_GlobalTheory_CompanionTheory_SW_IsoBox_isotropic_preimage
import Theorems.hex_22.hex_65.Thm_GlobalTheory_CompanionTheory_SW_IsoCount_actW_smul
import Theorems.hex_86.hex_2a.Thm_GlobalTheory_CompanionTheory_SW_TopK_topTens_props
import Theorems.hex_d8.hex_0e.Thm_GlobalTheory_CompanionTheory_SW_finVol_unitaryGroup
import Theorems.hex_5d.hex_61.Thm_GlobalTheory_T_adelic_boxes_compact_exhaust
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_T_exists_real_flow_adelic_units
import Theorems.hex_7b.hex_3b.Thm_GlobalTheory_T_flow_lattice_count_bounded
import Theorems.hex_de.hex_e8.Thm_GlobalTheory_T_fundamental_domain_transport_congruent_form
import Theorems.hex_c9.hex_92.Thm_GlobalTheory_T_hyperbolic_fundamental_domain_cover
import Theorems.hex_52.hex_8b.Thm_GlobalTheory_T_isotropic_vector_splits_hyperbolic_plane
import Theorems.hex_db.hex_91.Thm_GlobalTheory_T_tensor_locally_compact_ring
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
namespace GlobalTheory.CompanionTheory.SW.IsoCount
set_option maxHeartbeats 600000
theorem mean_isotropic_count_le : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → 1 ≤ M → FinVol F E σ M J → ∀ τ : Multiplicative ℝ →* (AF F ⊗[F] E)ˣ, IsFlow τ → ∀ (μ : Measure (HA (AF F) σ (hypJ J))) (𝓕 : Set (HA (AF F) σ (hypJ J))), IsHaarH F E σ (M + 2) (hypJ J) μ → IsFDH F E σ (M + 2) (hypJ J) μ 𝓕 → ∀ Ω : Set (Fin 1 → Fin (M + 2) → AF F ⊗[F] E), IsCompact Ω → ∃ C : ℝ, ∀ r : ℝ, 0 < r → cntI σ _ μ 𝓕 {X : Fin 1 → Fin (M + 2) → E | X ≠ 0 ∧ gramE σ (hypJ J) X = 0} (fun Y => (Set.indicator Ω (fun _ => (1 : ℝ≥0∞))) (((τ (Multiplicative.ofAdd (-Real.log r)) : (AF F ⊗[F] E)ˣ) : AF F ⊗[F] E) • Y)) ≤ ENNReal.ofReal (C * r ^ (2 * Module.finrank ℚ F * (M + 1))) := by
  intro F E _ _ _ _ _ σ hcm M J hJ hM hfin τ hτ μ 𝓕 hμ h𝓕 Ω hΩ
  obtain ⟨⟨_, _, _⟩, -⟩ := GlobalTheory.CompanionTheory.AdeleTop.adele_top F
  obtain ⟨_, _, _, _, hsc, -, -, hB, -⟩ := GlobalTheory.CompanionTheory.SW.TopK.topTens_props F E σ hcm (AF F)
  have := hB 1 (M + 2)
  obtain ⟨Y, Kc, hY, hKc, hY1, hmain⟩ := GlobalTheory.T.hyperbolic_fundamental_domain_cover F E σ hcm M J hJ hfin τ hτ μ 𝓕 hμ h𝓕
  have hc : Continuous fun p : ((Fin 1 → Fin (M + 2) → AF F ⊗[F] E) × (Fin 1 → Fin (M + 2) → AF F ⊗[F] E)) ×
      (Fin 1 → Fin (M + 2) → AF F ⊗[F] E) => fun (_ _ : Fin 1) => hR (AF F) σ (hypJ J) (p.1.2 0) (p.2 0) := by
    refine continuous_pi fun _ => continuous_pi fun _ => ?_
    simp only [hR, hform]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((hsc.comp ((continuous_apply_apply 0 i).comp continuous_fst.snd)).mul continuous_const).mul
        ((continuous_apply_apply 0 j).comp continuous_snd)
  obtain ⟨x₀, C, hlat⟩ := GlobalTheory.T.flow_lattice_count_bounded F E σ hcm τ hτ 1 _ ((hY.prod hΩ).image hc)
  obtain ⟨C', hC'⟩ := GlobalTheory.CompanionTheory.Adelic.geom_sum_int (Module.finrank ℚ F) M Module.finrank_pos hM x₀ C
  refine ⟨Kc.toReal * C', fun r hr => ?_⟩
  set t : AF F ⊗[F] E := ((τ (Multiplicative.ofAdd (-Real.log r)) : (AF F ⊗[F] E)ˣ) : AF F ⊗[F] E) with ht
  set Z : Set (Fin 1 → Fin (M + 2) → E) := {X | X ≠ 0 ∧ gramE σ (hypJ J) X = 0} with hZ
  let R : Setoid (Fin 1 → Fin (M + 2) → E) := MulAction.orbitRel Eˣ _
  set L : Set (Fin 1 → Fin (M + 2) → E) := {X | X ∈ Z ∧ (Quotient.mk R X).out = X} with hL
  set Φ : (Fin 1 → Fin (M + 2) → AF F ⊗[F] E) → ℝ≥0∞ := fun y => ∑' l : Eˣ,
    Ω.indicator (fun _ => (1 : ℝ≥0∞)) (t • (inclR (F := F) (AF F) (l : E) : AF F ⊗[F] E) • y) with hΦ
  have : Countable E := Countable.of_equiv _ (Module.finBasis ℚ E).equivFun.symm.toEquiv
  have : Countable Eˣ := Units.val_injective.countable
  have hsm : ∀ (l : E) (X : Fin 1 → Fin (M + 2) → E), ratTup (F := F) (AF F) (l • X) =
      (inclR (F := F) (AF F) l : AF F ⊗[F] E) • ratTup (AF F) X := fun l X =>
    funext fun a => funext fun i => map_mul _ _ _
  have h1 : cntI σ _ μ 𝓕 Z (fun Y => Ω.indicator (fun _ => (1 : ℝ≥0∞)) (t • Y)) ≤ cntI σ _ μ 𝓕 L Φ := by
    refine lintegral_mono fun h => ?_
    have hex : ∀ X : Z, ∃ p : L × Eˣ, (p.2 : E) • p.1.1 = X.1 := fun X => by
      obtain ⟨Y₀, l, hl, hY⟩ : ∃ (Y₀ : Fin 1 → Fin (M + 2) → E) (l : Eˣ), (l : E) • Y₀ = X.1 ∧
          (Quotient.mk R Y₀).out = Y₀ := by
        obtain ⟨l, hl⟩ : ∃ l : Eˣ, l • (Quotient.mk R X.1).out = X.1 := (R.symm (Quotient.mk_out X.1) :)
        exact ⟨_, l, hl, congrArg Quotient.out (Quotient.out_eq _)⟩
      refine ⟨(⟨Y₀, ⟨fun h0 => X.2.1 (by rw [← hl, h0, smul_zero]), ?_⟩, hY⟩, l), hl⟩
      have h2 := X.2.2
      rw [← hl] at h2
      funext a b
      have h3 := congrFun (congrFun h2 a) b
      have e : gramE σ (hypJ J) ((l : E) • Y₀) a b = σ l * l * gramE σ (hypJ J) Y₀ a b := by
        simp only [gramE, hE, hform, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, RingHom.coe_coe]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [e] at h3
      exact (mul_eq_zero.1 h3).resolve_left (mul_ne_zero ((map_ne_zero σ).2 l.ne_zero) l.ne_zero)
    choose p hp using hex
    have hpi : Function.Injective p := fun X X' e => Subtype.ext (by rw [← hp X, e, hp X'])
    simp only [hΦ, ← ENNReal.tsum_prod]
    refine le_trans (le_of_eq (tsum_congr fun X => ?_)) (ENNReal.tsum_comp_le_tsum_of_injective hpi _)
    rw [← actW_smul _ _ _ _ (inclR _ _), ← hsm, hp]
  have hm : Measurable Φ := Measurable.ennreal_tsum fun l =>
    (measurable_const.indicator hΩ.measurableSet).comp ((continuous_const_smul _).const_smul t).measurable
  refine h1.trans ((hmain Φ hm (fun l y hl => ?_) (fun j => if (j : ℝ) + Real.log r < x₀ then 0 else
    ENNReal.ofReal (C * Real.exp (2 * Module.finrank ℚ F * ((j : ℝ) + Real.log r)))) (fun j p hp => ?_) L
    (fun X hX => hX.1) fun X hX X' hX' l e => ?_).trans ?_)
  · simp only [hΦ, smul_smul (inclR _ _), ← map_mul]
    exact (Equiv.mulRight (Units.mk0 l hl)).tsum_eq fun l : Eˣ =>
      Ω.indicator (fun _ => (1 : ℝ≥0∞)) (t • (inclR (F := F) (AF F) (l : E) : AF F ⊗[F] E) • y)
  · have h2 := hlat ((j : ℝ) + Real.log r)
    rw [Nat.cast_one, mul_one] at h2
    refine le_trans ?_ h2
    let ι : Eˣ → {X : Fin 1 → Fin 1 → E // X ≠ 0} := fun l => ⟨fun _ _ => l, fun h => l.ne_zero (congrFun (congrFun h 0) 0)⟩
    have hι : Function.Injective ι := fun l l' e => Units.ext (congrFun (congrFun (congrArg Subtype.val e) 0) 0)
    refine le_trans (ENNReal.tsum_le_tsum fun l => ?_) (ENNReal.tsum_comp_le_tsum_of_injective hι _)
    by_cases hmem : t • (inclR (F := F) (AF F) (l : E) : AF F ⊗[F] E) •
        ((τ (Multiplicative.ofAdd (-(j : ℝ))) : (AF F ⊗[F] E)ˣ) : AF F ⊗[F] E) • p.1 ∈ Ω
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem]
      refine ⟨(p, _), ⟨hp, hmem⟩, funext fun a => funext fun b => ?_⟩
      have h3 := hY1 p hp
      simp only [hR, hform, Pi.smul_apply, smul_eq_mul, ratTup, ι, neg_add, ofAdd_add, map_mul, Units.val_mul,
        ← ht] at h3 ⊢
      rw [← mul_one (_ * _ * _), ← h3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    · rw [Set.indicator_of_notMem hmem]
      exact zero_le
  · have hl : l ≠ 0 := fun h0 => hX'.1.1 (by rw [e, h0, zero_smul])
    rw [← hX'.2, ← hX.2]
    exact congrArg Quotient.out (Quotient.sound (show R X' X from ⟨Units.mk0 l hl, e.symm⟩))
  · rw [mul_assoc Kc.toReal, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hKc.ne]
    exact mul_le_mul_right (hC' r hr) _
end GlobalTheory.CompanionTheory.SW.IsoCount
end
end
section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.hyperbolic_finite_volume_integral_bound : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → 1 ≤ M → FinVol F E σ M J → ∀ τ : Multiplicative ℝ →* (AF F ⊗[F] E)ˣ, IsFlow τ → ∀ (μ : Measure (HA (AF F) σ (hypJ J))) (𝓕 : Set (HA (AF F) σ (hypJ J))), IsHaarH F E σ (M + 2) (hypJ J) μ → IsFDH F E σ (M + 2) (hypJ J) μ 𝓕 → ∀ Ω : Set (Fin 1 → Fin (M + 2) → AF F ⊗[F] E), IsCompact Ω → ∃ C : ℝ, ∀ r : ℝ, 0 < r → cntI σ _ μ 𝓕 {X : Fin 1 → Fin (M + 2) → E | X ≠ 0 ∧ gramE σ (hypJ J) X = 0} (fun Y => (Set.indicator Ω (fun _ => (1 : ℝ≥0∞))) (((τ (Multiplicative.ofAdd (-Real.log r)) : (AF F ⊗[F] E)ˣ) : AF F ⊗[F] E) • Y)) ≤ ENNReal.ofReal (C * r ^ (2 * Module.finrank ℚ F * (M + 1))) := by
  first | exact @GlobalTheory.CompanionTheory.SW.IsoCount.mean_isotropic_count_le | exact GlobalTheory.CompanionTheory.SW.IsoCount.mean_isotropic_count_le | (intros; apply GlobalTheory.CompanionTheory.SW.IsoCount.mean_isotropic_count_le <;> assumption)
end
section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
namespace GlobalTheory.CompanionTheory.SW
theorem mean_isotropic_box : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → 3 ≤ M → ∀ (μ : Measure (HA (AF F) σ J)) (𝓕 : Set (HA (AF F) σ J)), IsHaarH F E σ M J μ → IsFDH F E σ M J μ 𝓕 → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E) (N : ℕ), 0 < N → ∃ C : ℝ, ∀ r : ℝ, 0 < r → cntI σ J μ 𝓕 {X : Fin 1 → Fin M → E | X ≠ 0 ∧ gramE σ J X = 0} (Set.indicator (box b N r) (fun _ => (1 : ℝ≥0∞))) ≤ ENNReal.ofReal (C * r ^ (2 * Module.finrank ℚ F * (M - 1))) := by
  intro F E _ _ _ _ _ σ hCM M J hJ hM μ 𝓕 hH hF d b N hN
  by_cases hiso : ∃ x : Fin M → E, x ≠ 0 ∧ hE σ J x x = 0
  · obtain ⟨x, hx, hxx⟩ := hiso
    obtain ⟨M₁, hM₁, g, J₁, hJ₁, hg⟩ := GlobalTheory.T.isotropic_vector_splits_hyperbolic_plane F E σ hCM M J hJ x hx hxx
    subst hM₁
    obtain ⟨μ', 𝓕', hH', hF', -, hT⟩ :=
      GlobalTheory.T.fundamental_domain_transport_congruent_form F E σ hCM (M₁ + 2) J hJ g (hypJ J₁) hg μ 𝓕 hH hF
    obtain ⟨τ, hτ⟩ := GlobalTheory.T.exists_real_flow_adelic_units F E σ hCM
    obtain ⟨hbc, -, hsc⟩ := GlobalTheory.T.adelic_boxes_compact_exhaust F E σ hCM d b 1 (M₁ + 2)
    obtain ⟨⟨hA1, hA2, hA3⟩, -⟩ := GlobalTheory.CompanionTheory.AdeleTop.adele_top F
    have := hA1
    have := hA2
    have := hA3
    have : IsTopologicalRing (AF F ⊗[F] E) :=
      (GlobalTheory.T.tensor_locally_compact_ring F E σ hCM (AF F)).1
    set G : GL (Fin (M₁ + 2)) (AF F ⊗[F] E) := bc (inclR (AF F)) g with hG
    have hΩ : IsCompact (actTup (AF F) G ⁻¹' (box b N 1 : Set (Fin 1 → Fin (M₁ + 2) → AF F ⊗[F] E))) := by
      have himg : actTup (AF F) G ⁻¹' (box b N 1 : Set (Fin 1 → Fin (M₁ + 2) → AF F ⊗[F] E)) =
          actTup (AF F) G⁻¹ '' box b N 1 := by
        ext Y
        constructor
        · intro hY
          refine ⟨_, hY, ?_⟩
          funext a
          simp [actTup, Matrix.mulVec_mulVec]
        · rintro ⟨Z, hZ, rfl⟩
          have : actTup (AF F) G (actTup (AF F) G⁻¹ Z) = Z := by
            funext a
            simp [actTup, Matrix.mulVec_mulVec]
          simpa [Set.mem_preimage, this] using hZ
      rw [himg]
      exact (hbc N 1 hN).image (IsoBox.continuous_actTup (AF F) G⁻¹)
    obtain ⟨C, hC⟩ := GlobalTheory.T.hyperbolic_finite_volume_integral_bound F E σ hCM M₁ J₁ hJ₁ (by omega)
      (GlobalTheory.CompanionTheory.SW.finVol_unitaryGroup F E σ hCM M₁ J₁ hJ₁) τ hτ μ' 𝓕' hH' hF' _ hΩ
    refine ⟨C, fun r hr => ?_⟩
    have hfun : (fun Y : Fin 1 → Fin (M₁ + 2) → AF F ⊗[F] E =>
          Set.indicator (box b N r) (fun _ => (1 : ℝ≥0∞)) (actTup (AF F) G Y)) =
        fun Y => (Set.indicator (actTup (AF F) G ⁻¹' box b N 1) (fun _ => (1 : ℝ≥0∞)))
          (((τ (Multiplicative.ofAdd (-Real.log r)) : (AF F ⊗[F] E)ˣ) : AF F ⊗[F] E) • Y) := by
      funext Y
      have hmem : actTup (AF F) G Y ∈ (box b N r : Set (Fin 1 → Fin (M₁ + 2) → AF F ⊗[F] E)) ↔
          ((τ (Multiplicative.ofAdd (-Real.log r)) : (AF F ⊗[F] E)ˣ) : AF F ⊗[F] E) • Y ∈
            actTup (AF F) G ⁻¹' (box b N 1 : Set (Fin 1 → Fin (M₁ + 2) → AF F ⊗[F] E)) := by
        have h := hsc τ hτ N r (-Real.log r) (actTup (AF F) G Y)
        have h1 : Real.exp (-Real.log r) * r = 1 := by
          rw [Real.exp_neg, Real.exp_log hr]
          exact inv_mul_cancel₀ hr.ne'
        rw [h1] at h
        rw [Set.mem_preimage, IsoBox.actTup_smul]
        exact h.symm
      by_cases hY : actTup (AF F) G Y ∈ (box b N r : Set (Fin 1 → Fin (M₁ + 2) → AF F ⊗[F] E))
      · rw [Set.indicator_of_mem hY, Set.indicator_of_mem (hmem.1 hY)]
      · rw [Set.indicator_of_notMem hY, Set.indicator_of_notMem (fun h => hY (hmem.2 h))]
    have hset := IsoBox.isotropic_preimage σ J g
    rw [← hg] at hset
    rw [hT 1, hset, hfun]
    simpa using hC r hr
  · refine ⟨0, fun r _ => ?_⟩
    have hempty : {X : Fin 1 → Fin M → E | X ≠ 0 ∧ gramE σ J X = 0} = ∅ := by
      ext X
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hX hgr
      apply hiso
      refine ⟨X 0, fun h0 => hX ?_, congrFun (congrFun hgr 0) 0⟩
      funext a
      rw [Subsingleton.elim a 0, h0]
      rfl
    simp [cntI, hempty]
end GlobalTheory.CompanionTheory.SW
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
set_option maxHeartbeats 1000000
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → 3 ≤ M → ∀ (μ : Measure (HA (AF F) σ J)) (𝓕 : Set (HA (AF F) σ J)), IsHaarH F E σ M J μ → IsFDH F E σ M J μ 𝓕 → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E) (N : ℕ), 0 < N → ∃ C : ℝ, ∀ r : ℝ, 0 < r → cntI σ J μ 𝓕 {X : Fin 1 → Fin M → E | X ≠ 0 ∧ gramE σ J X = 0} (Set.indicator (box b N r) (fun _ => (1 : ℝ≥0∞))) ≤ ENNReal.ofReal (C * r ^ (2 * Module.finrank ℚ F * (M - 1))) := by
  first | exact @GlobalTheory.CompanionTheory.SW.mean_isotropic_box | exact GlobalTheory.CompanionTheory.SW.mean_isotropic_box | (intros; apply GlobalTheory.CompanionTheory.SW.mean_isotropic_box <;> assumption)
