-- Prove2me | solution 1 for conformal_weak_eigenfunctions
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:25:20.303206+00:00
-- url     : https://prove2.me/submissions/e149d31f-4827-4de0-ab90-c8e60d066c4b

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_e8.hex_07.Thm_minmax_upper
public import Theorems.hex_95.hex_6e.Thm_greenOp_isCompactOperator
public import Theorems.hex_5c.hex_a2.Thm_eigvec_diskWeak
public import Theorems.hex_a4.hex_e6.Thm_diskWeak_to_weak
public import Theorems.hex_0e.hex_c1.Thm_greenOp_eig_ae
public import Theorems.hex_a1.hex_77.Thm_ae_pullback
public import Theorems.hex_ae.hex_ef.Thm_DiskNice_continuousOn
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_90.hex_55.Thm_conf_setup
public import Theorems.hex_ff.hex_7a.Thm_deriv_ne_zero_of_injOn
public import Theorems.hex_bf.hex_56.Thm_dirichletEigenvalue_le_weighted
public import Theorems.hex_45.hex_8b.Thm_exists_eigen_family
public import Theorems.hex_71.hex_38.Thm_greenOp_symm
public import Theorems.hex_35.hex_4a.Thm_minmax_lower
public import Theorems.hex_92.hex_f4.Thm_minmax_weighted_le


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
variable {R0 : ℝ} {G : ℂ → ℂ}
theorem _root_.solution (hR0 : 1 < R0) (hG : DifferentiableOn ℂ G (ball 0 R0))
    (hinj : InjOn G (ball 0 R0)) {k : ℝ} (hk : 0 < k) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, 1 ≤ j ∧ dirichletEigenvalue (G '' ball 0 1) j = ENNReal.ofReal (k ^ 2)) :
    ∃ u : Fin J.card → ℂ → ℝ, (∀ i, MemLp (u i) 2 (volume.restrict (G '' ball 0 1))) ∧
      (∀ i, WeakDirichletHelmholtz G 1 k (u i)) ∧
      ∀ c : Fin J.card → ℝ,
        (fun z => ∑ i, c i * u i z) =ᵐ[volume.restrict (G '' ball 0 1)] 0 → c = 0 := by
  classical
  have hD1 : ball (0 : ℂ) 1 ⊆ ball 0 R0 := ball_subset_ball hR0.le
  have hcl1 : closedBall (0 : ℂ) 1 ⊆ ball 0 R0 := closedBall_subset_ball hR0
  set a : ℂ → ℝ := fun η => ‖deriv G η‖ with ha
  have hne : ∀ η ∈ ball (0 : ℂ) R0, deriv G η ≠ 0 := fun η hη =>
    deriv_ne_zero_of_injOn isOpen_ball hG hinj hη
  have hG'd : DifferentiableOn ℂ (deriv G) (ball 0 R0) := hG.deriv isOpen_ball
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (hG'd.continuousOn.mono hcl1)
  have hw : WeightOK a A :=
    ⟨(measurable_deriv G).norm, fun η hη => by simpa [a] using hA η (ball_subset_closedBall hη),
      fun η hη => norm_pos_iff.2 (hne η (hD1 hη)),
      ((contDiff_norm_sq ℝ).comp_contDiffOn
        ((hG'd.contDiffOn isOpen_ball (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).restrict_scalars ℝ)).mono
        hD1⟩
  obtain ⟨m, e, μ, -, horth, heig, hmax, hstop⟩ :=
    exists_eigen_family (greenOp_isCompactOperator hw.meas hw.bound)
      (greenOp_symm hw.meas hw.bound) (J.sup id)
  -- the eigenvalues
  have key : ∀ j ∈ J, j ≤ m ∧ μ (j - 1) * k ^ 2 = 1 := by
    intro j hj
    obtain ⟨hj1, hlam⟩ := hJ j hj
    have hjn : j ≤ J.sup id := Finset.le_sup (f := id) hj
    have hle1 := minmax_weighted_le hR0 hG hinj j
    have hle2 := dirichletEigenvalue_le_weighted hR0 hG hinj j
    rw [hlam] at hle1 hle2
    have hfin : minmax (testFunctions (ball 0 1)) (wRayleigh (fun η => a η ^ 2)) j < ⊤ :=
      lt_of_le_of_lt hle1 ENNReal.ofReal_lt_top
    obtain ⟨hjm, hlow⟩ := minmax_lower hw (fun i hi => (heig i hi).2) hmax hstop hj1 hjn hfin
    have hup := minmax_upper hw horth heig hmax hj1 hjm
    have hμ := (heig (j - 1) (by omega)).2
    have h1 : ENNReal.ofReal (1 / μ (j - 1)) = ENNReal.ofReal (k ^ 2) :=
      le_antisymm (hlow.trans hle1) (hle2.trans hup)
    rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (sq_nonneg k)] at h1
    refine ⟨hjm, ?_⟩
    rw [← h1]; field_simp
  -- indices
  set φ := J.orderEmbOfFin rfl
  set idx : Fin J.card → ℕ := fun i => φ i - 1
  have hφJ : ∀ i, φ i ∈ J := fun i => Finset.orderEmbOfFin_mem J rfl i
  have hidx : ∀ i, idx i < m ∧ μ (idx i) * k ^ 2 = 1 := fun i => by
    have h := key (φ i) (hφJ i)
    have h1 := (hJ (φ i) (hφJ i)).1
    exact ⟨by simp only [idx]; omega, h.2⟩
  have hidx_inj : ∀ i i', idx i = idx i' → i = i' := fun i i' h => by
    have h1 := (hJ (φ i) (hφJ i)).1
    have h2 := (hJ (φ i') (hφJ i')).1
    simp only [idx] at h
    exact φ.injective (by omega)
  obtain ⟨g, hΩ, hgd, hgmaps, hgG, hGg⟩ := conf_setup hR0 hG hinj
  set ũ : ℕ → ℂ → ℝ := fun l => greenPotD (fun η => a η * e l η)
  have hafm : ∀ l, StronglyMeasurable (fun η => a η * e l η) := fun l =>
    hw.meas.stronglyMeasurable.mul (Lp.stronglyMeasurable (e l))
  have haf : ∀ l, MemLp (fun η => a η * e l η) 2 (volume.restrict (ball (0 : ℂ) 1)) := fun l =>
    memLp_mul_weight hw.meas hw.bound (Lp.memLp (e l))
  refine ⟨fun i z => ũ (idx i) (g z), fun i => ?_, fun i => ?_, fun c hc => ?_⟩
  · -- square integrability
    have hfin : IsFiniteMeasure (volume.restrict (G '' ball 0 1)) := by
      refine isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top ?_ (measure_mono (image_mono
        (ball_subset_closedBall (x := (0 : ℂ)) (ε := 1)))))
      exact ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
        (hG.continuousOn.mono hcl1)).measure_lt_top.ne
    refine MemLp.of_bound ((stronglyMeasurable_greenPotD (hafm (idx i))).aestronglyMeasurable
      |>.comp_aemeasurable (hgd.continuousOn.aemeasurable hΩ.measurableSet))
      (√greenL2Const * √(∫ η in ball (0 : ℂ) 1, (a η * e (idx i) η) ^ 2)) ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    rw [Real.norm_eq_abs]
    exact abs_greenPotD_le (haf (idx i)) (mem_ball_zero_iff.1 (hgmaps hz)).le
  · -- weak equation
    exact diskWeak_to_weak hR0 hG hinj
      (eigvec_diskWeak hw (heig (idx i) (hidx i).1).1 (hidx i).2) hgG
  · -- linear independence
    have h1 := ae_pullback hΩ hgd (fun z hz => hgG z (hD1 hz)) hc
    have hsum0 : ∀ᵐ η ∂(volume.restrict (ball (0 : ℂ) 1)), ∑ i, c i * e (idx i) η = 0 := by
      have hall : ∀ᵐ η ∂(volume.restrict (ball (0 : ℂ) 1)), ∀ i, a η * ũ (idx i) η = μ (idx i) * e (idx i) η :=
        ae_all_iff.2 fun i => greenOp_eig_ae hw (heig (idx i) (hidx i).1).1
      filter_upwards [h1, hall, ae_restrict_mem measurableSet_ball] with η hη hall hηb
      simp only [hgG η (hD1 hηb)] at hη
      have e1 : a η * ∑ i, c i * ũ (idx i) η = 0 := by rw [hη, mul_zero]
      rw [Finset.mul_sum] at e1
      have e2 : ∑ i, a η * (c i * ũ (idx i) η) = ∑ i, c i * e (idx i) η * (1 / k ^ 2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have h := hall i
        have hμi : μ (idx i) = 1 / k ^ 2 := by
          field_simp; linarith [(hidx i).2]
        rw [mul_left_comm, h, hμi]; ring
      rw [e2, ← Finset.sum_mul] at e1
      have hk2 : (1 / k ^ 2 : ℝ) ≠ 0 := by positivity
      exact (mul_eq_zero.1 e1).resolve_right hk2
    funext i'
    have hint : ∀ i ∈ (Finset.univ : Finset (Fin J.card)),
        Integrable (fun x => e (idx i') x * (c i * e (idx i) x)) (volume.restrict (ball (0 : ℂ) 1)) := fun i _ =>
      (Lp.memLp (e (idx i'))).integrable_mul ((Lp.memLp (e (idx i))).const_mul (c i))
    have hcalc : c i' = ∑ i, c i * ⟪e (idx i'), e (idx i)⟫_ℝ := by
      have : ∀ i, c i * ⟪e (idx i'), e (idx i)⟫_ℝ = if i' = i then c i else 0 := fun i => by
        rw [horth _ (hidx i').1 _ (hidx i).1]
        by_cases h : i' = i
        · simp [h]
        · have : idx i' ≠ idx i := fun h' => h (hidx_inj _ _ h')
          simp [h, this]
      simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [hcalc]
    simp_rw [inner_Lp_eq]
    simp only [Pi.zero_apply]
    have e3 : ∑ i, c i * ∫ x, e (idx i') x * e (idx i) x ∂(volume.restrict (ball (0 : ℂ) 1)) =
        ∫ x, e (idx i') x * ∑ i, c i * e (idx i) x ∂(volume.restrict (ball (0 : ℂ) 1)) := by
      simp_rw [Finset.mul_sum]
      rw [integral_finset_sum _ hint]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_const_mul]; congr 1; funext x; ring
    rw [e3]
    have : (fun x => e (idx i') x * ∑ i, c i * e (idx i) x) =ᵐ[(volume.restrict (ball (0 : ℂ) 1))] 0 := by
      filter_upwards [hsum0] with x hx; simp [hx]
    rw [integral_congr_ae this]; simp
