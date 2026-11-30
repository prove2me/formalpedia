-- Prove2me | solution 1 for dirichletEigenvalue_le_of_biholomorphic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:20:17.649921+00:00
-- url     : https://prove2.me/submissions/ac7b46ba-06ff-4844-9459-26727be08fed

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_02.hex_2a.Thm_dirichletEnergy_pullback_le
public import Theorems.hex_d3.hex_06.Thm_l2NormSq_le_pullback

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Complex
theorem _root_.solution {Ω Ω' : Set ℂ} (hΩ : IsOpen Ω)
    {Φ Ψ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ Ω) (hinj : InjOn Φ Ω) (hΦΩ : Φ '' Ω = Ω')
    (hΨ : ContinuousOn Ψ Ω') (hΨmaps : MapsTo Ψ Ω' Ω) (hΦΨ : ∀ w ∈ Ω', Φ (Ψ w) = w)
    {M : ℝ} (hM0 : 0 < M) (hM : ∀ z ∈ Ω, ‖deriv Φ z‖ ^ 2 ≤ M) (j : ℕ) :
    dirichletEigenvalue Ω j ≤ ENNReal.ofReal M * dirichletEigenvalue Ω' j := by
  classical
  -- the pullback map
  let T : (ℂ → ℝ) →ₗ[ℝ] (ℂ → ℝ) :=
    { toFun := fun u => Ω.indicator (fun z => u (Φ z))
      map_add' := fun u v => by
        simp only [Pi.add_apply]
        exact Set.indicator_add Ω _ _
      map_smul' := fun c u => by
        simp only [Pi.smul_apply, RingHom.id_apply]
        exact Set.indicator_const_smul Ω c _ }
  have hT : ∀ u z, T u z = Ω.indicator (fun z => u (Φ z)) z := fun _ _ => rfl
  have hΨΦ : ∀ z ∈ Ω, Ψ (Φ z) = z := fun z hz =>
    hinj (hΨmaps (hΦΩ ▸ mem_image_of_mem Φ hz)) hz (hΦΨ _ (hΦΩ ▸ mem_image_of_mem Φ hz))
  -- smoothness of `Φ`
  have hΦsmooth : ∀ z ∈ Ω, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ z := fun z hz =>
    ((hΦ.contDiffOn hΩ (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).contDiffAt (hΩ.mem_nhds hz)).restrict_scalars ℝ
  -- pullbacks of test functions are test functions
  have hTtest : ∀ u ∈ testFunctions Ω', T u ∈ testFunctions Ω ∧
      (∀ z, z ∉ Ψ '' tsupport u → T u =ᶠ[𝓝 z] 0) := by
    intro u ⟨hu, hus, husub⟩
    set K := tsupport u with hK
    have hKc : IsCompact K := hus
    have hK'c : IsCompact (Ψ '' K) := hKc.image_of_continuousOn (hΨ.mono husub)
    have hK'Ω : Ψ '' K ⊆ Ω := by rintro _ ⟨w, hw, rfl⟩; exact hΨmaps (husub hw)
    have hsupp : ∀ z, T u z ≠ 0 → z ∈ Ψ '' K := by
      intro z hz
      rw [hT] at hz
      by_cases hzΩ : z ∈ Ω
      · rw [Set.indicator_of_mem hzΩ] at hz
        exact ⟨Φ z, subset_tsupport _ hz, hΨΦ z hzΩ⟩
      · rw [Set.indicator_of_notMem hzΩ] at hz; exact absurd rfl hz
    have hzero : ∀ z, z ∉ Ψ '' K → T u =ᶠ[𝓝 z] 0 := by
      intro z hz
      filter_upwards [hK'c.isClosed.isOpen_compl.mem_nhds hz] with y hy
      by_contra h
      exact hy (hsupp y h)
    refine ⟨⟨?_, HasCompactSupport.intro hK'c fun z hz => by_contra fun h => hz (hsupp z h),
      (closure_minimal (fun z hz => hsupp z hz) hK'c.isClosed).trans hK'Ω⟩, hzero⟩
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hzΩ : z ∈ Ω
    · have heq : (fun y => u (Φ y)) =ᶠ[𝓝 z] T u := by
        filter_upwards [hΩ.mem_nhds hzΩ] with y hy
        rw [hT, Set.indicator_of_mem hy]
      exact ((hu.contDiffAt).comp z (hΦsmooth z hzΩ)).congr_of_eventuallyEq heq.symm
    · have hz' : z ∉ Ψ '' K := fun h => hzΩ (hK'Ω h)
      exact contDiffAt_const.congr_of_eventuallyEq (hzero z hz')
  -- `T` is injective on test functions
  have hTinj : ∀ u ∈ testFunctions Ω', T u = 0 → u = 0 := by
    intro u ⟨_, _, husub⟩ h0
    funext w
    by_cases hw : w ∈ Ω'
    · have := congrFun h0 (Ψ w)
      rw [hT, Set.indicator_of_mem (hΨmaps hw), hΦΨ w hw] at this
      exact this
    · exact image_eq_zero_of_notMem_tsupport (fun h => hw (husub h))
  have hM' : ENNReal.ofReal M ≠ 0 := by simpa using hM0
  -- Rayleigh quotient bound
  have hray : ∀ u ∈ testFunctions Ω', rayleigh (T u) ≤ ENNReal.ofReal M * rayleigh u := by
    intro u hu
    have hE : dirichletEnergy (T u) ≤ dirichletEnergy u :=
      dirichletEnergy_pullback_le hΩ hΦ hinj hu.1 fun z hz => (hTtest u hu).2 z
        (by rintro ⟨w, hw, rfl⟩; exact hz (hΨmaps (hu.2.2 hw)))
    have hL : l2NormSq u ≤ ENNReal.ofReal M * l2NormSq (T u) :=
      l2NormSq_le_pullback hΩ hΦ hinj hM (hΦΩ ▸ hu.2.2)
    unfold rayleigh
    calc dirichletEnergy (T u) / l2NormSq (T u) ≤ dirichletEnergy u / l2NormSq (T u) :=
          ENNReal.div_le_div_right hE _
      _ ≤ ENNReal.ofReal M * (dirichletEnergy u / l2NormSq u) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_left_comm]
          gcongr
          calc (l2NormSq (T u))⁻¹
              = ENNReal.ofReal M * (ENNReal.ofReal M * l2NormSq (T u))⁻¹ := by
                rw [ENNReal.mul_inv (Or.inl hM') (Or.inl ENNReal.ofReal_ne_top), ← mul_assoc,
                  ENNReal.mul_inv_cancel hM' ENNReal.ofReal_ne_top, one_mul]
            _ ≤ ENNReal.ofReal M * (l2NormSq u)⁻¹ := by
                gcongr
  -- min–max comparison
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hM') (Or.inl ENNReal.ofReal_ne_top)]
  conv_rhs => unfold dirichletEigenvalue
  refine le_iInf fun V => le_iInf fun hV => le_iInf fun hj => ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inl hM') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  have hinjV : Function.Injective (T.domRestrict V) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (hTinj x (hV x.2) (by simpa using hx))
  set W := LinearMap.range (T.domRestrict V) with hW
  have hWdim : Module.finrank ℝ W = j := by
    rw [hW, LinearMap.finrank_range_of_inj hinjV, hj]
  have hWle : W ≤ testFunctions Ω := by
    rintro _ ⟨x, rfl⟩
    exact (hTtest x (hV x.2)).1
  calc dirichletEigenvalue Ω j ≤ ⨆ (v : ℂ → ℝ) (_ : v ∈ W) (_ : v ≠ 0), rayleigh v := by
        unfold dirichletEigenvalue
        exact iInf_le_of_le W (iInf_le_of_le hWle (iInf_le_of_le hWdim le_rfl))
    _ ≤ _ := by
        refine iSup_le fun v => iSup_le fun hv => iSup_le fun hv0 => ?_
        obtain ⟨x, rfl⟩ := hv
        have hx0 : (x : ℂ → ℝ) ≠ 0 := by
          rintro h
          apply hv0
          simp [h]
        calc rayleigh (T.domRestrict V x) ≤ ENNReal.ofReal M * rayleigh x := hray x (hV x.2)
          _ ≤ _ := by
            gcongr
            exact le_iSup_of_le (x : ℂ → ℝ) (le_iSup_of_le x.2 (le_iSup_of_le hx0 le_rfl))
