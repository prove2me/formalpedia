-- Prove2me | solution 1 for DirichletBridge.inclusion_dense
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:01:11.495485+00:00
-- url     : https://prove2.me/submissions/ac94b2f8-e086-4c12-84b2-78a0ee74325f

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_45.hex_ac.Thm_DirichletBridge_inner_domainL2
public import Theorems.hex_dc.hex_d7.Thm_DirichletBridge_inclusion_coreToH01_coeFn

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
open DirichletBridge
open MeasureTheory Set Topology
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hΩ : IsOpen Ω) : DenseRange (inclusion Ω) := by
  have hperp : (inclusion Ω).rangeᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro f hf
    apply (Lp.eq_zero_iff_ae_eq_zero).2
    let F : ℂ → ℝ := Ω.indicator (f : ℂ → ℝ)
    have hF : MemLp F 2 volume :=
      (memLp_indicator_iff_restrict hΩ.measurableSet).2 (Lp.memLp f)
    have htest : ∀ (g : ℂ → ℝ), ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
        tsupport g ⊆ Ω → ∫ z, g z • F z = 0 := by
      intro g hg hgc hgs
      let φ : SmoothCore Ω := ⟨g, hg, hgc, hgs⟩
      have horth : ⟪inclusion Ω (coreToH01 Ω φ), f⟫_ℝ = 0 :=
        ((inclusion Ω).range.mem_orthogonal f).1 hf
          (inclusion Ω (coreToH01 Ω φ)) ⟨coreToH01 Ω φ, rfl⟩
      rw [inner_domainL2] at horth
      have hind : (fun z => g z • F z) = Ω.indicator (fun z => g z * f z) := by
        funext z
        by_cases hz : z ∈ Ω <;> simp [F, hz, smul_eq_mul]
      rw [hind, integral_indicator hΩ.measurableSet]
      calc (∫ z, g z * f z ∂(volume.restrict Ω)) =
          ∫ z, inclusion Ω (coreToH01 Ω φ) z * f z ∂(volume.restrict Ω) := by
            apply integral_congr_ae
            filter_upwards [inclusion_coreToH01_coeFn Ω φ] with z hz
            rw [hz]
        _ = 0 := horth
    have hae : ∀ᵐ z ∂volume, z ∈ Ω → F z = 0 :=
      hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        ((hF.locallyIntegrable (by norm_num)).locallyIntegrableOn Ω) htest
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hΩ.measurableSet] with z hz hmem
    simpa [F, hmem] using hz hmem
  change Dense ((inclusion Ω).range : Set (DomainL2 Ω))
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    ← Submodule.orthogonal_orthogonal_eq_closure, hperp, Submodule.bot_orthogonal_eq_top]
end DirichletBridge
