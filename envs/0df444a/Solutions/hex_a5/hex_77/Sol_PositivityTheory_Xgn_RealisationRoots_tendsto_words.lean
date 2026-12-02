-- Prove2me | solution 1 for PositivityTheory.Xgn.RealisationRoots.tendsto_words
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:11:38.871979+00:00
-- url     : https://prove2.me/submissions/34b85750-9eb0-41a3-a91f-327d4401395d

import Mathlib
import Definitions.hex_30.hex_8a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NumberField
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_c2.hex_7c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_PointsIntegralSmallLimit
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_4a.hex_60.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_RootOfRealisationTelescoping
import Theorems.hex_74.hex_e5.Thm_PositivityTheory_Xgn_RealisationRoots_add_update
import Theorems.hex_f3.hex_22.Thm_PositivityTheory_Xgn_RealisationRoots_triv_update
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Flat
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.RealisationRoots
open ReciprocityTheory.AnForm.M
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P J : Ideal (MRing ι)}
namespace PositivityTheory.Xgn.RealisationRoots
theorem _root_.solution (hE : ResExistsStatement) {e : ℕ} (R : AnLogRes P J e) (hP : IsArithVar P (e + 1))
    {σ ρ : Type} {t₀ : ℝ} (ht₀ : 0 < t₀) (ℓ : σ → ℝ → HermLine ι) (x : ℝ → ρ → HermLine ι) (G : ℝ → HermLine ι)
    (hℓ : ∀ a t, 0 < t → t ≤ t₀ → IsSmoothHerm (ℓ a t)) (hx : ∀ t r, IsSmoothHerm (x t r))
    (hG : ∀ t, IsSmoothHerm (G t)) (h0 : ∀ t, (G t).a = 0)
    (hrel : ∀ r, ∃ a, (∃ b, ∀ t, 0 < t → t ≤ t₀ → ∀ z ∈ mcPts P, (x t r).h z * (ℓ a t).h z = (ℓ b t).h z) ∨
      ∀ t, 0 < t → t ≤ t₀ → ∀ z ∈ mcPts P, (x t r).h z * (ℓ a t).h z = 1)
    (hw : ∀ w : Fin e → σ, Tendsto (fun t => ptsIntegral P (pot fun j => ℓ (w j) t)
      (fun z => Real.log ((G t).h z))) (𝓝[>] 0) (𝓝 0))
    (s : Finset (Fin e)) : ∀ L : ℝ → Fin e → HermLine ι, (∀ j ∈ s, ∃ r, ∀ t, L t j = x t r) →
      (∀ j ∉ s, ∃ a, ∀ t, L t j = ℓ a t) →
      Tendsto (fun t => ptsIntegral P (pot (L t)) (fun z => Real.log ((G t).h z))) (𝓝[>] 0) (𝓝 0) := by
  induction s using Finset.induction_on with
  | empty =>
    intro L _ h2
    choose w hw' using fun j => h2 j (Finset.notMem_empty j)
    have : L = fun t j => ℓ (w j) t := funext fun t => funext fun j => hw' j t
    subst this
    exact hw w
  | insert j s hj ih =>
    intro L h1 h2
    obtain ⟨r, hr⟩ := h1 j (Finset.mem_insert_self j s)
    have hup : ∀ a, Tendsto (fun t => ptsIntegral P (pot (Function.update (L t) j (ℓ a t)))
        (fun z => Real.log ((G t).h z))) (𝓝[>] 0) (𝓝 0) := by
      intro a
      refine ih (fun t => Function.update (L t) j (ℓ a t)) (fun i hi => ?_) fun i hi => ?_
      · have hij : i ≠ j := fun h => hj (h ▸ hi)
        simp only [Function.update_of_ne hij]
        exact h1 i (Finset.mem_insert_of_mem hi)
      · by_cases hij : i = j
        · subst hij
          exact ⟨a, fun t => Function.update_self _ _ _⟩
        · simp only [Function.update_of_ne hij]
          exact h2 i fun h => (Finset.mem_insert.1 h).elim hij hi
    have hLs : ∀ t, 0 < t → t ≤ t₀ → ∀ i, IsSmoothHerm (L t i) := by
      intro t a b i
      by_cases hi : i ∈ insert j s
      · obtain ⟨r, hr⟩ := h1 i hi
        rw [hr]
        exact hx t r
      · obtain ⟨c, hc⟩ := h2 i hi
        rw [hc]
        exact hℓ c t a b
    have hself : ∀ t, Function.update (L t) j (x t r) = L t := fun t => by
      rw [← hr t, Function.update_eq_self]
    obtain ⟨a, ⟨b, hb⟩ | hb⟩ := hrel r
    · have h3 := (hup b).sub (hup a)
      rw [sub_zero] at h3
      refine h3.congr' ?_
      filter_upwards [Ioc_mem_nhdsGT ht₀] with t ht
      rw [add_update hE R hP (hLs t ht.1 ht.2) j (hx t r) (hℓ a t ht.1 ht.2) (hℓ b t ht.1 ht.2) (hG t) (h0 t)
        (hb t ht.1 ht.2), hself, add_sub_cancel_right]
    · have h3 := (hup a).neg
      rw [neg_zero] at h3
      refine h3.congr' ?_
      filter_upwards [Ioc_mem_nhdsGT ht₀] with t ht
      have h4 := add_update hE R hP (hLs t ht.1 ht.2) j (C := GlobalTheory.CompanionTheory.Ar.Top.trivLine ι) (hx t r)
        (hℓ a t ht.1 ht.2) contDiffOn_const (hG t) (h0 t) (hb t ht.1 ht.2)
      rw [triv_update hE R hP (hLs t ht.1 ht.2) j (hG t) (h0 t), hself] at h4
      linarith
end PositivityTheory.Xgn.RealisationRoots
