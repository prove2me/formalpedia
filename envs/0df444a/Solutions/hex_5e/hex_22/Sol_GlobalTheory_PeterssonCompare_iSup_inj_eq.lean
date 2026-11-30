-- Prove2me | solution 1 for GlobalTheory.PeterssonCompare.iSup_inj_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:30:25.080438+00:00
-- url     : https://prove2.me/submissions/d256a959-c695-4d07-94c9-e63b05713061

import Mathlib
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_c3.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthonormalFlagTranslateHolds
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_59.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MajLactRmul
import Definitions.hex_a0.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_UnitaryHaarVolume
import Definitions.hex_aa.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProbabilityMeasureAutQuotientNormalized
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PeterssonCompare
open MeasureTheory NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHaarVolume
open scoped ENNReal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G] {μ : Measure G} [μ.IsMulLeftInvariant]
  {Λ : Subgroup G} [Countable Λ] {𝓕 : Set G}
open scoped Pointwise
namespace GlobalTheory.PeterssonCompare
theorem _root_.solution (h𝓕 : IsFundamentalDomain Λ 𝓕 μ) {Φ : G → ℝ≥0∞} (hΦ : ∀ (s : Λ) g, Φ (s • g) = Φ g) :
    ⨆ (D : Set G) (_ : MeasurableSet D) (_ : ∀ s : Λ, ∀ g ∈ D, s • g ∈ D → s = 1), ∫⁻ g in D, Φ g ∂μ =
      ∫⁻ g in 𝓕, Φ g ∂μ := by
  apply le_antisymm
  · refine iSup_le fun D => iSup_le fun hD => iSup_le fun hi => ?_
    rw [h𝓕.setLIntegral_eq_tsum' Φ D]
    simp only [hΦ]
    rw [← lintegral_iUnion₀ (fun s => ((hD.const_smul s).nullMeasurableSet).inter h𝓕.nullMeasurableSet)]
    · exact lintegral_mono_set (Set.iUnion_subset fun _ => Set.inter_subset_right)
    · intro s t hst
      refine Disjoint.aedisjoint (Set.disjoint_left.2 ?_)
      rintro _ ⟨⟨g, hg, rfl⟩, -⟩ ⟨ht, -⟩
      rw [Set.mem_smul_set_iff_inv_smul_mem, ← mul_smul] at ht
      exact hst (inv_mul_eq_one.1 (hi _ g hg ht)).symm
  · set A := toMeasurable μ 𝓕
    have hA : MeasurableSet A := measurableSet_toMeasurable _ _
    have hAe : A =ᵐ[μ] 𝓕 := h𝓕.nullMeasurableSet.toMeasurable_ae_eq
    set B : Set G := ⋃ s : {s : Λ // s ≠ 1}, s.1 • A
    have hB : MeasurableSet B := MeasurableSet.iUnion fun s => hA.const_smul _
    have h0 : μ (A ∩ B) = 0 := by
      rw [Set.inter_iUnion]
      refine measure_iUnion_null fun s => ?_
      have h1 : AEDisjoint μ ((1 : Λ) • 𝓕) (s.1 • 𝓕) := h𝓕.aedisjoint s.2.symm
      rw [one_smul] at h1
      exact (measure_congr (hAe.inter ((smul_set_ae_eq s.1).2 hAe))).trans h1
    have hD : (A \ B : Set G) =ᵐ[μ] 𝓕 := (diff_ae_eq_self.2 h0).trans hAe
    refine le_iSup_of_le (A \ B) (le_iSup_of_le (hA.diff hB) (le_iSup_of_le ?_ (setLIntegral_congr hD).ge))
    intro s g hg hs
    by_contra hne
    exact hs.2 (Set.mem_iUnion.2 ⟨⟨s, hne⟩, Set.smul_mem_smul_set hg.1⟩)
end GlobalTheory.PeterssonCompare
