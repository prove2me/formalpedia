-- Prove2me | solution 1 for GlobalTheory.PlaceFormPt.jet_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:44:53.604533+00:00
-- url     : https://prove2.me/submissions/229a35a5-2c1f-41b1-841d-009e7919c9a9

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_eb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UniversalStatement
import Definitions.hex_ce.hex_13.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniversalJetCoordinatesPullback
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_ff.hex_7b.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartDataPf
import Definitions.hex_a1.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupPointsOfIntegralChartSpec
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bf.hex_c4.Thm_GlobalTheory_ChartBaseChange_exists_pt_of_aug
import Theorems.hex_0f.hex_f0.Thm_GlobalTheory_ChartBaseChange_pt_eps_self
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_ab.hex_b7.Thm_GlobalTheory_UnivJetBaseChange_isUnivJ_iff
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_ea.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_Chart_ker_jetAug_pow
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_27.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_pt
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.PlaceFormPt
variable {V : Type} [CommRing V] [IsLocalRing V] {G : Over (Sp V)} [GrpObj G] {κ : Type}
namespace GlobalTheory.PlaceFormPt
theorem _root_.solution {z : GlobalTheory.PowGerm.JetPts G κ} (hz : GlobalTheory.PowGerm.IsUnivJ G κ z) (m : ℕ) {A : Type} [CommRing A]
    (ψ ψ' : Jet V κ m →+* A) (h : spMap ψ ≫ (z m).left = spMap ψ' ≫ (z m).left) : ψ = ψ' := by
  have hx := (GlobalTheory.UnivJetBaseChange.isUnivJ_iff z).1 hz
  obtain ⟨C⟩ := Chart.exists_chart G
  obtain ⟨k, hk, hqk⟩ := GlobalTheory.ChartBaseChange.exists_pt_of_aug C (Chart.jetAug V κ m)
    (fun r => ⟨algebraMap _ _ r, AlgHom.commutes _ r⟩) (Chart.ker_jetAug_pow _ m) _ (hx.2.1 m)
  have hqk' : ∀ a, Chart.jetAug V κ m (k a) = Chart.eps C a := fun a => AlgHom.congr_fun hqk a
  set I := RingHom.ker (Chart.eps C) with hI
  let aug : (Γ(G.left, C.U) ⧸ I ^ (m + 1)) →ₐ[V] V :=
    Ideal.Quotient.liftₐ _ (Chart.eps C) fun a ha => Ideal.pow_le_self (Nat.succ_ne_zero m) ha
  have hker : RingHom.ker aug ^ (m + 1) = ⊥ := by
    have hle : RingHom.ker aug ≤ I.map (Ideal.Quotient.mk (I ^ (m + 1))) := by
      intro x hx
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact Ideal.mem_map_of_mem _ hx
    rw [← le_bot_iff, ← Ideal.map_quotient_self (I ^ (m + 1)), Ideal.map_pow]
    exact Ideal.pow_right_mono hle _
  obtain ⟨ψ₀, ⟨ha, hψ₀⟩, -⟩ := hx.2.2 _ aug m hker (Chart.pt C (Ideal.Quotient.mkₐ V _)) (by
    rw [Chart.spMap_pt]
    exact GlobalTheory.ChartBaseChange.pt_eps_self C)
  let kb : (Γ(G.left, C.U) ⧸ I ^ (m + 1)) →ₐ[V] Chart.JetR V κ m :=
    Ideal.Quotient.liftₐ _ k fun a ha => by
      have h1 : I ≤ (RingHom.ker (Chart.jetAug V κ m)).comap k := fun b hb => (hqk' b).trans hb
      have h2 := Ideal.le_comap_pow _ (m + 1) (Ideal.pow_right_mono h1 (m + 1) ha)
      rw [Chart.ker_jetAug_pow] at h2
      exact h2
  have hkb : (Chart.jetAug V κ m).comp kb = aug := Ideal.Quotient.algHom_ext _ (AlgHom.ext hqk')
  have e : kb.comp ψ₀ = AlgHom.id V _ := by
    refine (hx.2.2 _ (Chart.jetAug V κ m) m (Chart.ker_jetAug_pow _ m) _ (hx.2.1 m)).unique ⟨?_, ?_⟩ ⟨rfl, ?_⟩
    · rw [← AlgHom.comp_assoc, hkb, ha]
    · rw [← Chart.spMap_comp, Category.assoc, ← hψ₀, Chart.spMap_pt]
      exact hk
    · apply Over.OverMorphism.ext
      show _ = Spec.map (𝟙 _) ≫ _
      rw [Spec.map_id, Category.id_comp]
  have hl : (z m).left = Spec.map (CommRingCat.ofHom k.toRingHom) ≫ C.hU.fromSpec := congrArg (fun q => q.left) hk
  have h1 : Spec.map (CommRingCat.ofHom (ψ.comp k.toRingHom)) = Spec.map (CommRingCat.ofHom (ψ'.comp k.toRingHom)) := by
    have e1 : ∀ χ : Jet V κ m →+* A, spMap χ ≫ (z m).left =
        Spec.map (CommRingCat.ofHom (χ.comp k.toRingHom)) ≫ C.hU.fromSpec := fun χ =>
      (congrArg (spMap χ ≫ ·) hl).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ C.hU.fromSpec) (Spec.map_comp _ _).symm))
    rw [← cancel_mono C.hU.fromSpec, ← e1, ← e1, h]
  have h2 := congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
  refine RingHom.ext fun b => ?_
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (ψ₀ b)
  have : k p = b := (congrArg kb hp).trans (AlgHom.congr_fun e b)
  rw [← this]
  exact RingHom.congr_fun h2 p
end GlobalTheory.PlaceFormPt
