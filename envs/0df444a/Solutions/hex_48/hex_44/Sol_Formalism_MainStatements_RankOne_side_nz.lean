-- Prove2me | solution 1 for Formalism.MainStatements.RankOne.side_nz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:33:16.110616+00:00
-- url     : https://prove2.me/submissions/c82ac8d0-e37a-4999-8843-5eb57ba5cf84

import Definitions.hex_23.hex_46.Def_CompanionTheory_AutomorphicTheory_RankOneEstimates_DecSender
import Definitions.hex_ad.hex_3c.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_BeBessel
import Definitions.hex_e9.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MultiplicityDescent_JScaleMoveB
import Definitions.hex_35.hex_e8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_NonzeroKFinite
import Definitions.hex_3f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCellConvergence_GrowthSide
import Definitions.hex_4a.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselNeZeroOfCyclicOrbit
import Definitions.hex_25.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousMulMt
import Definitions.hex_17.hex_4c.Def_CompanionTheory_AutomorphicTheory_RankOneTori_NzTranslate
import Theorems.hex_97.hex_2d.Thm_Formalism_MainStatements_RankOne_nz_translate
import Theorems.hex_06.hex_3b.Thm_CompanionTheory_D_gk_admitted_k_finite_smooth
import Theorems.hex_71.hex_7d.Thm_CompanionTheory_FamilyDerivativeExpansion_DecS_decay_infinite_range
import Theorems.hex_1d.hex_e2.Thm_CompanionTheory_FamilyDerivativeExpansion_DecS_decay_low_range
import Theorems.hex_ae.hex_c5.Thm_Formalism_FourierDecayAlt_P_B5_haar_sigmaFinite
import Theorems.hex_ea.hex_ee.Thm_Formalism_FourierDecayAlt_P_B6_haar_sigmaFinite
import Theorems.hex_c7.hex_aa.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_left
import Theorems.hex_a9.hex_1b.Thm_Formalism_FourierDecayAlt_P_DDSmoothness_smooth_smul
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_87.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_smooth_smul
import Theorems.hex_b3.hex_dc.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_R1_haar_sigmaFinite
import Theorems.hex_02.hex_72.Thm_Formalism_FourierDecayAlt_P_TranslationBesselVanishing_smooth_smul
import Theorems.hex_3e.hex_9f.Thm_Formalism_FourierDecayAlt_P_TranslationBesselVanishing_smooth_translate
import Theorems.hex_ba.hex_b2.Thm_Formalism_FourierDecayAlt_P_growth_spherical_bound
import Theorems.hex_46.hex_7e.Thm_Formalism_FourierDecayAlt_P_unitary_group_haar_exists
import Theorems.hex_a0.hex_7a.Thm_Formalism_L2_SG_Pf_Choice_isHaarOn_muS
import Theorems.hex_9d.hex_4d.Thm_Formalism_L2_SG_Pf_QuotMeasExists_quotMeasExists
import Theorems.hex_dc.hex_3b.Thm_Formalism_MainNotions_BridgeCSB_haarLieN
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_d1.hex_51.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_smooth_smul
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_da.hex_75.Thm_PI_WBL_S5_G_beBessel_of
import Theorems.hex_1c.hex_93.Thm_PI_WBL_S5_beBessel_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open scoped ENNReal InnerProductSpace
noncomputable section
open Formalism Formalism.MainStatements Formalism.MainStatements.RankOne
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)}
namespace Formalism.MainStatements.RankOne
theorem _root_.solution (hKD : Pv.AmpDD.KDense) {h : ℝ} (hlam : IsHCParam lam) (hσ : PI.UpqRep.IsDSHpk k r ε lam σ)
    (hg : Formalism.QuantumDeterminants.GapAtLeast ε lam h) (hO : ThreeDimData.GapOK k r h) {w0 : H} (hw0 : PI.UpqRep.IsLowUnitH k r ε lam σ w0)
    {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp] [FiniteDimensional ℂ Wp]
    {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hT : 0 < Tz k r z) {c : ℂ} (hc : c ≠ 0) {u : Fin k → ℝ}
    {π : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (Wp →L[ℂ] Wp)} (hπ : IsHCTypeW k r z u π) {μW : Measure (Mt k r)} (hW : IsHaarOn (UWset k r z) μW)
    (hW1 : μW Set.univ = 1) {κ : ℝ≥0∞} (h0 : κ ≠ 0) (h1 : κ ≠ ⊤) {l : H → Wp}
    (hl : ∀ w ∈ PI.UpqRep.smoothVecs (k := k) (r := r) σ, ∀ v ∈ PI.UpqRep.smoothVecs (k := k) (r := r) σ,
      ThreeDimData.be z c π σ μW (haarLie (Nset k r) κ) w v = (innerSL ℂ (l v)).smulRight (l w))
    {v : H} (hv : PI.UpqRep.IsKFinHpk (k := k) (r := r) σ v) (hlv : l v ≠ 0) {t : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (ht : t ∈ UH (Hpk k r)) :
    ∃ y : H, PI.UpqRep.IsKFinHpk (k := k) (r := r) σ y ∧ l (σ t y) ≠ 0 ∧ ∀ a : ℂ, l (a • σ t y) = a • l (σ t y) := by
  obtain ⟨μG, hμG⟩ := unitary_group_haar_exists k r
  have hGsk : IsHaarOn (UH (Hpk k r)) μG := ⟨B5.haar_sigmaFinite hμG, hμG.ne_zero, hμG.conc, hμG.left⟩
  have hS := Formalism.L2.SG.Pf.Choice.isHaarOn_muS hz hT hW hW1 h0 h1
  obtain ⟨νq, hq⟩ := Formalism.L2.SG.Pf.QuotMeasExists.quotMeasExists k r z hz hT μG _ hGsk hS
  have hN : IsHaarOn (Nset k r) (haarLie (Nset k r) κ) := Formalism.MainNotions.BridgeCSB.haarLieN k r κ h0 h1
  have hB := PI.WBL.S5.G.beBessel_of growth_spherical_bound
    ⟨CompanionTheory.FamilyDerivativeExpansion.DecS.decay_low_range, CompanionTheory.FamilyDerivativeExpansion.DecS.decay_infinite_range, CompanionTheory.D.gk.admitted.k_finite_smooth, trivial⟩
    k r ε lam h H σ w0 Wp z c u π μW _ μG νq ⟨hlam, hσ, hg, hO, hw0, hz, hT, hc, hπ, hW, hN, hGsk, hq⟩ v (Or.inr hv) (l v)
  have hvs := CompanionTheory.D.gk.admitted.k_finite_smooth k r ε lam H σ hlam hσ v hv
  have hn : ⟪l v, l v⟫_ℂ ≠ 0 := inner_self_ne_zero.2 hlv
  have he : ∀ x ∈ PI.UpqRep.smoothVecs (k := k) (r := r) σ,
      ThreeDimData.be z c π σ μW (haarLie (Nset k r) κ) x v (l v) = ⟪l v, l v⟫_ℂ • l x := fun x hx => by
    rw [hl x hx v hvs]; rfl
  obtain ⟨y, hy, hne⟩ := nz_translate hKD hlam hσ hB ht hvs (by
    show ThreeDimData.be z c π σ μW (haarLie (Nset k r) κ) v v (l v) ≠ 0
    rw [he v hvs]; exact smul_ne_zero hn hlv)
  have hys := TranslationBesselVanishing.smooth_translate hσ (CompanionTheory.D.gk.admitted.k_finite_smooth k r ε lam H σ hlam hσ y hy) ht
  refine ⟨y, hy, fun h0 => hne ?_, fun a => ?_⟩
  · show ThreeDimData.be z c π σ μW (haarLie (Nset k r) κ) _ v (l v) = 0
    rw [he _ hys, h0, smul_zero]
  · have h2 : ThreeDimData.be z c π σ μW (haarLie (Nset k r) κ) (a • σ t y) v (l v) =
        a • ThreeDimData.be z c π σ μW (haarLie (Nset k r) κ) (σ t y) v (l v) := hB.2.1 a _ hys
    rw [he _ hys, he _ (DDSmoothness.smooth_smul a hys), smul_comm] at h2
    exact smul_right_injective _ hn h2
end Formalism.MainStatements.RankOne
