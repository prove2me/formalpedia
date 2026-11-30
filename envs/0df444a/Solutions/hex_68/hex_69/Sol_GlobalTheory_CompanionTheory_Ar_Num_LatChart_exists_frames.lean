-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.LatChart.exists_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:52:23.586119+00:00
-- url     : https://prove2.me/submissions/0d246c3f-5d7a-4a04-9b15-29c83d290e5a

import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_2c.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsChartBundle
import Definitions.hex_52.hex_27.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ChartRingLocalizationMembershipStatement
import Definitions.hex_5f.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DedekindConstantsDegreeOne
import Theorems.hex_ab.hex_2f.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_exists_pow_mul_mem
import Theorems.hex_43.hex_d2.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_exists_cover
import Theorems.hex_42.hex_30.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_exists_pow_smul_sec
import Theorems.hex_0e.hex_28.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_mem_sec
import Theorems.hex_08.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_coord_mem
import Theorems.hex_f7.hex_5c.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_exists_coords
import Theorems.hex_cb.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_exists_cover
import Theorems.hex_7a.hex_3d.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_exists_pow_mul_mem
import Theorems.hex_f6.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_exists_pow_smul_sec
import Theorems.hex_9d.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_frame_mem
import Theorems.hex_a3.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_mem_sec
import Theorems.hex_02.hex_94.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_smul_mem_lat
import Theorems.hex_99.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_unitAt_of_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LatChart
open GlobalTheory.CompanionTheory.Ar.ChartTie (unitAt_of_mul smul_mem_lat coord_mem exists_coords frame_mem)
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E] {R : Subring Ω} {T : Set (Cpt ξ)}
namespace GlobalTheory.CompanionTheory.Ar.Num.LatChart
theorem _root_.solution (hgen : IsCptGen ξ) (hle : ∀ q ∈ T, R ≤ regAt ξ q)
    (hprime : ∀ P : Ideal R, P.IsPrime → ∃ q ∈ T, ∀ s : R, s ∉ P ↔ unitAt ξ q (s : Ω))
    (hfrac : ∀ q ∈ T, ∀ a ∈ regAt ξ q, ∃ s ∈ R, unitAt ξ q s ∧ s * a ∈ R)
    (hbasic : ∀ q ∈ T, ∀ V : X.Opens, q.1 ∈ V →
      ∃ f ∈ R, unitAt ξ q f ∧ ∀ q' ∈ T, unitAt ξ q' f → q'.1 ∈ V)
    {L : Lat ξ E} {r : ℕ} (hv : ∀ q ∈ T, ∃ V : X.Opens, q.1 ∈ V ∧ FrameOpen L T r V) :
    ∃ (k : ℕ) (f g : Fin k → Ω), (∀ l, f l ∈ R) ∧ (∀ l, g l ∈ R) ∧ ∑ l, g l * f l = 1 ∧
      ∀ l, ∃ b : Fin r → E, LinearIndependent Ω b ∧ Submodule.span Ω (Set.range b) = ⊤ ∧
        ∀ e : E, (∃ n : ℕ, f l ^ n • e ∈ sec L T) ↔
          ∃ a : Fin r → Ω, (∀ q, ∃ n : ℕ, f l ^ n * a q ∈ R) ∧ e = ∑ q, a q • b q := by
  obtain ⟨k, f, g, hf, hg, hsum, hl⟩ := exists_cover hprime hbasic (FrameOpen L T r) hv
  refine ⟨k, f, g, hf, hg, hsum, fun l => ?_⟩
  obtain ⟨V, ⟨b, hb, hspan, hfr⟩, hV⟩ := hl l
  refine ⟨b, hb, hspan, fun e => ⟨?_, ?_⟩⟩
  · rintro ⟨n, hn⟩
    obtain ⟨a, hae⟩ := exists_coords hspan e
    refine ⟨a, fun q => exists_pow_mul_mem hprime hfrac (hf l) fun p hp hu => ?_, hae⟩
    have h0 : f l ≠ 0 := hu.1
    have h1 : e = ((f l)⁻¹) ^ n • f l ^ n • e := by
      rw [smul_smul, ← mul_pow, inv_mul_cancel₀ h0, one_pow, one_smul]
    have h2 : e ∈ L p := by
      rw [h1]
      exact smul_mem_lat L (pow_mem hu.2.2 _) (mem_sec.1 hn p hp)
    rw [(hfr p hp (hV p hp hu)).2, hae] at h2
    exact coord_mem hb h2 q
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨N, hN⟩ := exists_pow_smul_sec hgen hle hprime hfrac hbasic hv (hf l)
      (e := ∑ q, a q • b q) fun p hp hu => by
        refine sum_mem fun q _ => smul_mem_lat L ?_ (frame_mem (hfr p hp (hV p hp hu)) q)
        obtain ⟨n, hn⟩ := ha q
        have h0 : f l ≠ 0 := hu.1
        have h1 : a q = ((f l)⁻¹) ^ n * (f l ^ n * a q) := by
          rw [← _root_.mul_assoc, ← mul_pow, inv_mul_cancel₀ h0, one_pow, _root_.one_mul]
        rw [h1]
        exact mul_mem (pow_mem hu.2.2 _) (hle p hp hn)
    exact ⟨N, mem_sec.2 hN⟩
end GlobalTheory.CompanionTheory.Ar.Num.LatChart
