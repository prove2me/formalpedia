-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Vertical_SpecChart_contraction_and_flat_ed648f71ee55
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:35:10.362155+00:00
-- url     : https://prove2.me/submissions/d87a287a-4ce6-44e8-a74f-49ff2724f911

import Mathlib
import Definitions.hex_18.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_PSpecChartIso
import Definitions.hex_53.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_PSpecChartBack
import Theorems.hex_34.hex_86.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecChart___not_mem_9a0a74513c95
import Theorems.hex_c5.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecChart_mem_of_toSecB_mem_f86d33f3e70b
import Theorems.hex_b5.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecChart_mem_of_G_mem_fcc6df772951
import Theorems.hex_43.hex_84.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecChart_quotToBn_flat_71bcdd64c091
import Theorems.hex_b6.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecChart_Q_isPrime_9038c2331720
import Theorems.hex_c2.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_Vertical_exists_secCoord_not_mem_87db2953a5a3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Vertical
open MvPolynomial NumberField IsDedekindDomain
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.Vertical.SpecChart
variable {K : Type} [Field K] [NumberField K] {n e : ℕ} {I : Ideal (MvPolynomial (Fin n) K)} {j : Fin n}
  {v : HeightOneSpectrum (𝓞 K)} {W : Ideal (MvPolynomial (Fin n) (𝓞 K))}
namespace GroundTheory.Heights₂.Heights.Vertical.SpecChart
theorem _root_.solution [W.IsPrime] (𝔫 : Ideal (SecB e I v)) [𝔫.IsMaximal]
    (hPW : integralModel I ≤ W) (h𝔫 : W.map (toSecB e I v) = 𝔫) :
    (∀ g, toSecB e I v g ∈ 𝔫 → g ∈ W) ∧ RingHom.Flat (R := MvPolynomial (Fin n) (𝓞 K) ⧸ integralModel I) (S := Localization.AtPrime 𝔫) (quotToBn e 𝔫) := by
  obtain ⟨j, hj⟩ := exists_secCoord_not_mem e I v 𝔫 (Ideal.IsMaximal.ne_top ‹_›)
  have hXj : X j ∉ W := fun h => hj (h𝔫 ▸ Ideal.mem_map_of_mem _ h)
  have := Q_isPrime e j hPW hXj
  have hσ := σ_not_mem hj h𝔫
  have hG : ∀ b, G hσ b ∈ IsLocalRing.maximalIdeal (Localization.AtPrime (Q e I j W)) → b ∈ 𝔫 :=
    fun b hb => mem_of_G_mem hσ h𝔫 hb
  exact ⟨fun g hg => mem_of_toSecB_mem hPW hXj hσ h𝔫 hg, quotToBn_flat hj hσ hG h𝔫⟩
end GroundTheory.Heights₂.Heights.Vertical.SpecChart
