-- Prove2me | solution 1 for Ad3.GA.CtvP.setIntegral_vS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:20.482124+00:00
-- url     : https://prove2.me/submissions/cb44c4e8-f30b-4703-aa0c-eba641582f1d

import Definitions.hex_73.hex_a3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_HeisenbergLowerCommuteMiddle
import Definitions.hex_17.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_InverseLowerLeftNeZero
import Theorems.hex_c5.hex_cd.Thm_Ad3_GA_unipotentTranslateContinuity_setIntegral_tsum_of_le
import Theorems.hex_8e.hex_64.Thm_GroundTheory_Automorphic_FourierWhittaker_isCompact_closure_vecDomain
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.FourierWhittaker (vecDomain vecMeasure pair)
open scoped NumberField.AdeleRing
open Ad3 Ad3.GA Ad3.GA.CtvP
open Ad3.GA.unipotentTranslateContinuity
local notation "𝔞" => algebraMap ℚ 𝔸[ℚ]
namespace Ad3.GA.CtvP
theorem _root_.solution {V : Submodule ℂ (G3 → ℂ)} (hV : WhA V) (hC : ContW) (hM : MajV)
    {W : G3 → ℂ} (hW : W ∈ V) {ι : Type} [Fintype ι] {h : (ι → 𝔸[ℚ]) → G3} (hh : Continuous h)
    {χ : (ι → 𝔸[ℚ]) → ℂ} (hχ : Continuous χ) (hχ1 : ∀ y, ‖χ y‖ = 1) (g : G3) :
    ∫ y in vecDomain ℚ ι, vS W (h y * g) * χ y ∂vecMeasure ℚ ι =
      ∑' q : NQ, ∫ y in vecDomain ℚ ι, W (dia (e2 q.out * sw) * (h y * g)) * χ y ∂vecMeasure ℚ ι := by
  have hK : IsCompact ((fun y => h y * g) '' closure (vecDomain ℚ ι)) :=
    (FourierWhittaker.isCompact_closure_vecDomain (K := ℚ) (ι := ι)).image (hh.mul continuous_const)
  obtain ⟨b, hb, hle⟩ := hM V hV W hW _ hK
  have e : ∀ y, vS W (h y * g) * χ y = ∑' q : NQ, W (dia (e2 q.out * sw) * (h y * g)) * χ y :=
    fun y => by rw [vS, tsum_mul_right]
  simp_rw [e]
  exact setIntegral_tsum_of_le _ (fun q => ((hC V hV W hW).comp (continuous_const.mul
    (hh.mul continuous_const))).mul hχ) b hb fun q y hy => by
      rw [norm_mul, hχ1, mul_one]; exact hle q _ ⟨y, subset_closure hy, rfl⟩
end Ad3.GA.CtvP
