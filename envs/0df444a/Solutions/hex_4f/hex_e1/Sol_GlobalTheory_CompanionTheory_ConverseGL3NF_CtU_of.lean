-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConverseGL3NF.CtU_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:26:03.658549+00:00
-- url     : https://prove2.me/submissions/5d7af7cf-5430-434f-a038-5b93e49d4f60

import Mathlib
import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_eb.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Gl3ConstantTermUnipotent
import Theorems.hex_bd.hex_bd.Thm_GlobalTheory_CompanionTheory_ConverseGL3NF_setIntegral_tsum_eq_zero
import Theorems.hex_af.hex_ff.Thm_GlobalTheory_CompanionTheory_ConverseGL3NF_continuous_uni
import Theorems.hex_bf.hex_05.Thm_GlobalTheory_CompanionTheory_ConverseGL3NF_continuous_lowM
import Theorems.hex_91.hex_59.Thm_GlobalTheory_CompanionTheory_ConverseGL3NF_term_Y
import Theorems.hex_7f.hex_45.Thm_P2M_GlobalTheory_CompanionTheory_ConverseGL3NF_term_Y__e8cce782d58a
import Theorems.hex_c6.hex_0a.Thm_GroundTheory_Automorphic_FourierWhittaker_exists_isCompact_superset_vecDomain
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
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.GA
open GroundTheory.Automorphic.FourierWhittaker
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConverseGL3NF
variable {K : Type} [Field K] [NumberField K]
local notation "A" => algebraMap K 𝔸[K]
namespace GlobalTheory.CompanionTheory.ConverseGL3NF
theorem _root_.solution (K : Type) [Field K] [NumberField K] (h : MajU K) (h2 : ContW K) : CtU K := by
  intro V hV W hW g
  have hc := h2 V hV W hW
  have hpsi := hV.psi W hW
  obtain ⟨C, hC, hDC⟩ := exists_isCompact_superset_vecDomain (K := K) (ι := Fin 2)
  refine ⟨?_, ?_⟩
  · have hcont : Continuous fun y : Fin 2 → 𝔸[K] => (uni 0 (y 0) (y 1) * g : G3K K) :=
      (continuous_uni (continuous_apply 0) (continuous_apply 1)).mul continuous_const
    obtain ⟨b, hb, hbd⟩ := h V hV W hW _ (hC.image hcont)
    exact setIntegral_tsum_eq_zero
      (F := fun q y => W (diaK (e1 K q.out) * (uni 0 (y 0) (y 1) * g)))
      (fun q => hc.comp (continuous_const.mul hcont)) hb
      (fun q y hy => hbd q _ ⟨y, hDC hy, rfl⟩) (fun q => term_Y hpsi q.out g)
  · have hcont : Continuous fun y : Fin 2 → 𝔸[K] => (lowM (y 0) * uni 0 0 (y 1) * g : G3K K) :=
      ((continuous_lowM (continuous_apply 0)).mul
        (continuous_uni continuous_const (continuous_apply 1))).mul continuous_const
    obtain ⟨b, hb, hbd⟩ := h V hV W hW _ (hC.image hcont)
    exact setIntegral_tsum_eq_zero
      (F := fun q y => W (diaK (e1 K q.out) * (lowM (y 0) * uni 0 0 (y 1) * g)))
      (fun q => hc.comp (continuous_const.mul hcont)) hb
      (fun q y hy => hbd q _ ⟨y, hDC hy, rfl⟩) (fun q => term_Y' hc hpsi q.out g)
end GlobalTheory.CompanionTheory.ConverseGL3NF
