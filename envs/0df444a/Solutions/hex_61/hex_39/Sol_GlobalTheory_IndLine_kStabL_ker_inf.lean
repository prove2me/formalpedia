-- Prove2me | solution 1 for GlobalTheory.IndLine.kStabL_ker_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:19:36.053518+00:00
-- url     : https://prove2.me/submissions/8838f553-e364-416c-8da9-74885a30205a

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_58.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaVanishing
import Theorems.hex_a2.hex_9a.Thm_GlobalTheory_IndLine_acts_zero_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IndLine
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d n₁ d₁ : ℕ} {Y : Spc F E n} {W : Spc F E d} {Y₁ : Spc F E n₁} {W₁ : Spc F E d₁}
namespace GlobalTheory.IndLine
theorem _root_.solution (B : Base F E) (M : Model σ Y W) (M₁ : Model σ Y₁ W₁) (om : Rep σ Y W) (om₁ : Rep σ Y₁ W₁)
    {P P₁ : Type} [AddCommGroup P] [Module ℂ P] [AddCommGroup P₁] [Module ℂ P₁]
    (p : SInf F (Fin n × Fin d) →ₗ[ℂ] P) (p₁ : SInf F (Fin n₁ × Fin d₁) →ₗ[ℂ] P₁) (H' : Plane E d d₁) (χ : Chr F E)
    (z : ℝ) (U : Submodule ℂ P) (hU : KStabL B M om p W₁ H' U) (ψ : P →ₗ[ℂ] P₁)
    (hψ : IsFrobInf B M M₁ om om₁ p p₁ H' χ z ψ) : KStabL B M om p W₁ H' (LinearMap.ker ψ ⊓ U) := by
  intro k hk k₁ hk₁ hL f hf f₁ hA hpf
  refine ⟨?_, hU k hk k₁ hk₁ hL f hf f₁ hA hpf.2⟩
  have h0 : ψ (p f) = p₁ 0 := by rw [map_zero]; exact hpf.1
  have := hψ.cpt k hk 1 k₁ hL hk₁ f hf f₁ hA 0 (Submodule.zero_mem _) 0 (acts_zero_zero _) h0
  rw [map_zero, smul_zero] at this
  exact this
end GlobalTheory.IndLine
