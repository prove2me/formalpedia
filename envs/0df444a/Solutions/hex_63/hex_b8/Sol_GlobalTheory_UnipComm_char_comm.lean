-- Prove2me | solution 1 for GlobalTheory.UnipComm.char_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:34:40.519007+00:00
-- url     : https://prove2.me/submissions/d1f621ed-5c24-4a73-8d1c-3e31cd4432b3

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_38.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipLeStabP
import Definitions.hex_7a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairOfPair
import Definitions.hex_4c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviTorusHyperbolicPairStatement
import Definitions.hex_76.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterMultiplicativeStabilizer
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.UnipComm
open Matrix GlobalTheory.LeviTorusExists
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.UnipComm
theorem _root_.solution {d d₁ : ℕ} {W : Spc F E d} {H' : Plane E d d₁} (c : UA σ W.J → ℂ)
    (hc : ∀ g ∈ GlobalTheory.UnipEv.stabilizer₂ σ W H', ∀ h ∈ GlobalTheory.UnipEv.stabilizer₂ σ W H', c (g * h) = c g * c h) (hc1 : c 1 = 1)
    {a b : UA σ W.J} (ha : a ∈ GlobalTheory.UnipEv.stabilizer₂ σ W H') (hb : b ∈ GlobalTheory.UnipEv.stabilizer₂ σ W H') :
    c (a * b * a⁻¹ * b⁻¹) = 1 := by
  have hinv : ∀ g ∈ GlobalTheory.UnipEv.stabilizer₂ σ W H', c g * c g⁻¹ = 1 := fun g hg => by
    rw [← hc g hg g⁻¹ (inv_mem hg), mul_inv_cancel, hc1]
  rw [hc _ (mul_mem (mul_mem ha hb) (inv_mem ha)) _ (inv_mem hb), hc _ (mul_mem ha hb) _ (inv_mem ha), hc _ ha _ hb]
  calc c a * c b * c a⁻¹ * c b⁻¹ = (c a * c a⁻¹) * (c b * c b⁻¹) := by ring
    _ = 1 := by rw [hinv a ha, hinv b hb, one_mul]
end GlobalTheory.UnipComm
