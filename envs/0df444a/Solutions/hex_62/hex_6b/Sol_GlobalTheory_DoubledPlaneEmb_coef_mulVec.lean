-- Prove2me | solution 1 for GlobalTheory.DoubledPlaneEmb.coef_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:48:51.177716+00:00
-- url     : https://prove2.me/submissions/1fc7a8bf-5b39-45a6-a651-7ae29cfabc8b

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDblOf
import Definitions.hex_6a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatBoundTuple
import Theorems.hex_24.hex_73.Thm_GlobalTheory_DoubledPlaneEmb_form_symm
import Theorems.hex_0d.hex_e0.Thm_GlobalTheory_DoubledPlaneEmb_form_col
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.MixXChar
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.DoubledPlaneEmb
open Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {n n₁ : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {J₁ : Matrix (Fin n₁) (Fin n₁) E} {ι : Matrix (Fin n) (Fin n₁) E} {x y : Fin n → E}
namespace GlobalTheory.DoubledPlaneEmb
theorem _root_.solution (hσ : ∀ a, σ (σ a) = a) (hJ : ∀ i j, σ (J j i) = J i j) (v : Fin n → E)
    (hv : ∀ u, form σ J (ι *ᵥ u) v = 0) : coef σ J J₁ ι *ᵥ v = 0 := by
  have h : (ι.map σ)ᵀ *ᵥ (Jᵀ *ᵥ v) = 0 := by
    funext k
    rw [← form_col, form_symm hσ hJ, hv, map_zero, Pi.zero_apply]
  rw [coef, ← mulVec_mulVec, ← mulVec_mulVec, h, mulVec_zero]
end GlobalTheory.DoubledPlaneEmb
