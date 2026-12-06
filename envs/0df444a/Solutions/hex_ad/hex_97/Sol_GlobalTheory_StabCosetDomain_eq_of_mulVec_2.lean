-- Prove2me | solution 2 for GlobalTheory.StabCosetDomain.eq_of_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:19:29.314316+00:00
-- url     : https://prove2.me/submissions/066b9009-7f39-473b-89c0-a7bbb9526faf

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_6a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationUnramifiedIdentity
import Theorems.hex_ab.hex_b0.Thm_GlobalTheory_StabCosetDomain_incV_inj
import Theorems.hex_f9.hex_d3.Thm_GlobalTheory_StabCosetDomain_mat_inv_mul
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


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
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.StabCosetDomain
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.StabCosetDomain
theorem _root_.solution {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (h : UA σ J) {x y v : Fin n → E}
    (hx : mat h *ᵥ incV F x = incV F v) (hy : mat h *ᵥ incV F y = incV F v) : x = y := by
  apply incV_inj (F := F)
  have e : ∀ z, incV F z = mat h⁻¹ *ᵥ (mat h *ᵥ incV F z) := fun z => by
    rw [Matrix.mulVec_mulVec, mat_inv_mul, Matrix.one_mulVec]
  rw [e x, e y, hx, hy]
end GlobalTheory.StabCosetDomain
