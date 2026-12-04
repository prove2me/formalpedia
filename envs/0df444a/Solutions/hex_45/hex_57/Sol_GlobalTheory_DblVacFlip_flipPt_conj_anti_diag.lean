-- Prove2me | solution 1 for GlobalTheory.DblVacFlip.flipPt_conj_anti_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:40:22.478482+00:00
-- url     : https://prove2.me/submissions/8b44bc7a-56f3-4078-92ba-c3ea519de523

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_d7.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagOneNegOneConjAntidiagonalStabilizerMem
import Theorems.hex_1f.hex_4c.Thm_GlobalTheory_DblVacFlip_flipM_diagCols
import Theorems.hex_d7.hex_b8.Thm_GlobalTheory_DblVacFlip_flipM_antiCols
import Theorems.hex_5f.hex_b1.Thm_GlobalTheory_DblVacFlip_idem_conj_cols
import Theorems.hex_e7.hex_b9.Thm_GlobalTheory_DblVacFlip_idem_unit
import Theorems.hex_b8.hex_5d.Thm_GlobalTheory_DblVacFlip_mul_mem_KD
import Theorems.hex_11.hex_c7.Thm_GlobalTheory_DblVacFlip_inv_mem_KD
import Theorems.hex_12.hex_79.Thm_GlobalTheory_DblVacFlip_flipPt_mem_KD
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul
import Theorems.hex_0e.hex_68.Thm_GlobalTheory_LatVac_evFin_liftV
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.DblVacFlip
open GlobalTheory.DblVac
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation:70 A:70 " ⬝ₘ " B:71 => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid A B
namespace GlobalTheory.DblVacFlip
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {d : ℕ} (W : Spc F E d)
    (v : Pl F), ∃ w₀ ∈ GlobalTheory.DblVac.KD σ W v, ∀ q ∈ GlobalTheory.DblVac.KD σ W v, q ∈ GlobalTheory.DblVac.PAnti σ W →
      w₀ * q * w₀⁻¹ ∈ GlobalTheory.DblVac.KD σ W v ∧ w₀ * q * w₀⁻¹ ∈ GlobalTheory.DblVac.PDiag σ W := by
  intro F E _ _ _ _ _ σ d W v
  have hw := flipPt_mem_KD σ W v
  refine ⟨flipPt σ W v, hw, fun q hq hqa => ⟨mul_mem_KD (mul_mem_KD hw hq) (inv_mem_KD hw), ?_⟩⟩
  obtain ⟨T, hT⟩ := hqa
  have he := idem_mul_self (F := F) v
  have hQ : (1 - GlobalTheory.LatVac.liftV v 1 : AF F) • matD q =
      (1 - GlobalTheory.LatVac.liftV v 1 : AF F) • (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) (AE F E)) := by
    have h0 := hq.1 (1 - GlobalTheory.LatVac.liftV v 1) (by rw [map_sub, map_one, GlobalTheory.LatVac.evFin_liftV, sub_self])
    rwa [smul_sub, sub_eq_zero] at h0
  refine ⟨⟨(1 - GlobalTheory.LatVac.liftV v 1 : AF F) • (1 : Matrix (Fin d) (Fin d) (AE F E)) +
      (GlobalTheory.LatVac.liftV v 1 : AF F) • (T : Matrix (Fin d) (Fin d) (AE F E)),
    (1 - GlobalTheory.LatVac.liftV v 1 : AF F) • (1 : Matrix (Fin d) (Fin d) (AE F E)) +
      (GlobalTheory.LatVac.liftV v 1 : AF F) • ((T⁻¹ : GL (Fin d) (AE F E)) : Matrix (Fin d) (Fin d) (AE F E)),
    idem_unit he _ _ (Units.mul_inv T), idem_unit he _ _ (Units.inv_mul T)⟩, ?_⟩
  show (flipAt v d * matD q * flipAt v d) ⬝ₘ diagCols (Fin d) = diagCols (Fin d) ⬝ₘ
    ((1 - GlobalTheory.LatVac.liftV v 1 : AF F) • (1 : Matrix (Fin d) (Fin d) (AE F E)) +
      (GlobalTheory.LatVac.liftV v 1 : AF F) • (T : Matrix (Fin d) (Fin d) (AE F E)))
  exact idem_conj_cols he (flipM d) (matD q) _ _ _ (flipM_diagCols d) (flipM_antiCols d) hQ hT
end GlobalTheory.DblVacFlip
