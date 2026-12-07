-- Prove2me | solution 1 for GlobalTheory.UnipMassHerm.UG_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:22:11.636178+00:00
-- url     : https://prove2.me/submissions/ad7de8ba-7f50-4d40-8947-87aebe71b36e

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentFundamentalDomain
import Definitions.hex_2d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentFundamentalDomainExists
import Theorems.hex_b1.hex_1d.Thm_GlobalTheory_UnipMassHerm_incM_smul
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnipMass
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.UnipMassHerm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.UnipMassHerm
theorem _root_.solution (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {δ : E} (hδ : δ ≠ 0) :
    UG (cA σ) (incM F (δ • J)) = UG (cA σ) (incM F J) := by
  have hu : IsUnit (inclR (F := F) (AF F) δ) := (isUnit_iff_ne_zero.2 hδ).map _
  ext g
  show (g : Matrix (Fin n) (Fin n) (AE F E))ᵀ * incM F (δ • J) * (g : Matrix _ _ _).map (cA σ) = incM F (δ • J) ↔
    (g : Matrix (Fin n) (Fin n) (AE F E))ᵀ * incM F J * (g : Matrix _ _ _).map (cA σ) = incM F J
  rw [incM_smul, Matrix.mul_smul, Matrix.smul_mul]
  exact hu.smul_left_cancel
end GlobalTheory.UnipMassHerm
