-- Prove2me | solution 1 for GlobalTheory.FullRankOnto.mem_KO_of_mul_Y0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:40:23.038292+00:00
-- url     : https://prove2.me/submissions/cfc98d47-858c-45c7-8723-f77594d58d8c

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_d9.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwasawaStdMaxParab
import Definitions.hex_ea.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankZetaSurjective
import Theorems.hex_35.hex_e4.Thm_GlobalTheory_FullRankOnto_integral_of_mul_Y0
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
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
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.SplitWeil
open scoped Matrix Topology
noncomputable section
open GlobalTheory GlobalTheory.FullRankOnto
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ}
local notation "Yo" => GlobalTheory.FullRankCoinv.Y0 k n d
variable {ν : kˣ →* ℂˣ} {f : GL (Fin d) k → ℂ}
namespace GlobalTheory.FullRankOnto
theorem _root_.solution (hnd : n ≤ d) {g : GL (Fin n) k} {κ₀ κ : GL (Fin d) k} (h₀ : κ₀ ∈ KO k (Fin d))
    (hκ : κ ∈ KO k (Fin d)) (h : g.val * (Yo * κ₀.val) = Yo * κ.val) : g ∈ KO k (Fin n) := by
  set κ' := κ * κ₀⁻¹
  have hκ' : κ' ∈ KO k (Fin d) := mul_mem hκ (inv_mem h₀)
  have e1 : g.val * Yo = Yo * κ'.val := by
    rw [Units.val_mul, ← Matrix.mul_assoc, ← h, Matrix.mul_assoc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have e2 : (g⁻¹).val * Yo = Yo * (κ'⁻¹).val := by
    calc (g⁻¹).val * Yo = (g⁻¹).val * (Yo * κ'.val) * (κ'⁻¹).val := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = Yo * (κ'⁻¹).val := by rw [← e1, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  rw [mem_KO_iff] at hκ' ⊢
  exact ⟨integral_of_mul_Y0 hnd e1 hκ'.1, integral_of_mul_Y0 hnd e2 hκ'.2⟩
end GlobalTheory.FullRankOnto
