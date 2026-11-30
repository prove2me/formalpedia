-- Prove2me | solution 1 for GlobalTheory.KZ.HeckeComm.classT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:44:34.417828+00:00
-- url     : https://prove2.me/submissions/472f4222-5678-4c7b-816d-de11e94a1d3a

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
import Definitions.hex_bb.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HermiteRightFactorOfPrimeDvdDetStatement
import Definitions.hex_d4.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Sl2CoprimeFactorizationUniqueStatement
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeStableCongruenceConjDiamondMatrixStatement
import Definitions.hex_43.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondMatrixMulCommModGamma1CapGamma0Statement
import Definitions.hex_bd.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerBAdmissibleHeckeCommute
import Theorems.hex_b9.hex_47.Thm_GlobalTheory_KZ_HeckeComm_inv_mul_self
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_f6.hex_c2.Thm_GlobalTheory_KZ_StabHecke_congruenceCondition_heckeRepresentative
import Theorems.hex_89.hex_15.Thm_GlobalTheory_KZ_StabHecke_coset
import Theorems.hex_41.hex_80.Thm_GlobalTheory_KZ_StabHecke_det_eq_one_of_mul
import Theorems.hex_6c.hex_95.Thm_GlobalTheory_KZ_StabHecke_det_repT
import Theorems.hex_a2.hex_ff.Thm_GlobalTheory_KZ_StabHecke_mem_Gam_of_PP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.HeckeComm
open StabHecke
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℤ
namespace GlobalTheory.KZ.HeckeComm
theorem _root_.solution {N l q : ℕ} (hq : q.Prime) {σ : SL(2, ℤ)} (hσ : IsDiam N l q σ) (hql : IsCoprime (q : ℤ) (l : ℤ))
    (m : M₂) (hm : m.det = q) (hPm : PP N l m) :
    ∃ o, ∃ g : SL(2, ℤ), g ∈ Gam N l ∧ m = (g : M₂) * repT q σ o := by
  rcases coset q hq _ hm with ⟨g, hg⟩ | ⟨k, hk, g, hg⟩
  · have he : (g * ((σ⁻¹ : SL(2, ℤ)) : M₂)) * repT q σ none = m := by
      rw [← hg]
      show g * _ * ((σ : M₂) * !![(q : ℤ), 0; 0, 1]) = _
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (σ : M₂), inv_mul_self, Matrix.one_mul]
    have hd : (g * ((σ⁻¹ : SL(2, ℤ)) : M₂)).det = 1 := det_eq_one_of_mul hq.pos _ _ _ he (det_repT q σ none) hm
    exact ⟨none, ⟨_, hd⟩, mem_Gam_of_PP N l ⟨_, hd⟩ _ _ he (congruenceCondition_heckeRepresentative hσ hql none) hPm, he.symm⟩
  · have he : g * repT q σ (some ⟨k, hk⟩) = m := by simpa [repT] using hg
    have hd : g.det = 1 := det_eq_one_of_mul hq.pos g _ _ he (det_repT q σ _) hm
    exact ⟨some ⟨k, hk⟩, ⟨g, hd⟩, mem_Gam_of_PP N l ⟨g, hd⟩ _ _ he (congruenceCondition_heckeRepresentative hσ hql _) hPm, he.symm⟩
end GlobalTheory.KZ.HeckeComm
