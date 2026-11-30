-- Prove2me | solution 1 for GlobalTheory.KZ.HeckeComm.comm_TU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:02:50.87156+00:00
-- url     : https://prove2.me/submissions/f09a115c-a595-48b3-adb4-c69b8546ca0a

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
import Definitions.hex_bb.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HermiteRightFactorOfPrimeDvdDetStatement
import Definitions.hex_d4.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Sl2CoprimeFactorizationUniqueStatement
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeStableCongruenceConjDiamondMatrixStatement
import Definitions.hex_43.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondMatrixMulCommModGamma1CapGamma0Statement
import Definitions.hex_bd.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerBAdmissibleHeckeCommute
import Theorems.hex_81.hex_66.Thm_GlobalTheory_KZ_HeckeComm_classT
import Theorems.hex_52.hex_f5.Thm_GlobalTheory_KZ_HeckeComm_det_repU
import Theorems.hex_f8.hex_f3.Thm_GlobalTheory_KZ_HeckeComm_rfU
import Theorems.hex_4c.hex_b3.Thm_GlobalTheory_KZ_HeckeComm_sum_swap
import Theorems.hex_d6.hex_98.Thm_GlobalTheory_KZ_HeckeComm_sum_act_sum
import Theorems.hex_98.hex_94.Thm_GlobalTheory_KZ_HeckeComm_isAdmissibleHeckeLetter_torusT_prime_coprime
import Theorems.hex_44.hex_4f.Thm_GlobalTheory_KZ_HeckeComm_pos_repT
import Theorems.hex_a3.hex_e3.Thm_GlobalTheory_KZ_HeckeComm_pos_repU
import Theorems.hex_ac.hex_76.Thm_GlobalTheory_KZ_Betti_isDiam_sgD_of_adm
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_9c.hex_f6.Thm_GlobalTheory_KZ_StabHecke_PP_A
import Theorems.hex_f6.hex_c2.Thm_GlobalTheory_KZ_StabHecke_congruenceCondition_heckeRepresentative
import Theorems.hex_d2.hex_f6.Thm_GlobalTheory_KZ_StabHecke_coset_representatives_hecke_disjoint
import Theorems.hex_6c.hex_95.Thm_GlobalTheory_KZ_StabHecke_det_repT
import Theorems.hex_47.hex_41.Thm_GlobalTheory_KZ_StabHecke_dis_A
import Theorems.hex_54.hex_14.Thm_GlobalTheory_KZ_StabHecke_heckeT_eq
import Theorems.hex_f0.hex_61.Thm_GlobalTheory_KZ_StabHecke_heckeU_eq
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
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.HeckeComm
theorem _root_.solution (X : Tower Ω ε) (N l : ℕ) [Fact l.Prime] (q : ℕ) (hT : admitted N l (Letter.T q))
    (b : X.Fn l) (hb : ∀ g ∈ Gam N l, X.act l (g : M₂) b = b) :
    X.op N l (Letter.T q) (X.op N l Letter.U b) = X.op N l Letter.U (X.op N l (Letter.T q) b) := by
  have hl : l.Prime := Fact.out
  obtain ⟨hq, hql⟩ := isAdmissibleHeckeLetter_torusT_prime_coprime hT
  have hσ := Betti.isDiam_sgD_of_adm hT
  show X.heckeT N l q (X.heckeU l b) = X.heckeU l (X.heckeT N l q b)
  simp only [heckeT_eq, heckeU_eq]
  rw [sum_act_sum X l (repT q (sgD N l q)) (repU l) (pos_repT hq _) (pos_repU hl),
    sum_act_sum X l (repU l) (repT q (sgD N l q)) (pos_repU hl) (pos_repT hq _)]
  conv_rhs => rw [Finset.sum_comm]
  exact sum_swap X N l q l hq.pos hl.pos hql _ _ (det_repT q _) (det_repU l) (congruenceCondition_heckeRepresentative hσ hql)
    (fun j => PP_A N l l j) (coset_representatives_hecke_disjoint hq _) (fun j j' h H => Fin.ext (dis_A j j' j.2 j'.2 _ H)) (classT hq hσ hql)
    (fun m hm hPm => rfU hl m hm hPm.2.2.2) b hb
end GlobalTheory.KZ.HeckeComm
