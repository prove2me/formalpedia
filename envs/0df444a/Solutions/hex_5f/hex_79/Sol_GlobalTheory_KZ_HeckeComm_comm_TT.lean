-- Prove2me | solution 1 for GlobalTheory.KZ.HeckeComm.comm_TT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:02:49.019133+00:00
-- url     : https://prove2.me/submissions/566b81aa-eec6-499d-a404-320883d44bff

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
import Definitions.hex_bb.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HermiteRightFactorOfPrimeDvdDetStatement
import Definitions.hex_d4.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Sl2CoprimeFactorizationUniqueStatement
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeStableCongruenceConjDiamondMatrixStatement
import Definitions.hex_43.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondMatrixMulCommModGamma1CapGamma0Statement
import Definitions.hex_bd.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerBAdmissibleHeckeCommute
import Theorems.hex_81.hex_66.Thm_GlobalTheory_KZ_HeckeComm_classT
import Theorems.hex_71.hex_86.Thm_GlobalTheory_KZ_HeckeComm_rfT
import Theorems.hex_4c.hex_b3.Thm_GlobalTheory_KZ_HeckeComm_sum_swap
import Theorems.hex_d6.hex_98.Thm_GlobalTheory_KZ_HeckeComm_sum_act_sum
import Theorems.hex_98.hex_94.Thm_GlobalTheory_KZ_HeckeComm_isAdmissibleHeckeLetter_torusT_prime_coprime
import Theorems.hex_44.hex_4f.Thm_GlobalTheory_KZ_HeckeComm_pos_repT
import Theorems.hex_ac.hex_76.Thm_GlobalTheory_KZ_Betti_isDiam_sgD_of_adm
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_f6.hex_c2.Thm_GlobalTheory_KZ_StabHecke_congruenceCondition_heckeRepresentative
import Theorems.hex_d2.hex_f6.Thm_GlobalTheory_KZ_StabHecke_coset_representatives_hecke_disjoint
import Theorems.hex_6c.hex_95.Thm_GlobalTheory_KZ_StabHecke_det_repT
import Theorems.hex_54.hex_14.Thm_GlobalTheory_KZ_StabHecke_heckeT_eq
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
theorem _root_.solution (X : Tower Ω ε) (N l : ℕ) [Fact l.Prime] (q q' : ℕ) (hT : admitted N l (Letter.T q))
    (hT' : admitted N l (Letter.T q')) (hne : q ≠ q') (b : X.Fn l) (hb : ∀ g ∈ Gam N l, X.act l (g : M₂) b = b) :
    X.op N l (Letter.T q) (X.op N l (Letter.T q') b) = X.op N l (Letter.T q') (X.op N l (Letter.T q) b) := by
  obtain ⟨hq, hql⟩ := isAdmissibleHeckeLetter_torusT_prime_coprime hT
  obtain ⟨hq', hq'l⟩ := isAdmissibleHeckeLetter_torusT_prime_coprime hT'
  have hσ := Betti.isDiam_sgD_of_adm hT
  have hσ' := Betti.isDiam_sgD_of_adm hT'
  have hcop : IsCoprime (q : ℤ) (q' : ℤ) := Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hq hq').mpr hne)
  show X.heckeT N l q (X.heckeT N l q' b) = X.heckeT N l q' (X.heckeT N l q b)
  simp only [heckeT_eq]
  rw [sum_act_sum X l (repT q (sgD N l q)) (repT q' (sgD N l q')) (pos_repT hq _) (pos_repT hq' _),
    sum_act_sum X l (repT q' (sgD N l q')) (repT q (sgD N l q)) (pos_repT hq' _) (pos_repT hq _)]
  conv_rhs => rw [Finset.sum_comm]
  exact sum_swap X N l q q' hq.pos hq'.pos hcop _ _ (det_repT q _) (det_repT q' _) (congruenceCondition_heckeRepresentative hσ hql)
    (congruenceCondition_heckeRepresentative hσ' hq'l) (coset_representatives_hecke_disjoint hq _) (coset_representatives_hecke_disjoint hq' _) (classT hq hσ hql) (fun m hm _ => rfT hq' _ m hm) b hb
end GlobalTheory.KZ.HeckeComm
