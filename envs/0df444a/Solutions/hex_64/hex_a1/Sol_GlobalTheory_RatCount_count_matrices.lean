-- Prove2me | solution 1 for GlobalTheory.RatCount.count_matrices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:29:18.013999+00:00
-- url     : https://prove2.me/submissions/290ae43d-3cb5-4fd0-92e5-33299fec222b

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_f7.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NormInfSubmultiplicativeLeAdelicHeight
import Definitions.hex_57.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryAdelicHeightCosetLeNormInfPow
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmTypeRestrictRealSubfieldInfinitePlaceBijective
import Definitions.hex_bf.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NcardRationalPointsTranslatedCompactLePow
import Theorems.hex_e8.hex_56.Thm_GlobalTheory_RatCount_exists_repr_le_house
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RatCount
namespace GlobalTheory.RatCount
theorem _root_.solution (E : Type) [Field E] [NumberField E] (n : ℕ) :
    ∃ N : ℕ, ∀ m : ℕ, 0 < m → ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      {A : Matrix (Fin n) (Fin n) E | ∀ i j, IsIntegral ℤ ((m : E) * A i j) ∧ house (A i j) ≤ R}.Finite ∧
      (({A : Matrix (Fin n) (Fin n) E | ∀ i j, IsIntegral ℤ ((m : E) * A i j) ∧ house (A i j) ≤ R}.ncard : ℕ) : ℝ) ≤
        C * R ^ N := by
  classical
  obtain ⟨c, hc, hb⟩ := exists_repr_le_house E
  let ι := Fin n × Fin n × Module.Free.ChooseBasisIndex ℤ (𝓞 E)
  refine ⟨Fintype.card ι, fun m hm => ⟨(2 * (c * m) + 3) ^ Fintype.card ι, by positivity, fun R hR => ?_⟩⟩
  set T := {A : Matrix (Fin n) (Fin n) E | ∀ i j, IsIntegral ℤ ((m : E) * A i j) ∧ house (A i j) ≤ R}
  let M : ℕ := ⌈c * m * R⌉₊
  let s : Finset (ι → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(M : ℤ)) M
  let f : T → s := fun A => ⟨fun q => (RingOfIntegers.basis E).repr ⟨_, (A.2 q.1 q.2.1).1⟩ q.2.2, by
    refine Fintype.mem_piFinset.2 fun q => Finset.mem_Icc.2 (abs_le.1 ?_)
    have h1 := hb ⟨_, (A.2 q.1 q.2.1).1⟩ q.2.2
    have h2 : c * house ((m : E) * A.1 q.1 q.2.1) ≤ (M : ℝ) := by
      refine le_trans ?_ (Nat.le_ceil _)
      rw [house_nat_mul, mul_assoc]
      gcongr
      exact (A.2 _ _).2
    have h3 := h1.trans h2
    exact_mod_cast h3⟩
  have hf : Function.Injective f := by
    intro A A' h
    ext a b
    have : (⟨_, (A.2 a b).1⟩ : 𝓞 E) = ⟨_, (A'.2 a b).1⟩ :=
      (RingOfIntegers.basis E).ext_elem fun j => congrFun (congrArg Subtype.val h) (a, b, j)
    have h2 : (m : E) * A.1 a b = m * A'.1 a b := congrArg Subtype.val this
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hm.ne') h2
  refine ⟨Set.finite_coe_iff.1 (Finite.of_injective f hf), ?_⟩
  have h1 : T.ncard ≤ (2 * M + 1) ^ Fintype.card ι := by
    have := Nat.card_le_card_of_injective f hf
    rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_piFinset] at this
    refine this.trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Int.card_Icc]
    congr 1
    omega
  have h2 : (M : ℝ) ≤ c * m * R + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  rw [← mul_pow]
  refine (Nat.cast_le.2 h1).trans ?_
  push_cast
  gcongr
  linarith
end GlobalTheory.RatCount
