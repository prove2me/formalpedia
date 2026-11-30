-- Prove2me | solution 1 for GlobalTheory.UnitResidue.exists_unit_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:12:35.555992+00:00
-- url     : https://prove2.me/submissions/254bb8cd-f7ee-4d4b-91ed-6d9450b96c8d

import Mathlib
import Definitions.hex_3e.hex_af.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UniformLevelMultiplicity
import Definitions.hex_94.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelLiftConditions
import Definitions.hex_40.hex_01.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsTwistCharacterUnitsModSpecialIdeal
import Definitions.hex_10.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnitChineseRemainder
import Theorems.hex_05.hex_f2.Thm_GlobalTheory_UnitResidue_exists_isUnit_map_eq
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnitResidue
namespace GlobalTheory.UnitResidue
theorem _root_.solution {O : Type} [CommRing O] (I J : Ideal O) (hIJ : I ⊔ J = ⊤) (N : O) (hI : N ∈ I) (hJ : N ∈ J)
    [Finite (O ⧸ Ideal.span {N})] (u : O) (hu : IsUnit (Ideal.Quotient.mk I u)) :
    ∃ b b' k : O, b * b' = 1 + N * k ∧ b - u ∈ I ∧ b - 1 ∈ J := by
  obtain ⟨i, hi, j, hj, hij⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 hIJ)
  have hI' : Ideal.span {N} ≤ I := (Ideal.span_singleton_le_iff_mem _).2 hI
  have hJ' : Ideal.span {N} ≤ J := (Ideal.span_singleton_le_iff_mem _).2 hJ
  have e1 : Ideal.Quotient.mk I (u * j + i) = Ideal.Quotient.mk I u := by
    rw [Ideal.Quotient.eq, show u * j + i - u = (1 - u) * i by linear_combination u * hij]
    exact I.mul_mem_left _ hi
  have e2 : Ideal.Quotient.mk J (u * j + i) = Ideal.Quotient.mk J 1 := by
    rw [Ideal.Quotient.eq, show u * j + i - 1 = (u - 1) * j by linear_combination hij]
    exact J.mul_mem_left _ hj
  obtain ⟨b, b', h, hb⟩ := exists_isUnit_map_eq
    ((Ideal.Quotient.factor hI').prod (Ideal.Quotient.factor hJ')) (Ideal.Quotient.mk _ (u * j + i)) (by
      rw [Prod.isUnit_iff]
      refine ⟨?_, ?_⟩
      · change IsUnit (Ideal.Quotient.mk I (u * j + i))
        rw [e1]; exact hu
      · change IsUnit (Ideal.Quotient.mk J (u * j + i))
        rw [e2, map_one]; exact isUnit_one)
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b'
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {N})), Ideal.Quotient.eq,
    Ideal.mem_span_singleton] at h
  obtain ⟨k, hk⟩ := h
  refine ⟨b, b', k, by linear_combination hk, ?_, ?_⟩
  · exact Ideal.Quotient.eq.1 ((congrArg Prod.fst hb).trans e1)
  · exact Ideal.Quotient.eq.1 ((congrArg Prod.snd hb).trans e2)
end GlobalTheory.UnitResidue
