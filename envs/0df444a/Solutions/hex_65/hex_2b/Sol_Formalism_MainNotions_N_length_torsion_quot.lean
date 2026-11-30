-- Prove2me | solution 1 for Formalism.MainNotions.N.length_torsion_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:05:38.134313+00:00
-- url     : https://prove2.me/submissions/c647fc9b-e2b5-4d0d-a1e4-a999cd1f34df

import Mathlib
import Definitions.hex_32.hex_a7.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseLen
import Theorems.hex_a3.hex_c7.Thm_Formalism_MainNotions_N_length_le_of_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
variable {O LL V : Type} [CommRing O] [Field LL] [Algebra O LL] [AddCommGroup V] [Module LL V] [Module O V]
  [IsScalarTower O LL V]
namespace Formalism.MainNotions.N
theorem _root_.solution (T : Submodule O V) {n : ℕ} (b : Fin n → V)
    (hT : T = Submodule.span O (Set.range b)) (a : O) (ha : algebraMap O LL a ≠ 0) :
    Module.length O ↥(Submodule.torsionBy O (V ⧸ T) a) ≤ (n : ℕ∞) * Module.length O (O ⧸ Ideal.span {a}) := by
  classical
  have hinv : ∀ v : V, a • ((algebraMap O LL a)⁻¹ • v) = v := fun v => by
    rw [← algebraMap_smul LL a, smul_smul, mul_inv_cancel₀ ha, one_smul]
  have hmem : ∀ i, (Submodule.Quotient.mk ((algebraMap O LL a)⁻¹ • b i) : V ⧸ T) ∈
      Submodule.torsionBy O (V ⧸ T) a := by
    intro i
    rw [Submodule.mem_torsionBy_iff, ← Submodule.Quotient.mk_smul, hinv,
      Submodule.Quotient.mk_eq_zero, hT]
    exact Submodule.subset_span ⟨i, rfl⟩
  let m : Fin n → ↥(Submodule.torsionBy O (V ⧸ T) a) := fun i => ⟨_, hmem i⟩
  refine length_le_of_span m a ?_ ?_
  · rw [eq_top_iff]
    rintro ⟨y, hy⟩ -
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective T y
    have hy' := hy
    rw [Submodule.mem_torsionBy_iff, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hT,
      Submodule.mem_span_range_iff_exists_fun] at hy'
    obtain ⟨c, hc⟩ := hy'
    have hx : x = ∑ i, c i • ((algebraMap O LL a)⁻¹ • b i) := by
      calc x = (algebraMap O LL a)⁻¹ • (a • x) := by
            rw [← algebraMap_smul LL a x, smul_smul, inv_mul_cancel₀ ha, one_smul]
        _ = ∑ i, c i • ((algebraMap O LL a)⁻¹ • b i) := by
            rw [← hc, Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            first
              | exact smul_comm _ _ _
              | rw [← algebraMap_smul LL (c i) ((algebraMap O LL a)⁻¹ • b i), smul_smul, mul_comm,
                  ← smul_smul, algebraMap_smul]
    have he : (⟨Submodule.Quotient.mk x, hy⟩ : ↥(Submodule.torsionBy O (V ⧸ T) a)) =
        ∑ i, c i • m i := by
      apply Subtype.ext
      first
        | (rw [Submodule.coe_sum]; simp only [Submodule.coe_smul, m])
        | simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, m]
      rw [hx]
      first
        | (change T.mkQ _ = ∑ i, c i • T.mkQ ((algebraMap O LL a)⁻¹ • b i)
           rw [map_sum]
           simp only [map_smul])
        | simp [Submodule.Quotient.mk_sum]
    rw [he]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro i
    apply Subtype.ext
    have h := hmem i
    rw [Submodule.mem_torsionBy_iff] at h
    exact h
end Formalism.MainNotions.N
