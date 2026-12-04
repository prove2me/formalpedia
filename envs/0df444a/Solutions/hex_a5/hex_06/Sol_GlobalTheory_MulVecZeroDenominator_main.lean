-- Prove2me | solution 1 for GlobalTheory.MulVecZeroDenominator.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:47:46.589641+00:00
-- url     : https://prove2.me/submissions/0182dd0a-d111-4328-8cff-99a59edbc4ef

import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_f0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DirectSumDeRhamCrystallineJumpsAdd
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_ff.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsExtraFurther
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace GlobalTheory.MulVecZeroDenominator
private lemma mulVec_eq_zero_of_map_mulVec_eq_zero {O L : Type} [CommRing O] [IsDomain O] [Field L] [Algebra O L]
    [IsFractionRing O L] {m c : ℕ} (D : Matrix (Fin m) (Fin c) O) (x : Fin c → L) (v : Fin c → O)
    (d : O) (hv : ∀ i, algebraMap O L (v i) = d • x i)
    (hD : Matrix.mulVec (Matrix.map D (algebraMap O L)) x = 0) : Matrix.mulVec D v = 0 := by
  funext i
  apply IsFractionRing.injective O L
  rw [RingHom.map_mulVec, Pi.zero_apply, map_zero]
  have hvx : (algebraMap O L ∘ v) = d • x := funext hv
  rw [hvx, Matrix.mulVec_smul, hD, smul_zero, Pi.zero_apply]
private lemma exists_common_denominator_divisor {O L : Type} [CommRing O] [IsDomain O] [Field L] [Algebra O L]
    [IsFractionRing O L] {c : ℕ} (x : Fin c → L) :
    ∃ (d : O) (v : Fin c → O), algebraMap O L d ≠ 0 ∧ ∀ i, algebraMap O L (v i) = d • x i := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors O) x
  choose v hv using hd
  exact ⟨d, v, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2, hv⟩
end GlobalTheory.MulVecZeroDenominator
end

set_option autoImplicit false
open GlobalTheory GlobalTheory.MulVecZeroDenominator
namespace GlobalTheory.MulVecZeroDenominator
theorem _root_.solution {O L : Type} [CommRing O] [IsDomain O] [Field L] [Algebra O L] [IsFractionRing O L]
    {a b c : ℕ} (B : GlobalTheory.WachPlace.Mx O a c) (C : GlobalTheory.WachPlace.Mx O b c)
    (h : ∀ (v : Fin c → O), Matrix.mulVec B v = (0 : Fin a → O) →
      Matrix.mulVec C v = (0 : Fin b → O) → v = (0 : Fin c → O))
    (x : Fin c → L)
    (hB : Matrix.mulVec (Matrix.map B (⇑(algebraMap O L) : O → L)) x = (0 : Fin a → L))
    (hC : Matrix.mulVec (Matrix.map C (⇑(algebraMap O L) : O → L)) x = (0 : Fin b → L)) :
    x = (0 : Fin c → L) := by
  obtain ⟨d, v, hd, hv⟩ := exists_common_denominator_divisor (O := O) x
  have hv0 : v = 0 := h v (mulVec_eq_zero_of_map_mulVec_eq_zero B x v d hv hB) (mulVec_eq_zero_of_map_mulVec_eq_zero C x v d hv hC)
  funext i
  have hi := hv i
  rw [hv0, Pi.zero_apply, map_zero, Algebra.smul_def] at hi
  exact (mul_eq_zero.mp hi.symm).resolve_left hd
end GlobalTheory.MulVecZeroDenominator
