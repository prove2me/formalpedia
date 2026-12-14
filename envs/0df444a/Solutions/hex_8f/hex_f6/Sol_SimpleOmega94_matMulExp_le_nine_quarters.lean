-- Prove2me | solution 1 for SimpleOmega94.matMulExp_le_nine_quarters
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T07:05:14.991502+00:00
-- url     : https://prove2.me/submissions/c6a21e37-23b2-48d7-b131-1eae46000b99
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_f6.hex_7f.Def_mme_omega
import Definitions.hex_9c.hex_8d.Def_mme_tensor_bridge
import Theorems.hex_43.hex_31.Thm_mme_omega_eq_strassen
import Theorems.hex_b4.hex_c2.Thm_SimpleOmega94_matMulExp_le_ratFunc
import Theorems.hex_d6.hex_2d.Thm_SimpleOmega94_k3_telescoping_bound
import Mathlib.FieldTheory.RatFunc.AsPolynomial

set_option autoImplicit false

universe u

private lemma infinite_ratFunc (F : Type u) [Field F] : Infinite (RatFunc F) := by
  refine Infinite.of_injective
    (fun n : ℕ => algebraMap (Polynomial F) (RatFunc F) (Polynomial.X ^ n)) ?_
  intro m n h
  have hpoly : (Polynomial.X : Polynomial F) ^ m = Polynomial.X ^ n :=
    IsFractionRing.injective (Polynomial F) (RatFunc F) h
  have hdeg := congrArg Polynomial.natDegree hpoly
  simpa [Polynomial.natDegree_X_pow] using hdeg

theorem solution (F : Type u) [Field F] :
    MME.matMulExp F ≤ (9 : ℝ) / 4 := by
  have : Infinite (RatFunc F) := infinite_ratFunc F
  calc MME.matMulExp F
      ≤ MME.matMulExp (RatFunc F) := SimpleOmega94.matMulExp_le_ratFunc F
    _ = MME.matMulExp_strassen (RatFunc F) := mme_omega_eq_strassen
    _ = (MME.mmTensorData (RatFunc F)).omegaAbs := (MME.bridge_omega (K := RatFunc F)).symm
    _ ≤ (9 : ℝ) / 4 := by
        unfold MME.MMData.omegaAbs
        refine ciSup_le fun φ => ?_
        exact SimpleOmega94.k3_telescoping_bound (RatFunc F) φ
