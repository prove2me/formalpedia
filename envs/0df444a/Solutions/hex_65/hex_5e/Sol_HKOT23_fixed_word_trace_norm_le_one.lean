-- Prove2me | solution 1 for HKOT23.fixed_word_trace_norm_le_one
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:05:20.279872+00:00
-- url     : https://prove2.me/submissions/61ea79b8-b260-4bb3-adb8-1ae12b7fdfe8

import Definitions.hex_84.hex_14.Def_HKOT23Verified_Def_HKOT23_TraceExpansion
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_c0.hex_d4.Thm_HKOT23_errorFixedMatrix_rankOne
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
open InnerProductSpace
open scoped Matrix.Norms.L2Operator

namespace HKOT23

theorem toEuclideanCLM_vecMulVec {d : ℕ}
    (u v : EuclideanSpace ℂ (Fin d)) :
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ))
      (Matrix.vecMulVec u.ofLp (star v.ofLp)) = rankOne ℂ u v := by
  ext x i
  change ((Matrix.vecMulVec u.ofLp (star v.ofLp)).mulVec x.ofLp) i =
    ((inner ℂ v x) • u).ofLp i
  simp [Matrix.vecMulVec,Matrix.mulVec,dotProduct,EuclideanSpace.inner_eq_star_dotProduct,
    Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc]

theorem vecMulVec_operatorNorm {d : ℕ} (u v : EuclideanSpace ℂ (Fin d)) :
    ‖Matrix.vecMulVec u.ofLp (star v.ofLp)‖ = ‖u‖*‖v‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM,toEuclideanCLM_vecMulVec,norm_rankOne]

set_option backward.isDefEq.respectTransparency false in
theorem trace_vecMulVec_mul {d : ℕ} (u v : EuclideanSpace ℂ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.trace (Matrix.vecMulVec u.ofLp (star v.ofLp)*A) =
      inner ℂ v ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) A u) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.vecMulVec,
    Matrix.of_apply,EuclideanSpace.inner_eq_star_dotProduct,Matrix.ofLp_toEuclideanCLM,
    Matrix.mulVec,dotProduct,Pi.star_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end HKOT23

end
section
set_option autoImplicit false

namespace HKOT23
open scoped Matrix.Norms.L2Operator











theorem errorFixedMatrix_operatorNorm {d m : ℕ} (u : EuclideanSpace ℂ (Fin d))
    (hu : ‖u‖=1) (i : ErrorTerm d m) : ‖errorFixedMatrix u i‖=1 := by
  obtain ⟨x,y,hx,hy,heq⟩ := errorFixedMatrix_rankOne u hu i
  rw [heq,vecMulVec_operatorNorm,hx,hy,mul_one]













end HKOT23

end
set_option autoImplicit false
namespace HKOT23
end HKOT23
open HKOT23
open scoped Matrix.Norms.L2Operator

theorem solution {d m k : ℕ} (hd : 0 < d)
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1)
    (word : Fin (k+1) → HKOT23.ErrorTerm d m) :
    ‖Matrix.trace ((List.ofFn (fun q => HKOT23.errorFixedMatrix u (word q))).prod)‖ ≤ 1 := by
  classical
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hprod (l : List (HKOT23.ErrorTerm d m)) : ‖(l.map (HKOT23.errorFixedMatrix u)).prod‖ ≤ 1 := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons,List.prod_cons]
      exact (norm_mul_le _ _).trans (by simpa only [HKOT23.errorFixedMatrix_operatorNorm u hu i,one_mul] using ih)
  let A := (List.ofFn (fun q : Fin k => HKOT23.errorFixedMatrix u (word q.succ))).prod
  have hA : ‖A‖ ≤ 1 := by
    simpa only [A,List.map_ofFn,Function.comp_def] using hprod (List.ofFn (fun q : Fin k => word q.succ))
  obtain ⟨x,y,hx,hy,hfirst⟩ := HKOT23.errorFixedMatrix_rankOne u hu (word 0)
  rw [List.ofFn_succ,List.prod_cons,hfirst,HKOT23.trace_vecMulVec_mul]
  have he := ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) A).le_opNorm x
  have hi := norm_inner_le_norm (𝕜 := ℂ) y (((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) A) x)
  rw [Matrix.l2_opNorm_toEuclideanCLM,hx,mul_one] at he
  rw [hy,one_mul] at hi
  exact hi.trans (he.trans hA)
