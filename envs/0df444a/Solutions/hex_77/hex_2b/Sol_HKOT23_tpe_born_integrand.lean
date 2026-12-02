-- Prove2me | solution 1 for HKOT23.tpe_born_integrand
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:20:16.101158+00:00
-- url     : https://prove2.me/submissions/75f1586d-6811-420a-a0bd-b9cfbbcf90b6

import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false

namespace HKOT23

theorem born_weight_expansion {d : ℕ} (V : Matrix (Fin d) (Fin d) ℂ)
    (u : EuclideanSpace ℂ (Fin d)) (j : Fin d) :
    (Complex.normSq (V.conjTranspose.mulVec u.ofLp j) : ℂ) =
      ∑ a, ∑ b, (star (u.ofLp a)*u.ofLp b)*columnProjector V j a b := by
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [Matrix.mulVec, Matrix.conjTranspose_apply, dotProduct, map_sum,
    star_mul, star_star, columnProjector, Matrix.vecMulVec]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [map_mul, starRingEnd_apply, star_star, Matrix.of_apply]
  ring

theorem born_monomial_expansion {d k : ℕ}
    (V : Matrix (Fin d) (Fin d) ℂ) (u : EuclideanSpace ℂ (Fin d))
    (j : Fin d) (rows cols : Fin k → Fin d) :
    (Complex.normSq (V.conjTranspose.mulVec u.ofLp j) : ℂ)*
      columnMonomial V j rows cols =
    ∑ a, ∑ b, (star (u.ofLp a)*u.ofLp b)*
      columnMonomial V j (Fin.cons a rows) (Fin.cons b cols) := by
  rw [born_weight_expansion, Finset.sum_mul]
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [columnMonomial,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  ring

end HKOT23

end
set_option autoImplicit false
namespace HKOT23
end HKOT23
open HKOT23
set_option backward.isDefEq.respectTransparency false in

theorem solution {d k : ℕ} (V : Matrix (Fin d) (Fin d) ℂ)
    (u : EuclideanSpace ℂ (Fin d)) (rows cols : Fin k → Fin d) :
    inner ℂ (tpeBornTest u rows cols)
      ((Matrix.toEuclideanCLM (n := MomentIndex d k) (𝕜 := ℂ))
        (tpeMomentMatrix (k := k) V) (tpeColumnInput d k)) =
      ∑ j, (Complex.normSq (V.conjTranspose.mulVec u.ofLp j) : ℂ)*
        columnMonomial V j rows cols := by
  classical
  unfold tpeColumnInput
  simp only [map_sum,inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [HKOT23.born_monomial_expansion]
  have hcolumn :
      ((Matrix.toEuclideanCLM (n := MomentIndex d k) (𝕜 := ℂ))
        (tpeMomentMatrix (k := k) V)
        (EuclideanSpace.single ((j,j),((fun _ => j),(fun _ => j))) 1)).ofLp =
      fun z => tpeMomentMatrix (k := k) V z ((j,j),((fun _ => j),(fun _ => j))) := by
    funext z
    simp [Matrix.ofLp_toEuclideanCLM,Matrix.mulVec,dotProduct,PiLp.single_apply]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,hcolumn,tpeBornTest,WithLp.ofLp_toLp,Pi.star_apply]
  rw [Fintype.sum_prod_type]
  simp only [apply_ite star,star_zero,mul_ite,mul_zero,tpeMomentMatrix,Matrix.of_apply]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [tpeMomentMatrix,columnMonomial,Fin.prod_univ_succ,
    Fin.cons_zero,Fin.cons_succ,star_mul,star_star,columnProjector,Matrix.vecMulVec,Matrix.of_apply]
  ring
