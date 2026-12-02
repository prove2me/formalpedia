-- Prove2me | solution 1 for HKOT23.tpe_born_contraction
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:20:15.534819+00:00
-- url     : https://prove2.me/submissions/3767cfe9-cc91-4be8-a822-49914e2edf79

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

theorem tpeColumnInput_norm_sq (d k : ℕ) : ‖tpeColumnInput d k‖^2=(d:ℝ) := by
  classical
  have hi : Function.Injective (fun j : Fin d =>
      (((j,j),((fun _ : Fin k => j),(fun _ : Fin k => j))) : MomentIndex d k)) := by
    intro a b h
    exact congrArg (fun z : MomentIndex d k => z.1.1) h
  have ho := (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := MomentIndex d k)).comp _ hi
  have he := orthonormal_iff_ite.mp ho
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  simp only [tpeColumnInput, sum_inner, inner_sum]
  simp only [Function.comp_apply] at he
  simp [he]

theorem tpeBornTest_norm_sq {d k : ℕ} (u : EuclideanSpace ℂ (Fin d))
    (hu : ‖u‖=1) (rows cols : Fin k → Fin d) : ‖tpeBornTest u rows cols‖^2=1 := by
  classical
  have hs : (∑ i, ‖u.ofLp i‖^2)=1 := by
    simpa only [hu,one_pow] using (EuclideanSpace.norm_sq_eq u).symm
  rw [EuclideanSpace.norm_sq_eq]
  simp only [tpeBornTest,WithLp.ofLp_toLp]
  rw [Fintype.sum_prod_type]
  simp only [apply_ite norm, norm_zero, ite_pow, zero_pow (by omega : 2 ≠ 0),
    Finset.sum_ite_eq',Finset.mem_univ,if_true,norm_mul,norm_star,mul_pow]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum,hs,mul_one]
  exact hs















end HKOT23

end
set_option autoImplicit false
namespace HKOT23
end HKOT23
open HKOT23

theorem solution {d k : ℕ} (u : EuclideanSpace ℂ (Fin d))
    (hu : ‖u‖=1) (rows cols : Fin k → Fin d)
    (T H : EuclideanSpace ℂ (MomentIndex d k) →L[ℂ]
      EuclideanSpace ℂ (MomentIndex d k)) (lam : ℝ) (hlam : ‖T-H‖ ≤ lam) :
    ‖inner ℂ (tpeBornTest u rows cols) ((T-H) (tpeColumnInput d k))‖ ≤
      Real.sqrt d*lam := by
  have hX : ‖tpeColumnInput d k‖=Real.sqrt d := by
    rw [← Real.sqrt_sq (norm_nonneg _),HKOT23.tpeColumnInput_norm_sq]
  have hY : ‖tpeBornTest u rows cols‖=1 := by
    have hs := HKOT23.tpeBornTest_norm_sq u hu rows cols
    nlinarith [norm_nonneg (tpeBornTest u rows cols)]
  calc
    _ ≤ ‖tpeBornTest u rows cols‖*‖(T-H) (tpeColumnInput d k)‖ := norm_inner_le_norm _ _
    _ ≤ 1*(‖T-H‖*Real.sqrt d) := by
      rw [hY]
      have he := (T-H).le_opNorm (tpeColumnInput d k)
      simpa only [hX,one_mul] using he
    _ ≤ Real.sqrt d*lam := by nlinarith [Real.sqrt_nonneg (d:ℝ)]
