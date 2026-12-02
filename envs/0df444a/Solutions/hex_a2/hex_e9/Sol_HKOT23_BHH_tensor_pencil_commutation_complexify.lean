-- Prove2me | solution 1 for HKOT23.BHH.tensor_pencil_commutation_complexify
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T09:52:35.948753+00:00
-- url     : https://prove2.me/submissions/703bf424-7129-4ee6-a07e-46eb5d6f486b

import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (tensorPower)

theorem solution {d r : ℕ}
    (T : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ)
    (H K : Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ t : ℝ,tensorPower (H+(t:ℂ) • K) r*T=T*tensorPower (H+(t:ℂ) • K) r)
    (z : ℂ) :
    tensorPower (H+z • K) r*T=T*tensorPower (H+z • K) r := by
  classical
  ext i j
  let p := fun a b : Fin r → Fin d =>
    ∏ k : Fin r,(MvPolynomial.C (H (a k) (b k))+
      MvPolynomial.X (0:Fin 1)*MvPolynomial.C (K (a k) (b k)))
  have heval (x : Fin 1 → ℂ) (a b : Fin r → Fin d) :
      MvPolynomial.eval x (p a b)=tensorPower (H+x 0 • K) r a b := by
    simp only [p,map_prod,map_add,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,
      tensorPower,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  let q : MvPolynomial (Fin 1) ℂ :=
    (∑ a,p i a*MvPolynomial.C (T a j))-(∑ a,MvPolynomial.C (T i a)*p a j)
  have hq : q=0 := by
    apply MvPolynomial.funext_set (fun _ : Fin 1 => Set.range (fun t : ℝ => (t:ℂ)))
      (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective)
    intro x hx
    obtain ⟨t,ht⟩ := hx 0 (Set.mem_univ _)
    have hh := congrArg (fun M : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ => M i j) (h t)
    simp only [Matrix.mul_apply] at hh
    simpa only [q,map_sub,map_sum,map_mul,MvPolynomial.eval_C,map_zero,heval,← ht] using
      sub_eq_zero.mpr hh
  have hh := congrArg (MvPolynomial.eval (fun _ : Fin 1 => z)) hq
  simp only [q,map_sub,map_sum,map_mul,MvPolynomial.eval_C,map_zero,heval] at hh
  exact sub_eq_zero.mp hh
