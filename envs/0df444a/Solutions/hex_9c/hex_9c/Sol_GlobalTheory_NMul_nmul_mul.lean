-- Prove2me | solution 1 for GlobalTheory.NMul.nmul_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T19:48:41.74693+00:00
-- url     : https://prove2.me/submissions/f6585603-bf6d-4a17-baa4-597620ed0eb2

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_cf.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawPointsCommMonoidSubstHomStatement
import Definitions.hex_ae.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawNatMultipleAddMulLaws
import Theorems.hex_d4.hex_98.Thm_P2M_GlobalTheory_NMul_nmul_zero__a5ff7b987f72
import Theorems.hex_2d.hex_8b.Thm_P2M_GlobalTheory_NMul_nmul_succ__f5bda55ff301
import Theorems.hex_e4.hex_11.Thm_GlobalTheory_NMul_nmul_const
import Theorems.hex_70.hex_43.Thm_GlobalTheory_NMul_nmul_add
import Theorems.hex_fc.hex_12.Thm_GlobalTheory_T_formalGroupLaw_points_commMonoid_subst_hom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NMul
variable {R : Type} [CommRing R] {d : ℕ}
namespace GlobalTheory.NMul
theorem _root_.solution (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R) (hμ : IsLaw μ) (m n : ℕ) :
    ∀ i, nmul μ (m * n) i = subst (nmul μ n) (nmul μ m i) := by
  have ha : HasSubst (nmul μ n) := hasSubst_of_constantCoeff_zero (nmul_const μ hμ n)
  induction m with
  | zero =>
    intro i
    rw [Nat.zero_mul, nmul_zero']
    exact (map_zero (substAlgHom (R := R) ha)).symm.trans (by rw [coe_substAlgHom])
  | succ m ih =>
    intro i
    rw [Nat.succ_mul, nmul_add μ hμ, nmul_succ']
    rw [(GlobalTheory.T.formalGroupLaw_points_commMonoid_subst_hom R d μ hμ (Fin d) (nmul μ m) (fun i => X i) (fun _ => 0)
      (nmul_const μ hμ m) (fun i => constantCoeff_X i) (fun _ => map_zero _)).2.2.2.2
      (Fin d) (nmul μ n) (nmul_const μ hμ n) i]
    have e1 : (fun j => subst (nmul μ n) (nmul μ m j)) = nmul μ (m * n) := funext fun j => (ih j).symm
    have e2 : (fun j => subst (nmul μ n) ((X j : MvPowerSeries (Fin d) R))) = nmul μ n :=
      funext fun j => subst_X ha j
    rw [e1, e2]
end GlobalTheory.NMul
