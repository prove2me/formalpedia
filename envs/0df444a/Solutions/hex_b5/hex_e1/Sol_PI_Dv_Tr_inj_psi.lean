-- Prove2me | solution 1 for PI.Dv.Tr.inj_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:19:04.967539+00:00
-- url     : https://prove2.me/submissions/cb940e10-81fa-4938-b146-2454cf00da62

import Mathlib
import Definitions.hex_8f.hex_89.Def_Formalism_PeriodIntegrals_DivisionRowsRationalLattice
import Definitions.hex_46.hex_cb.Def_Formalism_HarderNarasimhan_FinalCor
import Definitions.hex_e8.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_TraceFormulaOfRankDegree
import Definitions.hex_ba.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_ESMulESOfNeZero
import Definitions.hex_be.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_CharacteristicPolynomialCompatibility
import Definitions.hex_f7.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_NormAtAddLe
import Definitions.hex_b4.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_DegGeOfInj
import Definitions.hex_85.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_FgOfLeL
import Definitions.hex_4e.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_DegTop
import Definitions.hex_25.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_RankIdentity
import Definitions.hex_9f.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_PerSAlg
import Definitions.hex_d0.hex_1d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_MemRangeIdem
import Theorems.hex_05.hex_2f.Thm_PI_Dv_Tr_mem_range_idem
import Theorems.hex_f6.hex_0f.Thm_PI_Dv_Tr_key_scalar
import Theorems.hex_27.hex_64.Thm_PI_Dv_Tr_inj_phi
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_aa.hex_87.Thm_PI_Dv_Tr_eS_comm
import Theorems.hex_49.hex_a8.Thm_PI_Dv_Tr_eS_idem
import Theorems.hex_e4.hex_2c.Thm_PI_Dv_Tr_eps_idem
import Theorems.hex_13.hex_08.Thm_PI_Dv_Tr_finrank_range_eps_mul_eS_eq_nS_mul
import Theorems.hex_f5.hex_29.Thm_PI_Dv_Tr_mul_idem
import Theorems.hex_6d.hex_a4.Thm_PI_Dv_Tr_unit_vec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open PI PI.Dv PI.Dv.Tr
open PI.Dv Module NumberField
variable {K : Type} [Field K] [CharZero K] {G : Type} [Group G] [Fintype G]
variable (T : GoodSet K G) (s : T.S) (P0 P : Pair K G) (cB : MonoidAlgebra K G → K)
  (g h : Fin (nS T P s) → G)
  (hlift : ∀ a, eps P0 * a * eps P0 * eS T s = cB a • (eps P0 * eS T s))
  {V : Type} [AddCommGroup V] [Module K V] (ρ : Representation K G V)
include hlift
namespace PI.Dv.Tr
theorem _root_.solution (hM : M1 T P0) [FiniteDimensional K V]
    (hN : IsUnit (Matrix.of fun j i => cB (MonoidAlgebra.of K G (h j) * eps P * MonoidAlgebra.of K G (g i))))
    (x : V) (hx : x ∈ LinearMap.range (ρ.asAlgebraHom (eps P * eS T s)))
    (h0 : ∀ j, ρ.asAlgebraHom (eps P0 * MonoidAlgebra.of K G (h j)) x = 0) : x = 0 := by
  classical
  set E0 := ρ.asAlgebraHom (eps P0 * eS T s) with hE0
  set Ep := ρ.asAlgebraHom (eps P * eS T s) with hEp
  have hidem : ∀ Q : Pair K G, ρ.asAlgebraHom (eps Q * eS T s) * ρ.asAlgebraHom (eps Q * eS T s) =
      ρ.asAlgebraHom (eps Q * eS T s) := fun Q => by
    rw [← map_mul, mul_idem (eps_idem Q) (eS_idem T s) (eS_comm T s (eps Q)).symm]
  have he : ∀ y ∈ LinearMap.range E0, ρ.asAlgebraHom (eS T s) y = y := by
    rintro _ ⟨z, rfl⟩
    rw [hE0, ← Module.End.mul_apply, ← map_mul, ← mul_assoc, ← eS_comm, mul_assoc, eS_idem]
  have hmemΦ : ∀ (y : Fin (nS T P s) → LinearMap.range E0),
      ∑ i, ρ.asAlgebraHom (eps P * MonoidAlgebra.of K G (g i)) ((y i : LinearMap.range E0) : V) ∈
        LinearMap.range Ep := by
    intro y
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [mem_range_idem Ep (hidem P)]
    conv_rhs => rw [← he _ (y i).2]
    rw [hEp, ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
    congr 2
    calc eps P * eS T s * (eps P * MonoidAlgebra.of K G (g i))
        = eps P * ((eps P * MonoidAlgebra.of K G (g i)) * eS T s) := by rw [mul_assoc, eS_comm]
      _ = (eps P * eps P) * MonoidAlgebra.of K G (g i) * eS T s := by simp only [mul_assoc]
      _ = eps P * MonoidAlgebra.of K G (g i) * eS T s := by rw [eps_idem]
  let Φ : (Fin (nS T P s) → LinearMap.range E0) →ₗ[K] LinearMap.range Ep :=
    { toFun := fun y => ⟨_, hmemΦ y⟩
      map_add' := by
        intro y z; apply Subtype.ext
        simp [Finset.sum_add_distrib]
      map_smul' := by
        intro c y; apply Subtype.ext
        simp [Finset.smul_sum] }
  have hΦinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have h1 := congrArg Subtype.val hy
    have := inj_phi T s P0 P cB g h hlift ρ hN (fun i => ((y i : LinearMap.range E0) : V))
      (fun i => (y i).2) h1
    funext i
    apply Subtype.ext
    exact congrFun this i
  have hdim : finrank K (Fin (nS T P s) → LinearMap.range E0) = finrank K (LinearMap.range Ep) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hEp,
      finrank_range_eps_mul_eS_eq_nS_mul T P0 P hM ρ s]
  have hΦsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hΦinj
  obtain ⟨y, hy⟩ := hΦsurj ⟨x, hx⟩
  have hxy : x = ∑ i, ρ.asAlgebraHom (eps P * MonoidAlgebra.of K G (g i)) ((y i : LinearMap.range E0) : V) :=
    (congrArg Subtype.val hy).symm
  have hsum0 : ∑ i, ρ.asAlgebraHom (eps P * MonoidAlgebra.of K G (g i)) ((y i : LinearMap.range E0) : V) = 0 := by

    have hz : (fun i => ((y i : LinearMap.range E0) : V)) = 0 := by
      apply unit_vec _ hN
      intro j
      have := h0 j
      rw [hxy, map_sum] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Module.End.mul_apply, ← map_mul,
        show eps P0 * MonoidAlgebra.of K G (h j) * (eps P * MonoidAlgebra.of K G (g i)) =
          eps P0 * (MonoidAlgebra.of K G (h j) * eps P * MonoidAlgebra.of K G (g i)) by simp only [mul_assoc],
        key_scalar T s P0 cB hlift ρ _ _ (y i).2]
      rfl
    have hzi : ∀ i, ((y i : LinearMap.range E0) : V) = 0 := fun i => congrFun hz i
    simp only [hzi, map_zero, Finset.sum_const_zero]
  rw [hxy, hsum0]
end PI.Dv.Tr
