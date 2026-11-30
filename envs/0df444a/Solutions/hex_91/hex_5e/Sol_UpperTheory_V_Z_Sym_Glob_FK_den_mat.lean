-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.FK.den_mat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:31:04.406137+00:00
-- url     : https://prove2.me/submissions/04528f23-6ad8-4a48-acf9-c812cce91389

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_e2.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinKLoc
import Theorems.hex_a4.hex_48.Thm_UpperTheory_V_Z_Sym_Glob_FK_int_star
import Theorems.hex_bc.hex_4d.Thm_UpperTheory_V_Z_Sym_Glob_FK_int_mk
import Theorems.hex_e4.hex_6f.Thm_UpperTheory_V_Z_Sym_Glob_FK_shape_nat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob UpperTheory.V.Z.Sym.Glob.FK
open Matrix Loc
variable {K K' : Type} [Field K] [Field K'] {Δ : K}
variable (O : Type) [CommRing O] [Algebra O K]
namespace UpperTheory.V.Z.Sym.Glob.FK
theorem _root_.solution {c : ℕ} (hc0 : (c : K) ≠ 0) (hc : IsIntegral O ((c : K) * Δ)) (hd : ∀ x : K, ∃ n : ℕ, n ≠ 0 ∧ IsIntegral O ((n : K) * x))
    {m : Matrix (Fin 2) (Fin 2) (Lsq K Δ)} (h : Shape m) :
    ∃ n : ℕ, n ≠ 0 ∧ (n : Matrix (Fin 2) (Fin 2) (Lsq K Δ)) * m ∈ RL Δ O := by
  have one : ∀ x : Lsq K Δ, ∃ n : ℕ, n ≠ 0 ∧ IsIntegral O ((n : Lsq K Δ) * x) := by
    intro x
    obtain ⟨n1, hn1, h1⟩ := hd x.re
    obtain ⟨n2, hn2, h2⟩ := hd (x.im / c)
    refine ⟨n1 * n2, mul_ne_zero hn1 hn2, ?_⟩
    have e : ((n1 * n2 : ℕ) : Lsq K Δ) * x = ⟨n2 * (n1 * x.re), c * (n1 * (n2 * (x.im / c)))⟩ := by
      refine QuadraticAlgebra.ext ?_ ?_
      · simp; ring
      · simp; field_simp
    rw [e]
    exact int_mk O hc ((isIntegral_natCast n2).mul h1) ((isIntegral_natCast n1).mul h2)
  obtain ⟨na, hna, ha⟩ := one (m 0 0)
  obtain ⟨nb, hnb, hb⟩ := one (m 0 1)
  refine ⟨nb * na, mul_ne_zero hnb hna, shape_nat (nb * na) h, fun i j => ?_⟩
  have hA : IsIntegral O (((nb * na : ℕ) : Lsq K Δ) * m 0 0) := by
    rw [Nat.cast_mul, mul_assoc]; exact (isIntegral_natCast nb).mul ha
  have hB : IsIntegral O (((nb * na : ℕ) : Lsq K Δ) * m 0 1) := by
    rw [Nat.cast_mul, mul_comm (nb : Lsq K Δ), mul_assoc]; exact (isIntegral_natCast na).mul hb
  have st : ∀ x : Lsq K Δ, ((nb * na : ℕ) : Lsq K Δ) * star x = star (((nb * na : ℕ) : Lsq K Δ) * x) := by
    intro x; rw [star_mul, star_natCast, mul_comm]
  rw [← Matrix.diagonal_natCast', Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j
  · exact hA
  · exact hB
  · show IsIntegral O (((nb * na : ℕ) : Lsq K Δ) * m 1 0)
    rw [h.2, mul_neg, st]; exact (int_star O hB).neg
  · show IsIntegral O (((nb * na : ℕ) : Lsq K Δ) * m 1 1)
    rw [h.1, st]; exact int_star O hA
end UpperTheory.V.Z.Sym.Glob.FK
