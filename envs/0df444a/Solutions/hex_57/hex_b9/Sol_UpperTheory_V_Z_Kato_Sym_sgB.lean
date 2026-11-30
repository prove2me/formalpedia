-- Prove2me | solution 1 for UpperTheory.V.Z.Kato.Sym.sgB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:14:36.368059+00:00
-- url     : https://prove2.me/submissions/0d826902-9575-4c98-b4ef-afee22190775

import Definitions.hex_ff.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_SymExOf
import Definitions.hex_ae.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_CycSpec
import Definitions.hex_2e.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_HolomorphicIntegrality_SgU
import Definitions.hex_bd.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitIndexAddIntVector
import Definitions.hex_88.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerSlActionRowVector
import Definitions.hex_43.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisActionSiegelUnitInTower
import Definitions.hex_52.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_SiegelAdmissibleToRat
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_63.hex_32.Thm_GlobalTheory_K4_isPrimitiveRoot_eOm
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_95.hex_ab.Thm_GlobalTheory_KZ_GalUnits_eps_eOm
import Theorems.hex_7b.hex_89.Thm_GlobalTheory_KZ_SiegelModel_sl_siegel
import Theorems.hex_2e.hex_2f.Thm_GlobalTheory_KZ_gal_siegel
import Theorems.hex_17.hex_f3.Thm_GlobalTheory_Sieg_Gal_Cj_congr
import Theorems.hex_00.hex_fe.Thm_GlobalTheory_Sieg_Gal_Rel_congr
import Theorems.hex_e4.hex_8a.Thm_GlobalTheory_Sieg_Per_isAdmissibleSmoothingFactor_add_intVector
import Theorems.hex_02.hex_4a.Thm_GlobalTheory_Sieg_Per_sg_add_int
import Theorems.hex_c3.hex_b4.Thm_UpperTheory_V_Z_Kato_Sym_KU_sgU
import Theorems.hex_53.hex_fd.Thm_UpperTheory_V_Z_Kato_Sym_lgB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub


section
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym
private theorem sieg_per {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} (X : Tower Ω ε) {c : ℕ} {x x' : Fin 2 → ℚ}
    (hx : GlobalTheory.Sieg.admitted c x) (h : ∀ i, ∃ j : ℤ, x' i = x i + j) : siegel X c x' = siegel X c x := by
  choose n hn using h
  have e : sgC c x' = sgC c x := by
    funext z
    rw [show x' = fun i => x i + n i from funext hn]
    exact GlobalTheory.Sieg.Per.sg_add_int c x n _ hx
  unfold siegel
  rw [e]
private theorem siegel_admissible_periodic {c : ℕ} {x x' : Fin 2 → ℚ}
    (hx : GlobalTheory.Sieg.admitted c x) (h : ∀ i, ∃ j : ℤ, x' i = x i + j) : GlobalTheory.Sieg.admitted c x' := by
  choose n hn using h
  rw [show x' = fun i => x i + n i from funext hn]
  exact GlobalTheory.Sieg.Per.isAdmissibleSmoothingFactor_add_intVector hx n
private theorem near {M : ℕ} (hM : 0 < M) (a : ℤ) (y : ZMod M) (h : (a : ZMod M) = y) :
    ∃ j : ℤ, (a : ℚ) / M = (y.val : ℚ) / M + j := by
  haveI : NeZero M := ⟨hM.ne'⟩
  have h1 : ((y.val : ℤ) : ZMod M) = (a : ZMod M) := by rw [h]; simp
  obtain ⟨j, hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
  refine ⟨j, ?_⟩
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have h2 : (a : ℚ) - (y.val : ℚ) = M * j := by exact_mod_cast hj
  field_simp
  linear_combination h2
private theorem siegel_admissible_to_rat {c M : ℕ} (hc : 1 < c) (h6 : Nat.Coprime c 6) (hM : 0 < M) (hcM : Nat.Coprime c M) {x : Row M}
    (hx : x ≠ 0) : GlobalTheory.Sieg.admitted c (toQ M x) := by
  haveI : NeZero M := ⟨hM.ne'⟩
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have key : ∀ i, (c : ℚ) * toQ M x i ∈ Set.range ((↑) : ℤ → ℚ) → x i = 0 := by
    rintro i ⟨j, hj⟩
    have h1 : (j : ℚ) * M = c * ((x i).val : ℚ) := by
      rw [hj]; unfold toQ; field_simp
    have h2 : j * (M : ℤ) = (c : ℤ) * ((x i).val : ℤ) := by exact_mod_cast h1
    have h3 : (c : ZMod M) * x i = 0 := by
      have := congrArg (Int.cast : ℤ → ZMod M) h2
      simpa using this.symm
    exact ((ZMod.isUnit_iff_coprime c M).2 hcM).mul_right_eq_zero.1 h3
  refine ⟨hc, h6, fun h => hx ?_⟩
  funext i
  fin_cases i
  · exact key 0 h.1
  · exact key 1 h.2
end

set_option autoImplicit false
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym
namespace UpperTheory.V.Z.Kato.Sym
theorem _root_.solution :
    UpperTheory.V.Z.Kato.Sym.SgB := by
  intro Ω _ _ _ ε X c M hc h6 hM hcM x hx
  haveI : NeZero M := ⟨hM.ne'⟩
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  have hA := siegel_admissible_to_rat hc h6 hM hcM hx
  refine ⟨KU.sgU Ω ε X c _ hA, fun γ => ?_, fun s => ?_, fun x' h => sieg_per X hA h⟩
  · unfold sg
    rw [SiegelSL.sl_siegel Ω ε X c _ γ hA]
    have hn : ∀ i, ∃ j : ℤ, GlobalTheory.Sieg.act (toQ M x) γ i = toQ M (rt x γ) i + j := by
      intro i
      obtain ⟨j, hj⟩ := near hM (∑ k, ((x k).val : ℤ) * (γ : Matrix (Fin 2) (Fin 2) ℤ) k i) (rt x γ i)
        (by simp [rt, Matrix.vecMul, dotProduct])
      refine ⟨j, ?_⟩
      unfold toQ
      rw [← hj]
      simp only [GlobalTheory.Sieg.act, Fin.sum_univ_two]
      push_cast
      ring
    have hne : rt x γ ≠ 0 := by
      intro h0
      apply hx
      have : rt (rt x γ) γ⁻¹ = x := by
        unfold rt
        rw [Matrix.vecMul_vecMul, ← Matrix.map_mul, ← Matrix.SpecialLinearGroup.coe_mul]
        simp
      rw [← this, h0]
      simp [rt]
    exact sieg_per X (siegel_admissible_to_rat hc h6 hM hcM hne) hn
  · obtain ⟨-, -, -, -, -, -, hL⟩ := lgB Ω ε X M hM
    have h0 : IsPrimitiveRoot (eOm ε (1 / (M : ℚ))) M := isPrimitiveRoot_eOm ε hM.ne'
    have hs : s (eOm ε (1 / M)) = eOm ε (((cyc M s).val : ℕ) / M) := by
      rw [(hL s s).2.2 _ h0.pow_eq_one]
      apply ε.injective
      rw [map_pow, GalUnits.eps_eOm, GalUnits.eps_eOm]
      unfold GlobalTheory.Sieg.ee
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hu : cyc M s⁻¹ * cyc M s = 1 := by
      rw [← (hL s⁻¹ s).1, inv_mul_cancel, (hL s s).2.1]
    have hne : gr M s x ≠ 0 := by
      intro h
      apply hx
      have a0 : x 0 = 0 := by simpa [gr] using congrFun h 0
      have a1 : cyc M s * x 1 = 0 := by simpa only [gr, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] using congrFun h 1
      have a2 : x 1 = 0 := by rw [← one_mul (x 1), ← hu, mul_assoc, a1, mul_zero]
      funext i
      fin_cases i
      · exact a0
      · exact a2
    have hB := siegel_admissible_to_rat hc h6 hM hcM hne
    have e1 : toQ M x = ![((x 0).val : ℚ) / M, ((x 1).val : ℚ) / M] := by
      funext i; fin_cases i <;> rfl
    have hn : ∀ i, ∃ j : ℤ, (![((x 0).val : ℚ) / M, (((cyc M s).val * (x 1).val : ℕ) : ℚ) / M] : Fin 2 → ℚ) i =
        toQ M (gr M s x) i + j := by
      intro i
      fin_cases i
      · exact ⟨0, by simp [toQ, gr]⟩
      · obtain ⟨j, hj⟩ := near hM (((cyc M s).val * (x 1).val : ℕ) : ℤ) (cyc M s * x 1) (by simp)
        exact ⟨j, by simpa [toQ, gr] using hj⟩
    unfold sg
    rw [← sieg_per X hB hn, e1]
    exact gal_siegel Ω ε X c M _ _ _ s hM (ZMod.val_lt _) hs (e1 ▸ hA) (siegel_admissible_periodic hB hn)
end UpperTheory.V.Z.Kato.Sym
