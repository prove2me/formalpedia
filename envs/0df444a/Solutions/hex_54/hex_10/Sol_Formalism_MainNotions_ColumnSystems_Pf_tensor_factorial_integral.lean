-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.tensor_factorial_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:12:48.413139+00:00
-- url     : https://prove2.me/submissions/c782e24d-963e-4334-9c2d-c04dd70f837b

import Definitions.hex_33.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FTDefs
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Definitions.hex_b9.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FactorialExponentEqProd
import Theorems.hex_44.hex_78.Thm_Formalism_MainNotions_ColumnSystems_Pf_fact_multinomial_le
import Theorems.hex_7e.hex_d9.Thm_Formalism_MainNotions_ColumnSystems_Pf_pow_div_mem
import Theorems.hex_32.hex_2b.Thm_Formalism_MainNotions_ColumnSystems_Pf_factorial_exponent_eq_prod
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5a.hex_00.Thm_Formalism_MainNotions_G_GLWeightTheory_dvr_fraction_field_char_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (hp : p.Prime)
    (S : UniformizedDVR p O) {n' : ℕ} (m : ℕ) (TT : Finset (Fin n')) (aT bT : Fin n' → ℕ)
    (μ : (TT × Bool) × Fin (m + 1) →₀ ℕ) (hμ : ∀ x, multideg μ x = hhDegs TT aT bT x) :
    ∃ y : O, zTen (KK O) p m TT aT bT * (expFact μ : KK O) = algebraMap O (KK O) y := by
  classical
  have := dvr_fraction_field_char_zero hp S
  set M : ℕ := ∏ x : TT × Bool, Nat.multinomial Finset.univ (fun c : Fin (m + 1) => μ (x, c)) with hMdef
  have hM0 : M ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ => (Nat.multinomial_pos _ _).ne'
  have hEM : expFact μ * M = ∏ x : TT × Bool, (hhDegs TT aT bT x).factorial := by
    rw [factorial_exponent_eq_prod, hMdef, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [Nat.multinomial_spec, ← hμ x]
    rfl
  have hfac : M.factorization p ≤ kapZ p m TT aT bT := by
    rw [hMdef, Nat.factorization_prod (fun x _ => (Nat.multinomial_pos _ _).ne'), Finsupp.finsetSum_apply]
    unfold kapZ
    refine Finset.sum_le_sum fun x _ => ?_
    have := fact_multinomial_le p (Finset.univ : Finset (Fin (m + 1))) (fun c => μ (x, c))
    rw [Finset.card_univ, Fintype.card_fin] at this
    rw [← hμ x]
    exact this
  obtain ⟨y, hy⟩ := pow_div_mem hp S M _ hM0 hfac
  refine ⟨y, ?_⟩
  rw [← hy]
  unfold zTen
  have hE0 : (expFact μ : KK O) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    intro h0
    rw [h0, zero_mul] at hEM
    exact (Finset.prod_ne_zero_iff.2 fun x _ => Nat.factorial_ne_zero _) hEM.symm
  have hMK : (M : KK O) ≠ 0 := Nat.cast_ne_zero.2 hM0
  have hcast : (∏ x : TT × Bool, ((hhDegs TT aT bT x).factorial : KK O)) = (expFact μ : KK O) * (M : KK O) := by
    rw [← Nat.cast_mul, hEM]
    push_cast
    rfl
  rw [hcast]
  field_simp
end Formalism.MainNotions.ColumnSystems.Pf
