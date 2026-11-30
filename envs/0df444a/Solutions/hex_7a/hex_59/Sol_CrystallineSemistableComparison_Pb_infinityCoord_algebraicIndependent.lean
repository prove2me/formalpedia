-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.infinityCoord_algebraicIndependent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:30:34.184252+00:00
-- url     : https://prove2.me/submissions/4ddbb504-a0d7-414d-9742-91ae0c0cb5c0

import Mathlib
import Definitions.hex_30.hex_f7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_SeamDefs
import Definitions.hex_c1.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_InfinityCoordAlgebraicIndependent
import Theorems.hex_49.hex_cb.Thm_CrystallineSemistableComparison_Pb_infinityCoord_monomial_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {n : ℕ}
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution (t : Fin (n + 1) → Rˣ) (ht : AlgebraicIndependent K fun k => (t k : R)) :
    Function.Injective (MvPolynomial.aeval fun k => (u0 t k : R) : MvPolynomial (Fin (n + 1)) K →ₐ[K] R) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro f hf
  set N := f.totalDegree
  let deg : (Fin (n + 1) →₀ ℕ) → ℕ := fun α => ∑ i, α i
  have hdeg : ∀ α ∈ f.support, deg α ≤ N := by
    intro α hα
    have := MvPolynomial.le_totalDegree hα
    refine le_trans (le_of_eq ?_) this
    simp only [deg]
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  let h : (Fin (n + 1) →₀ ℕ) → (Fin (n + 1) →₀ ℕ) := fun α =>
    Finsupp.equivFunOnFinite.symm (Fin.cons (N - deg α) (fun j => α j.succ))
  have hinj : ∀ α ∈ f.support, ∀ β ∈ f.support, h α = h β → α = β := by
    intro α hα β hβ hab
    have h0 := DFunLike.congr_fun hab 0
    have hs : ∀ j : Fin n, α j.succ = β j.succ := fun j => by
      simpa [h] using DFunLike.congr_fun hab j.succ
    simp only [h, deg, Fin.sum_univ_succ] at h0
    rw [Finsupp.coe_equivFunOnFinite_symm, Finsupp.coe_equivFunOnFinite_symm, Fin.cons_zero, Fin.cons_zero] at h0
    have ha := hdeg α hα; have hb := hdeg β hβ
    simp only [deg, Fin.sum_univ_succ] at ha hb
    have hsum : ∑ j : Fin n, α j.succ = ∑ j : Fin n, β j.succ := Finset.sum_congr rfl fun j _ => hs j
    ext i
    induction i using Fin.cases with
    | zero => omega
    | succ j => exact hs j
  let g : MvPolynomial (Fin (n + 1)) K := ∑ α ∈ f.support, MvPolynomial.monomial (h α) (f.coeff α)
  have hu : ∀ α : Fin (n + 1) →₀ ℕ, MvPolynomial.aeval (fun k => (u0 t k : R)) (MvPolynomial.monomial α (1 : K)) =
      ∏ i, (u0 t i : R) ^ α i := fun α => by
    rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have htm : ∀ α : Fin (n + 1) →₀ ℕ, MvPolynomial.aeval (fun k => (t k : R)) (MvPolynomial.monomial α (1 : K)) =
      ∏ i, (t i : R) ^ α i := fun α => by
    rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have hg : MvPolynomial.aeval (fun k => (t k : R)) g = (t 0 : R) ^ N * MvPolynomial.aeval (fun k => (u0 t k : R)) f := by
    conv_rhs => rw [← MvPolynomial.support_sum_monomial_coeff f]
    simp only [g, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [← mul_one (f.coeff α), ← smul_eq_mul, ← MvPolynomial.smul_monomial, ← MvPolynomial.smul_monomial,
      map_smul, map_smul, hu, htm, mul_smul_comm, infinityCoord_monomial_eq t N α (hdeg α hα)]
    rfl
  rw [hf, mul_zero] at hg
  have hg0 : g = 0 := ht (hg.trans (map_zero _).symm)
  ext β
  rw [MvPolynomial.coeff_zero]
  by_contra hβ
  have hβ' : β ∈ f.support := MvPolynomial.mem_support_iff.2 hβ
  have := congrArg (MvPolynomial.coeff (h β)) hg0
  rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum, Finset.sum_eq_single β] at this
  · rw [MvPolynomial.coeff_monomial, if_pos rfl] at this
    exact hβ this
  · intro α hα hne
    rw [MvPolynomial.coeff_monomial, if_neg (fun e => hne (hinj α hα β hβ' e))]
  · intro hn; exact absurd hβ' hn
end CrystallineSemistableComparison.Pb
