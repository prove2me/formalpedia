-- Prove2me | solution 1 for P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_SCoA_hasFDerivAt_eval__a86f7ea82372
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:15:20.617439+00:00
-- url     : https://prove2.me/submissions/7cc510a7-0be1-4ae0-8bbe-60ac80eda39f

import Mathlib
import Definitions.hex_60.hex_06.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfA
import Theorems.hex_c4.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_SCoA_hasFDerivAt_mv
import Theorems.hex_db.hex_dc.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_SCoA_xTerm_add
import Theorems.hex_a9.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_SCoA_xTerm_monomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.SCoA
open MvPolynomial
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {ι : Type*} [Fintype ι]
  {K : Type*} [CommSemiring K] (σ : K →+* ℂ)
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.SCoA
theorem _root_.solution (P : Polynomial (MvPolynomial ι K)) {h : V → ι → ℂ} {g : V → ℂ} {z0 : V}
    {Dh : ι → V →L[ℂ] ℂ} {Dg : V →L[ℂ] ℂ}
    (hh : ∀ i, HasFDerivAt (fun z => h z i) (Dh i) z0) (hg : HasFDerivAt g Dg z0) :
    HasFDerivAt (fun z => P.eval₂ (eval₂Hom σ (h z)) (g z))
      ((Polynomial.derivative P).eval₂ (eval₂Hom σ (h z0)) (g z0) • Dg +
        ∑ i, xTerm (eval₂Hom σ (h z0)) (g z0) i P • Dh i) z0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval₂_add]
    refine (hp.add hq).congr_fderiv ?_
    simp only [map_add, Polynomial.eval₂_add, xTerm_add, add_smul, Finset.sum_add_distrib]
    abel
  | monomial n c =>
    simp only [Polynomial.eval₂_monomial]
    refine ((hasFDerivAt_mv σ c hh).mul (hg.pow n)).congr_fderiv ?_
    simp only [Polynomial.derivative_monomial, xTerm_monomial, Polynomial.eval₂_monomial, coe_eval₂Hom,
      Finset.smul_sum, smul_smul, map_mul, map_natCast, nsmul_eq_mul]
    congr 1
    · congr 1; ring
    · exact Finset.sum_congr rfl fun b _ => by rw [mul_comm]
end ReciprocityTheory.ChartRestriction.G.AR.Up.SCoA
