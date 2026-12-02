-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.dim_quot_minimal_add_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:34:30.083887+00:00
-- url     : https://prove2.me/submissions/2bfb1649-1fc3-49aa-8a80-6fde08d77679

import Definitions.hex_83.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSuppA
import Definitions.hex_7a.hex_ce.Def_Lemmata_GeneralBFactTerForm_Imports
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Theorems.hex_90.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mvPolynomialInt_dimFormula


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open MvPolynomial
variable {σ : Type*} [Finite σ]
namespace ReciprocityTheory.ChartRestriction.G.Geo
theorem _root_.solution (P W : Ideal (MvPolynomial σ ℤ)) [P.IsPrime]
    (s : MvPolynomial σ ℤ) (hs : s ∉ P) (hW : W ∈ (P ⊔ Ideal.span {s}).minimalPrimes) :
    ringKrullDim (MvPolynomial σ ℤ ⧸ W) + 1 = ringKrullDim (MvPolynomial σ ℤ ⧸ P) := by
  have hWp : W.IsPrime := hW.1.1
  have hPW : P ≤ W := le_sup_left.trans hW.1.2
  have hsW : s ∈ W := hW.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self s))
  have hq : W.map (Ideal.Quotient.mk P) ∈
      (Ideal.span {Ideal.Quotient.mk P s}).minimalPrimes := by
    have e : Ideal.span {Ideal.Quotient.mk P s} = (Ideal.span {s}).map (Ideal.Quotient.mk P) := by
      rw [Ideal.map_span, Set.image_singleton]
    rw [e, Ideal.minimalPrimes_map_of_surjective Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      sup_comm]
    exact ⟨W, hW, rfl⟩
  have : (W.map (Ideal.Quotient.mk P)).IsPrime := hq.1.1
  have : (Ideal.span {Ideal.Quotient.mk P s}).IsPrincipal := ⟨⟨_, rfl⟩⟩
  have hh : (W.map (Ideal.Quotient.mk P)).height = 1 := by
    refine le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hq) ?_
    rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
    intro h0
    have : Ideal.Quotient.mk P s ∈ W.map (Ideal.Quotient.mk P) := Ideal.mem_map_of_mem _ hsW
    rw [h0, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
    exact hs this
  have key := mvPolynomialInt_dimFormula P W hPW
  rw [hh] at key
  exact_mod_cast key
end ReciprocityTheory.ChartRestriction.G.Geo
