-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.DimF.specialFibre_dim_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:43:47.011029+00:00
-- url     : https://prove2.me/submissions/a66ce926-5a66-42cc-b47b-becef9f06439

import Definitions.hex_78.hex_5b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSuppAC
import Definitions.hex_e8.hex_8e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodA
import Definitions.hex_ac.hex_1c.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_IsCMOfIsRegularLocalRing
import Definitions.hex_ce.hex_6a.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_RingKrullDimLocalizationQuotientEqHeight
import Definitions.hex_cf.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSuppAB
import Theorems.hex_73.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_DimF_finiteRingKrullDim_mvPolynomialInt_quot
import Theorems.hex_68.hex_cc.Thm_ReciprocityTheory_ChartRestriction_G_Geo_DimF_height_eq_of_isMaximal_mvPolynomial_int
import Theorems.hex_88.hex_2f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_DimF_height_eq_height_add_of_isRegularRing
import Theorems.hex_8b.hex_2f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_DimF_le_add_one_of_add_eq
import Theorems.hex_7d.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_DimF_dim_quot_add_height
import Theorems.hex_d9.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Geo_int_isJacobsonRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.DimF
namespace ReciprocityTheory.ChartRestriction.G.Geo.DimF
theorem _root_.solution {σ : Type*} [Finite σ] (P : Ideal (MvPolynomial σ ℤ)) [P.IsPrime]
    (hP : P.comap MvPolynomial.C = ⊥) (ℓ : ℤ) (hℓ : Prime ℓ)
    (q : Ideal (MvPolynomial σ ℤ ⧸ P))
    (hq : q ∈ (Ideal.span {((ℓ : ℤ) : MvPolynomial σ ℤ ⧸ P)}).minimalPrimes) :
    ringKrullDim (MvPolynomial σ ℤ ⧸ P) ≤ ringKrullDim ((MvPolynomial σ ℤ ⧸ P) ⧸ q) + 1 := by
  have hqp : q.IsPrime := hq.1.1
  obtain ⟨Q, hQdef⟩ : ∃ Q : Ideal (MvPolynomial σ ℤ), Q = q.comap (Ideal.Quotient.mk P) := ⟨_, rfl⟩
  have hQp : Q.IsPrime := hQdef ▸ Ideal.comap_isPrime _ _
  have hPQ : P ≤ Q := fun x hx => by
    rw [hQdef, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact q.zero_mem
  have hQq : Q.map (Ideal.Quotient.mk P) = q := by
    rw [hQdef]; exact Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective q

  have : (Ideal.span {((ℓ : ℤ) : MvPolynomial σ ℤ ⧸ P)}).IsPrincipal := ⟨⟨_, rfl⟩⟩
  have hq1 : q.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ q hq

  have hcat := height_eq_height_add_of_isRegularRing P Q hPQ
  rw [hQq] at hcat

  have := int_isJacobsonRing
  have hfin : FiniteRingKrullDim (MvPolynomial σ ℤ) := by
    have h0 := finiteRingKrullDim_mvPolynomialInt_quot (⊥ : Ideal (MvPolynomial σ ℤ))
    rw [finiteRingKrullDim_iff_ne_bot_and_top] at h0 ⊢
    rwa [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot (MvPolynomial σ ℤ))] at h0
  have hdP := dim_quot_add_height height_eq_of_isMaximal_mvPolynomial_int P
  have hdQ := dim_quot_add_height height_eq_of_isMaximal_mvPolynomial_int Q
  rw [hcat] at hdQ
  have hAq : ringKrullDim ((MvPolynomial σ ℤ ⧸ P) ⧸ Q.map (Ideal.Quotient.mk P)) =
      ringKrullDim (MvPolynomial σ ℤ ⧸ Q) :=
    ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hPQ)
  rw [hQq] at hAq
  rw [hAq]
  exact le_add_one_of_add_eq _ _ _ _ _ Ideal.height_ne_top_of_isPrime hq1
    (ne_bot_of_le_ne_bot (by simp) ringKrullDim_nonneg_of_nontrivial)
    (ne_bot_of_le_ne_bot (by simp) ringKrullDim_nonneg_of_nontrivial) ringKrullDim_ne_top hdP hdQ
end ReciprocityTheory.ChartRestriction.G.Geo.DimF
