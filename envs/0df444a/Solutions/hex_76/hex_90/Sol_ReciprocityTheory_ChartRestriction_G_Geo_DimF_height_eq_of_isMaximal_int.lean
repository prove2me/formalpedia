-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.DimF.height_eq_of_isMaximal_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T12:31:50.05168+00:00
-- url     : https://prove2.me/submissions/3d4d9d99-4b7e-4822-bfee-3938de8765bc

import Definitions.hex_78.hex_5b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSuppAC
import Definitions.hex_e8.hex_8e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodA
import Definitions.hex_ac.hex_1c.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_IsCMOfIsRegularLocalRing
import Definitions.hex_ce.hex_6a.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_RingKrullDimLocalizationQuotientEqHeight
import Definitions.hex_cf.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSuppAB
import Theorems.hex_6e.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_Geo_DimF_height_eq_of_isMaximal_of_intCast_eq_zero
import Theorems.hex_27.hex_ff.Thm_ReciprocityTheory_ChartRestriction_G_Geo_DimF_height_eq_of_isMaximal_int_charZero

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
theorem _root_.solution {σ : Type*} [Finite σ] (P : Ideal (MvPolynomial σ ℤ))
    [P.IsPrime] (M N : Ideal (MvPolynomial σ ℤ ⧸ P)) (hM : M.IsMaximal) (hN : N.IsMaximal) :
    M.height = N.height := by
  by_cases hP : P.comap MvPolynomial.C = ⊥
  · have h1 := height_eq_of_isMaximal_int_charZero P hP M hM
    have h2 := height_eq_of_isMaximal_int_charZero P hP N hN
    exact_mod_cast h1.trans h2.symm
  · obtain ⟨n, hnP, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
    have hq : Algebra.FiniteType ℤ (MvPolynomial σ ℤ ⧸ P) := by
      first
        | infer_instance
        | exact Algebra.FiniteType.of_surjective inferInstance (Ideal.Quotient.mkₐ ℤ P)
            (Ideal.Quotient.mkₐ_surjective ℤ P)
    refine @height_eq_of_isMaximal_of_intCast_eq_zero _ _ _ ?_ n hn0 ?_ M N hM hN
    · first
        | exact hq
        | (convert hq using 1 <;> first
            | exact Subsingleton.elim _ _
            | exact Algebra.algebra_ext _ _ fun r => (eq_intCast _ r).trans (eq_intCast _ r).symm)
    have e1 : (MvPolynomial.C n : MvPolynomial σ ℤ) = (n : MvPolynomial σ ℤ) := eq_intCast MvPolynomial.C n
    have e2 : ((n : ℤ) : MvPolynomial σ ℤ ⧸ P) = Ideal.Quotient.mk P (n : MvPolynomial σ ℤ) :=
      (map_intCast _ n).symm
    rw [e2, Ideal.Quotient.eq_zero_iff_mem, ← e1]
    exact hnP
end ReciprocityTheory.ChartRestriction.G.Geo.DimF
