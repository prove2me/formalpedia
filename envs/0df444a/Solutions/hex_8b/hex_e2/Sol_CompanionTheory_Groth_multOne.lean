-- Prove2me | solution 1 for CompanionTheory.Groth.multOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T08:39:54.48149+00:00
-- url     : https://prove2.me/submissions/09e0f28f-4fba-4599-ad30-a3142fa77794

import Definitions.hex_f2.hex_fc.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ProdList
import Definitions.hex_34.hex_e5.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_BernsteinZelevinsky_TopAdm
import Mathlib
import Definitions.hex_b5.hex_65.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ContragredientProductIrreducibleImports
import Definitions.hex_32.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CanonicalSegmentsReverseOrderedStatement
import Definitions.hex_6d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCanonicalSegmentOrderStatement
import Definitions.hex_30.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReverseOrderedProductPermEquivStatement
import Definitions.hex_6b.hex_1d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_GlobalTheory_BernsteinZelevinskyFiniteness
import Definitions.hex_e6.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CanonicalProductEquivMultiplicityOneStatement
import Definitions.hex_ff.hex_6d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetMultiplicityPosImports
import Definitions.hex_fb.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityOfEquivStatement
import Definitions.hex_33.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleFiniteLengthStatement
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_6e.hex_54.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_MultOne
import Theorems.hex_44.hex_be.Thm_CompanionTheory_Groth_GrothendieckSingleMultiplication_foldr_perm
import Theorems.hex_12.hex_53.Thm_CompanionTheory_Groth_GrothendieckSingleMultiplication_jordan_holder_mult_eq_of_class
import Theorems.hex_1f.hex_83.Thm_CompanionTheory_Groth_GrothendieckSingleMultiplication_ofFn_perm
import Theorems.hex_fa.hex_f2.Thm_CompanionTheory_Groth_GrothendieckSingleMultiplication_jhMult_rev_le_one
import Theorems.hex_03.hex_cf.Thm_CompanionTheory_Tls2_BZGL_irreducibleAdmissibleGL_top
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_3c.hex_b2.Thm_GlobalTheory_JHMult_jhMult_ne_zero_iff
import Theorems.hex_9e.hex_93.Thm_GlobalTheory_LocGL_IsCosocle_isSubquotient
import Theorems.hex_a1.hex_f7.Thm_GlobalTheory_LocGL_IsSocle_isSubquotient
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_OneFunctional_Iso_symm
import Theorems.hex_b7.hex_75.Thm_GlobalTheory_ProdReorder_Commutes_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_86.hex_b6.Thm_GlobalTheory_T_product_irreducible_finite_length


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M Zc.Cos
set_option synthInstance.maxHeartbeats 400000
open CompanionTheory CompanionTheory.Groth
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open GrothendieckSingleMultiplication
variable (k)
namespace CompanionTheory.Groth
theorem _root_.solution (c : Cls k) (_hm : MulCls k) (ha : Assoc k) (hc : Comm k) (_h1 : One k) (hl : ProdList k) :
    MultOne k := by
  intro 𝔪 h x y hd hx hy
  have hA := CompanionTheory.Tls2.BZGL.irreducibleAdmissibleGL_top
  obtain ⟨Δ, ⟨hΔm, hΔo⟩, hΔL⟩ := hx
  have hdr : ∑ a, (x (Fin.rev a)).1 = y.1 := by
    rw [← hd]; exact Equiv.sum_comp Fin.revPerm (fun a => (x a).1)
  have hsoc : IsSocle (IrrGL.rep y) (prodIrr (x ∘ Fin.rev) hdr) :=
    by have hs := c.soc; unfold LSocleGL at hs; exact hs 𝔪 h y.1 x hdr ⟨Δ, ⟨hΔm, hΔo⟩, hΔL⟩ (IrrGL.rep y) hy
  have hcl : cl0 (prodIrr x hd) = cl0 (prodIrr (x ∘ Fin.rev) hdr) := by
    rw [hl h y.1 x hd, hl h y.1 (x ∘ Fin.rev) hdr]
    exact foldr_perm ha hc (ofFn_perm x Fin.revPerm).symm _
  rw [jordan_holder_mult_eq_of_class y _ _ (GlobalTheory.T.product_irreducible_finite_length hA x hd) (GlobalTheory.T.product_irreducible_finite_length hA (x ∘ Fin.rev) hdr) hcl]
  exact le_antisymm (jhMult_rev_le_one c 𝔪 x y Δ hΔo hΔL hdr hsoc)
    (Order.one_le_iff_ne_zero.2 (jhMult_ne_zero_iff.2 hsoc.isSubquotient))
end CompanionTheory.Groth
