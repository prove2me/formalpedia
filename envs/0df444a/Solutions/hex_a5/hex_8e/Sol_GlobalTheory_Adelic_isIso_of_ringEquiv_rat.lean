-- Prove2me | solution 1 for GlobalTheory.Adelic.isIso_of_ringEquiv_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:14:16.270487+00:00
-- url     : https://prove2.me/submissions/ae2ba339-093e-480e-a805-e99a131de8ff

import Mathlib
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_5d.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerConstantCoeffEqSpan
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Adelic
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ChowHt GlobalTheory.ProjSpace
namespace GlobalTheory.Adelic
theorem _root_.solution {Z : Scheme.{0}} [IsAffine Z] (f : Z ⟶ Sp ℚ) (e : Γ(Z, ⊤) ≃+* ℚ) : IsIso f := by
  have h : f = Z.isoSpec.hom ≫ Spec.map e.symm.toCommRingCatIso.hom := by
    refine ext_of_isAffine ((cancel_epi (Scheme.ΓSpecIso (.of ℚ)).inv).1 (CommRingCat.hom_ext ?_))
    exact Subsingleton.elim (α := ℚ →+* _) _ _
  rw [h]
  infer_instance
end GlobalTheory.Adelic
