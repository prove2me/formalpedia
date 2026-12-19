-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.BW.Lnk.tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T01:44:31.839922+00:00
-- url     : https://prove2.me/submissions/419e2e28-bf6b-4263-8f55-049b5edb7b36

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_2f.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_UmgOps
import Definitions.hex_47.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_SliceBound
import Definitions.hex_48.hex_b3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_SliceUmg
import Definitions.hex_33.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_DatCons
import Theorems.hex_e2.hex_8d.Thm_UpperTheory_ConvolutionTheory_BW_Umg_tr
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_c1.hex_00.Thm_GlobalTheory_ULie_Before_trans
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr
import Theorems.hex_c6.hex_5b.Thm_UpperTheory_ConvolutionTheory_BW_sliceUmg
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction UpperTheory.V.Cm
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.BW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {S : Set (Pl E)} {n r s : ℕ}
variable {b : Blo S r}
open UpperTheory.ConvolutionTheory.BW.Lnk
variable {X X' : Module.End ℂ (Sm E (r + s))} {Y Y' : Module.End ℂ (Sm E s)}
namespace UpperTheory.ConvolutionTheory.BW.Lnk
theorem _root_.solution (g : GA E s) : Lnk b (rt E (r + s) (lev (Ad E) r s (1, g))) (rt E s g) := fun t φ ψ hφ e => by
  obtain ⟨ψ', h1, -, -, h2, -⟩ := sliceUmg E S r s b t φ hφ
  obtain rfl : ψ = ψ' := Subtype.ext (e.trans h1.symm)
  exact ⟨hφ.tr _, h2 g⟩
end UpperTheory.ConvolutionTheory.BW.Lnk
