-- Prove2me | solution 1 for GlobalTheory.FockInclAct.polIncl_pderiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:55:53.137986+00:00
-- url     : https://prove2.me/submissions/83445884-8fd1-4019-a1e9-82b2444373da

import Mathlib
import Definitions.hex_81.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IncMatTransposeConjTranspose
import Definitions.hex_14.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialInclusionFockActionComm
import Theorems.hex_55.hex_c9.Thm_GlobalTheory_FockInclAct_skipLine_injective
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.FockIncl GlobalTheory.FockInclK
noncomputable section
open GlobalTheory GlobalTheory.FockInclAct
variable {P Q R S : ℕ} (r₀ : Fin (R + 1)) (s₀ : Fin (S + 1))
namespace GlobalTheory.FockInclAct
theorem _root_.solution (a : Ix P Q) (c : Ix R S) (f : Pol P Q R S) :
    polIncl P Q r₀ s₀ (MvPolynomial.pderiv (a, c) f) =
      MvPolynomial.pderiv (a, skipIx r₀ s₀ c) (polIncl P Q r₀ s₀ f) :=
  (MvPolynomial.pderiv_rename (skipLine_injective r₀ s₀) (a, c) f).symm
end GlobalTheory.FockInclAct
