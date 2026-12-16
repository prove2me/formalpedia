-- Prove2me | solution 1 for GlobalTheory.FlagTan.ksIso_psiSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:59:12.99206+00:00
-- url     : https://prove2.me/submissions/c5f52c4a-74a3-4e31-96bf-38a8baa1d8c7

import Mathlib
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsTanFrameOfIsEmpty
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_1d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerMatrixUniqueStatement
import Definitions.hex_43.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerMatrixExistsStatement
import Definitions.hex_e4.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerTangentDifferenceStatement
import Definitions.hex_02.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversalFirstOrderDeformationStatement
import Definitions.hex_e8.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerIsoFlagTangent
import Theorems.hex_99.hex_a9.Thm_GlobalTheory_FlagTan_isTanX_dir
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_59.hex_48.Thm_GlobalTheory_FlagTan_KSUniv_isTanX_dir
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_69.hex_27.Thm_GlobalTheory_T_kodaira_spencer_matrix_exists
import Theorems.hex_2e.hex_41.Thm_GlobalTheory_T_kodaira_spencer_matrix_unique
import Theorems.hex_b7.hex_d3.Thm_GlobalTheory_T_kodaira_spencer_tangent_difference
import Theorems.hex_b6.hex_79.Thm_GlobalTheory_T_universal_first_order_deformation
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory
open GlobalTheory GlobalTheory.FlagTan
namespace GlobalTheory.FlagTan
theorem _root_.solution : GlobalTheory.CovTop.Hypotheses₂ → GlobalTheory.Published.GrothendieckDeformation → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (K : Type) [Field K] [Algebra c.F K] (y : FrPt Xo c K), 1 ≤ Dw.p + Dw.q → GlobalTheory.FlagTan.KSIso (GlobalTheory.FlagTan.psiSet H) y := by
  intro hP hG E _ _ _ H Dw l Xo c K _ _ y hpq
  obtain ⟨X, h1, h2, hks⟩ := GlobalTheory.T.universal_first_order_deformation hP hG E H Dw l Xo c K y hpq
  refine ⟨X, h1, h2, fun x' hx => ?_⟩
  have key : ∀ M, IsKS (psiSet H) y x' M ↔ x' = spMap (dir c M).toRingHom ≫ X := fun M =>
    ⟨fun k => GlobalTheory.T.kodaira_spencer_tangent_difference hP hG E H Dw l Xo c K y _ _ M hpq hx (isTanX_dir y X h1 h2 M) k (hks M),
      fun e => e ▸ hks M⟩
  obtain ⟨M, hM⟩ := GlobalTheory.T.kodaira_spencer_matrix_exists hP E H Dw l Xo c K y x' hpq hx
  exact ⟨⟨M, (key M).1 hM, fun M' e => GlobalTheory.T.kodaira_spencer_matrix_unique hP E H Dw l Xo c K y x' hpq hx M' M ((key M').2 e) hM⟩, key⟩
end GlobalTheory.FlagTan
