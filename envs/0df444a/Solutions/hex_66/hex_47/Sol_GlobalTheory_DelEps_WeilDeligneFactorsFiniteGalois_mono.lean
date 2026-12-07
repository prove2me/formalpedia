-- Prove2me | solution 1 for GlobalTheory.DelEps.WeilDeligneFactorsFiniteGalois.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:28.087482+00:00
-- url     : https://prove2.me/submissions/7d2858c4-385b-4bc4-aa4b-f0a7fcd3d085

import Mathlib
import Definitions.hex_31.hex_c0.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_EpsilonConsistencyFiniteOrder
import Definitions.hex_e5.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsLocGaloisFactorsThrough
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.WeilRestrict
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.DelEps
variable {Ω : Type} [Field Ω] {A : ValuationSubring Ω}
namespace GlobalTheory.DelEps
namespace WeilDeligneFactorsFiniteGalois
theorem _root_.solution {m n : ℕ} (hmn : m ≤ n) (H : WeilDeligneFactorsFiniteGalois n) : WeilDeligneFactorsFiniteGalois m :=
  fun Ω _ A K _ _ _ _ v h ψ hc h1 M hM hd => H Ω A K v h ψ hc h1 M hM (hd.trans hmn)
end WeilDeligneFactorsFiniteGalois
end GlobalTheory.DelEps
