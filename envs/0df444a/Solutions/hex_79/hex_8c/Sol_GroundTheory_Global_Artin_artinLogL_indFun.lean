-- Prove2me | solution 1 for GroundTheory.Global.Artin.artinLogL_indFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:31:44.976969+00:00
-- url     : https://prove2.me/submissions/a5d56671-d3ff-4995-9a75-1a5ef00948ed

import Mathlib
import Definitions.hex_7d.hex_00.Def_GroundTheory_GlobalFields_Artin_InductionLocal
import Definitions.hex_4a.hex_20.Def_GroundTheory_GlobalFields_Artin_Induction
import Theorems.hex_71.hex_77.Thm_GroundTheory_Global_Artin_tsum_under_eq_sum
import Theorems.hex_82.hex_5b.Thm_GroundTheory_Global_Artin_artinLocalLog_indFun
import Theorems.hex_44.hex_10.Thm_GroundTheory_Global_hasSum_artinLocalLog_artinLogL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open scoped Pointwise
open NumberField IsDedekindDomain IntermediateField GroundTheory.LocalField
open GroundTheory GroundTheory.Global GroundTheory.Global.Artin
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (H : Subgroup Gal(L/K))
open Classical
namespace GroundTheory.Global.Artin
theorem _root_.solution [Fintype Gal(L/K)] [Fintype H] {f : H → ℂ} (hf : IsClassFun f) {s : ℂ}
    (hs : 1 < s.re) :
    artinLogL K L (indFun H.subtype f) s = artinLogL (fixedField H) L (fixedFieldFun H f) s := by
  have hg : Summable (artinLocalLog (fixedField H) L (fixedFieldFun H f) s) :=
    (hasSum_artinLocalLog_artinLogL (fixedFieldFun H f) hs).summable
  let e := Equiv.sigmaFiberEquiv fun u : HeightOneSpectrum (𝓞 (fixedField H)) ↦ u.under (𝓞 K)
  have hge : Summable fun p ↦ artinLocalLog (fixedField H) L (fixedFieldFun H f) s (e p) :=
    (e.summable_iff).2 hg
  rw [artinLogL, artinLogL, ← e.tsum_eq, hge.tsum_sigma]
  refine tsum_congr fun v ↦ ?_
  rw [artinLocalLog_indFun H hf hs v]
  exact (tsum_under_eq_sum H v (artinLocalLog (fixedField H) L (fixedFieldFun H f) s)).symm
end GroundTheory.Global.Artin
