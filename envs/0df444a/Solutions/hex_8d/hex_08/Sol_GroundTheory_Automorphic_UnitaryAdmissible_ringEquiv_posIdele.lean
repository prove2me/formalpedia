-- Prove2me | solution 1 for GroundTheory.Automorphic.UnitaryAdmissible.ringEquiv_posIdele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:31:41.383481+00:00
-- url     : https://prove2.me/submissions/abb50da5-8b51-492a-aea8-173c6439ebc8

import Mathlib
import Definitions.hex_70.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsAreCuspForms
import Definitions.hex_2e.hex_b6.Def_GroundTheory_AutomorphicForms_DixmierMalliavinBasic
import Definitions.hex_7b.hex_9a.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspCentral
import Theorems.hex_f7.hex_d3.Thm_GroundTheory_Automorphic_Reduction_infiniteProj_posIdele
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.UnitaryAdmissible
open NumberField NumberField.InfinitePlace AutomorphicForm CuspidalSpectrum Reduction
open scoped NumberField.AdeleRing
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.UnitaryAdmissible
theorem _root_.solution (r : ℝ) (hr : 0 < r) :
    InfiniteAdeleRing.ringEquiv_mixedSpace K ((posIdele (K := K) r hr : 𝔸[K]).1) =
      algebraMap ℝ (mixedEmbedding.mixedSpace K) r := by
  rw [InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
  ext w
  · show Completion.extensionEmbeddingOfIsReal w.2 ((posIdele (K := K) r hr : 𝔸[K]).1 w) = r
    rw [← GroundTheory.Global.IdeleGroup.coe_infiniteProj, infiniteProj_posIdele]
    show Completion.extensionEmbeddingOfIsReal w.2 (GroundTheory.Global.posRealElem w.1 (r ^ w.1.mult)) = r
    rw [GroundTheory.Global.posRealElem, dif_pos w.2, w.2.mult_eq_one, pow_one,
      ← Completion.ringEquivRealOfIsReal_apply, RingEquiv.apply_symm_apply]
  · show Completion.extensionEmbedding w.1 ((posIdele (K := K) r hr : 𝔸[K]).1 w) = (r : ℂ)
    rw [← GroundTheory.Global.IdeleGroup.coe_infiniteProj, infiniteProj_posIdele]
    show Completion.extensionEmbedding w.1 (GroundTheory.Global.posRealElem w.1 (r ^ w.1.mult)) = r
    have hc : ¬ w.1.IsReal := not_isReal_iff_isComplex.2 w.2
    rw [GroundTheory.Global.posRealElem, dif_neg hc, mult, if_neg hc,
      ← Completion.ringEquivComplexOfIsComplex_apply (not_isReal_iff_isComplex.1 hc),
      RingEquiv.apply_symm_apply, Real.sqrt_sq hr.le]
end GroundTheory.Automorphic.UnitaryAdmissible
