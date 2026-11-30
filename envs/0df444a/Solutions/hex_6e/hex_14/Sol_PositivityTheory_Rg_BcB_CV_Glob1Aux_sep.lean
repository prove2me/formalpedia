-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CV.Glob1Aux.sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:54:52.205562+00:00
-- url     : https://prove2.me/submissions/6edeaea4-1a94-4a74-a496-9aab12a402cc

import Definitions.hex_d4.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_OneVanish
import Definitions.hex_0b.hex_06.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_ExistsMeasure
import Theorems.hex_70.hex_de.Thm_PositivityTheory_Rg_BcB_CV_Glob1Aux_locGL_nrm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CV PositivityTheory.Rg.BcB.CV.Glob1Aux
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
namespace PositivityTheory.Rg.BcB.CV.Glob1Aux
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} (v : InfinitePlace E)
    (d : GL (Fin n) E) (hd : IsRegD d) : (locGL v d * thC n (locGL v d)).val.charpoly.Separable := by
  rw [← locGL_nrm]
  have : (locGL v (nrm d)).val = (nrm d).val.map v.embedding := rfl
  rw [this, Matrix.charpoly_map]
  exact hd.map
end PositivityTheory.Rg.BcB.CV.Glob1Aux
