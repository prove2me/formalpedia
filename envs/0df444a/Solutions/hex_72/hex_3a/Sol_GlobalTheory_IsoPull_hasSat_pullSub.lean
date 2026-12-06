-- Prove2me | solution 1 for GlobalTheory.IsoPull.hasSat_pullSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T20:46:32.590188+00:00
-- url     : https://prove2.me/submissions/07296bc1-1dcb-47a0-afa9-b1a701c0a593

import Mathlib
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RingEquivPlaceCorrespondencePlaceUnder
import Definitions.hex_ce.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BaseChangeIsomorphicFields
import Theorems.hex_b5.hex_78.Thm_GlobalTheory_IsoPull_hasSatGL_of_ringEquiv
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_78.hex_bf.Thm_GlobalTheory_IsoPull_cFin_locGL
import Theorems.hex_1f.hex_b8.Thm_GlobalTheory_IsoPull_qV_eq
import Theorems.hex_e2.hex_bb.Thm_GlobalTheory_IsoPull_valued_cLoc
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix
open GlobalTheory.CuspRep
open scoped ContDiff
open GlobalTheory GlobalTheory.IsoPull
variable {K M : Type} [Field K] [NumberField K] [IsTotallyComplex K] [Field M] [NumberField M] [IsTotallyComplex M]
  {a : ℕ} (e : K ≃+* M)
namespace GlobalTheory.IsoPull
theorem _root_.solution {π : CuspSub M a} {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 M)}
    (hw : Over e v w) {B : Multiset ℂˣ} (h : (CG.mk π).HasSat w B) : (CG.mk (pullSub e π)).HasSat v B := by
  rw [CG.hasSat_mk] at h ⊢
  refine hasSatGL_of_ringEquiv (locEquiv hw.symm) (valued_cLoc hw.symm) (qV_eq hw.symm)
    ((pull a e).submoduleMap π.V) (fun g x => Subtype.ext ?_) h
  refine Eq.trans ?_ (pull_act e (.fin (locGL M a w g)) x.1).symm
  change _ = act (.fin (GeneralLinearGroup.map (cFin e.symm) (locGL M a w g))) (pull a e x.1)
  rw [cFin_locGL hw.symm]
  rfl
end GlobalTheory.IsoPull
