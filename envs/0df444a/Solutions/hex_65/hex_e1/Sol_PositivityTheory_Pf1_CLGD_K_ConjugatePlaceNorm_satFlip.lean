-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.ConjugatePlaceNorm.satFlip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:26:52.71948+00:00
-- url     : https://prove2.me/submissions/770dc53c-a15f-4f43-9fe5-d43bb3086a68

import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_67.hex_84.Def_Development_WeilBound_CoreStatements_SatakeConjugation_CsdIff
import Definitions.hex_92.hex_a7.Def_Development_WeilBound_CoreStatements_SatakeConjugation_ThetaTwPf
import Definitions.hex_d5.hex_bc.Def_Development_WeilBound_CoreStatements_SatakeConjugation_ConjPl
import Definitions.hex_28.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSatGLOfInvT
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_94.hex_3d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_ConjugatePlaceNorm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_08.hex_b4.Thm_GlobalTheory_ThetaSatake_hasSat_thetaSub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual GlobalTheory.CuspRep
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K
open PositivityTheory.Pf1.CLGD.K.ConjugatePlaceNorm
namespace PositivityTheory.Pf1.CLGD.K.ConjugatePlaceNorm
theorem _root_.solution : PositivityTheory.NCmp.SatFlip := by
  intro L _ _ _ a π π' T hT w B hB
  let Tθ : π.V ≃ₗ[ℂ] (GlobalTheory.ThetaPull.thetaSub π).V := (GlobalTheory.ThetaPull.pull L a).submoduleMap π.V
  have hTθ : ∀ o φ, Tθ (π.op (thetaOp o) φ) = (GlobalTheory.ThetaPull.thetaSub π).op o (Tθ φ) :=
    fun o φ => Subtype.ext (GlobalTheory.ThetaPull.act_pull o φ.1).symm
  have hI : CuspSub.Iso (GlobalTheory.ThetaPull.thetaSub π) π' := by
    refine ⟨Tθ.symm.trans T, fun o ψ => ?_⟩
    obtain ⟨φ, rfl⟩ := Tθ.surjective ψ
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, ← hTθ, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply, hT]
  have hiso : CG.mk (GlobalTheory.ThetaPull.thetaSub π) = CG.mk π' := Quotient.sound hI
  have e : conjSrc (IsCMField.complexConj L).toRingEquiv (conjSrc (IsCMField.complexConj L).toRingEquiv w) = w :=
    GlobalTheory.ThetaPull.conjSrc_conjSrc w
  have hB' : (CG.mk π).HasSat (conjSrc (IsCMField.complexConj L).toRingEquiv
      (conjSrc (IsCMField.complexConj L).toRingEquiv w)) B := by rw [e]; exact hB
  have h1 := GlobalTheory.ThetaSatake.hasSat_thetaSub π (conjSrc (IsCMField.complexConj L).toRingEquiv w) B hB'
  rw [hiso] at h1
  exact h1
end PositivityTheory.Pf1.CLGD.K.ConjugatePlaceNorm
