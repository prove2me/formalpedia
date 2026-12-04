-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.vIndepLiftC_of_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T04:05:06.768028+00:00
-- url     : https://prove2.me/submissions/65ac1399-afe6-4816-957e-238690dac714

import Mathlib
import Definitions.hex_bd.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RealDecompL
import Definitions.hex_a5.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO3FrameValTrans
import Definitions.hex_a2.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ScalarAgreeRatCOfScalT
import Definitions.hex_02.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameMoveH
import Definitions.hex_9f.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameSDecomp
import Definitions.hex_73.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameAll
import Theorems.hex_e1.hex_5a.Thm_Formalism_L2_SG_Pf_RowForm_classFrameAll_comp
import Theorems.hex_ef.hex_db.Thm_Formalism_L2_SG_Pf_RowForm_classFrameAll_pull
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_03.hex_5f.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameNormal_oo_map_mulLeft
import Theorems.hex_12.hex_ee.Thm_Formalism_L2_SG_RealObj_InfCut_piIso_coe
import Theorems.hex_2f.hex_b8.Thm_Formalism_L2_SG_RealObj_InfCut_piIso_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets
  Formalism.L2.SG.MassDataConc Formalism.L2.SG.MassDataForm MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (Y : Formalism.L2.SG.Full.Full X)
  (u u' : D.what₂.Word) (X0 : Fin (2 * D.R.rS + 2) → Fin X.B.I.n → X.B.I.E)
  (ψ : AddChar (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF X.B.I.F) ℂ) (sd C Th : ℝ)
  (vR : Term D u u' (X.Fu u) (Y.what₂ u) → ℝ) (Q : Formalism.L2.SG.PairVal.PairSys D u u' (X.Fu u) (Y.what₂ u))
  (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (δ : ∀ p : PlF D, (D.s.atP p).Fp)
  (i0 i0' : ∀ _ : NumberField.InfinitePlace X.B.I.F, Fin D.R.k) (νq : X.B.I.Ginf → Measure X.B.I.Ginf)
  (κ : Term D u u' (X.Fu u) (Y.what₂ u) → ℕ)
namespace Formalism.L2.SG.Pf.RowForm
theorem _root_.solution (h3 : LiftDecompC X Y u u' κ) (h4' : LiftGPosC X Y u u' κ)
    (h5 : FormTranspC X Y u u' vR νq κ) (hVA : VIndepAtC X u u' i0 i0' νq 1) :
    VIndepLiftC X Y u u' i0 i0' κ := by
  intro R ρ s hrel h₁ h₁' h₂ h₂' hD₁ hD₂
  obtain ⟨hpt, g, hg, g', hg', hdec⟩ := h3 R ρ s hrel
  have hO : Formalism.L2.SG.TermOp.OOt s.1 =
      (((vR s.1.toTerm : ℝ) : ℂ) * (X.psiInfU u g * conj (X.psiInfU u' g'))) •
        (((Formalism.L2.SG.RealObj.InfCut.piIso X u g hg).toContinuousLinearEquiv : X.Vpi u →L[ℂ] X.Vpi u).comp
          ((haveI := FiniteDimensional.complete ℂ (X.Vpi u)
            Formalism.L2.SG.TermOp.OO (νq (Formalism.L2.SG.RealObj.gamW X u u' (Formalism.L2.SG.PairVal.ptOf s.1.toTerm))) Set.univ
              (X.Wu u) (X.Wu u') (Formalism.L2.SG.RealObj.gamW X u u' (Formalism.L2.SG.PairVal.ptOf s.1.toTerm))).comp
            ((Formalism.L2.SG.RealObj.InfCut.piIso X u' g' hg').symm.toContinuousLinearEquiv : X.Vpi u' →L[ℂ] X.Vpi u'))) := by
    rw [h5 R ρ s hrel g hg g' hg' hdec, ← smul_smul]
    congr 1
    rw [hdec]
    exact ClassFrameNormal.oo_map_mulLeft _ _ _ _ g g' _ _ _ _
      (fun x => (X.Wu_spec u).1 g hg x) (fun x => (X.Wu_spec u').1 g' hg' x)
  rw [Formalism.L2.SG.RealObj.InfCut.piIso_coe, Formalism.L2.SG.RealObj.InfCut.piIso_symm] at hO
  rw [hdec] at hD₁ hD₂
  obtain ⟨k₁, k₁', hK₁, e₁, e₁'⟩ := classFrameAll_pull X u u' i0 i0' _ g g' h₁ h₁' hg hg' hD₁
  obtain ⟨k₂, k₂', hK₂, e₂, e₂'⟩ := classFrameAll_pull X u u' i0 i0' _ g g' h₂ h₂' hg hg' hD₂
  have hV := hVA _ hpt (h4' R ρ s hrel) k₁ k₁' k₂ k₂' hK₁ hK₂
  unfold chiOO
  rw [hO, smul_smul, classFrameAll_comp _ _ _ _ _ _ _ _ e₁ e₁', classFrameAll_comp _ _ _ _ _ _ _ _ e₂ e₂', hV]
end Formalism.L2.SG.Pf.RowForm
