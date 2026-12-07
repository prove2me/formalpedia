-- Prove2me | solution 1 for GlobalTheory.ExtTheta.split_out_of_w_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:48:06.304946+00:00
-- url     : https://prove2.me/submissions/2a533614-85d2-4b3f-81f1-a9dda60ded1d

import Definitions.hex_10.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SideEigenConductor
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_fe.hex_7e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_HeckeOpen
import Definitions.hex_80.hex_ce.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ForcedByAutomorphicSemisimpleData
import Definitions.hex_06.hex_0e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_SplitOutOf
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_84.Thm_ReciprocityTheory_ReducedBases_T2_Q_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial GlobalTheory.CoefDuty
open GlobalTheory GlobalTheory.ExtTheta
variable {D : D7}
variable {cf : CharFrame D} {jE : D.host.E →+* Qb} {A : _root_.GlobalTheory.HeightCounting.CharFrameHostEmbedding D cf jE} {M : MtFam D} {C : NChoice D}
  {tup : D.what₂.Tup → Fin D.R.m → HChar D.host.E}
namespace GlobalTheory.ExtTheta
theorem _root_.solution {big₀ big₁ : D.what₂.places.Pl → Finset ℂ} {X₀ X₁ : LocNd (lay0 D)} {T₀ : LocTw X₀} {T₁ : LocTw X₁}
    (Sp₀ : NdSpec A.pl M C big₀ X₀ T₀) (Sp₁ : NdSpec A.pl M C big₁ X₁ T₁) (i₀ : X₀.nd.Loc) (i₁ : X₁.nd.Loc)
    (hw : X₀.nd.w i₀ = X₁.nd.w i₁) (v : PlE D.host) (h : SplitOut X₀.nd i₀ v) : SplitOut X₁.nd i₁ v := by
  have hl : X₀.nd.l i₀ = X₁.nd.l i₁ := by rw [← X₀.nd.w_l, ← X₁.nd.w_l, hw]
  have q₀ : X₀.nd.Q i₀ = C.Q (X₀.nd.w i₀) :=
    (Sp₀.Q_eq _ _ i₀ ((X₀.nd.locs_mem _ _ _).2 ⟨rfl, rfl⟩)).trans (Sp₀.Qc_eq _ _)
  have q₁ : X₁.nd.Q i₁ = C.Q (X₁.nd.w i₁) :=
    (Sp₁.Q_eq _ _ i₁ ((X₁.nd.locs_mem _ _ _).2 ⟨rfl, rfl⟩)).trans (Sp₁.Qc_eq _ _)
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, hl ▸ h2, fun hs => h3 ?_, ?_⟩
  · have := (X₁.S_def i₁ v).1 hs
    refine (X₀.S_def i₀ v).2 ?_
    have hl' : X₀.l i₀ = X₁.l i₁ := hl
    rw [hl']; exact this
  · rw [q₁, ← hw, ← q₀]; exact h4
end GlobalTheory.ExtTheta
