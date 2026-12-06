-- Prove2me | solution 1 for GlobalTheory.ThetaMove.LatticeFacts.laHyp_and_eSmooth
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:19:43.486507+00:00
-- url     : https://prove2.me/submissions/6a249675-4945-4077-be73-9c75b573bd64

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_bf.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DeltaNeZero
import Definitions.hex_d1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FieldIsoSelfDualAndPeriodLatticesAgree
import Definitions.hex_51.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadraticFormIntegralOfSelfDualPeriodLattices
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_bf.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalisedFamilyLatticeHypAndSmooth
import Theorems.hex_15.hex_4c.Thm_Formalism_L2_Col_Fields_Ok_f_pos
import Theorems.hex_24.hex_e5.Thm_GlobalTheory_PeriodTransport_seam_lattices
import Theorems.hex_0d.hex_bf.Thm_GlobalTheory_SCV_contDiff_of_differentiable
import Theorems.hex_9b.hex_1e.Thm_GlobalTheory_ThetaMove_LatticeFacts_latAll
import Theorems.hex_f0.hex_7f.Thm_GlobalTheory_ThetaMove_SeamMoves_aa_fg
import Theorems.hex_ac.hex_24.Thm_GlobalTheory_ThetaMove_SeamMoves_alV_eq
import Theorems.hex_d7.hex_73.Thm_GlobalTheory_ThetaMove_SeamMoves_delta_ne_zero
import Theorems.hex_a0.hex_61.Thm_GlobalTheory_ThetaMove_SeamMoves_form_reidx
import Theorems.hex_c4.hex_2b.Thm_GlobalTheory_ThetaMove_SeamMoves_isHerm_formV
import Theorems.hex_a6.hex_61.Thm_GlobalTheory_ThetaMove_Transport_inter_transport
import Theorems.hex_74.hex_85.Thm_GlobalTheory_ThetaMove_qIntAll_of_latAll
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.ThetaMove
  GlobalTheory.ThetaMove.SeamMoves Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
noncomputable section
open GlobalTheory GlobalTheory.ThetaMove GlobalTheory.ThetaMove.LatticeFacts
theorem solution : ∀ (D : D7) (X : Fields) (s : Seam D X) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Formalism.L2.Ker.Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ) (a b : ℕ), X.Ok → s.Ok → TaylorLogMetric.IsCurveIdeal D cc → TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ → B.VecP χ → Even a → Even b → (ambOf s B χ cD).LaHyp a b ∅ ∧ (ambOf s B χ cD).ESmooth a b := by
  intro D X s cc δ B χ cD a b hX hs hcc hδ hV ha hb
  have hL := latAll B hcc hδ
  obtain ⟨hsd, hlam⟩ := GlobalTheory.PeriodTransport.seam_lattices X D s cc δ B χ cD hs
  have hq := qIntAll_of_latAll D cc δ B hL
  have hadm : ∀ (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)), IsSdLat N → IsSdLat N' →
      TaylorLogMetric.admitted D a b (s.lat N) (s.lat N') := fun N N' h h' => ⟨ha, hb, hsd _ _ h, hsd _ _ h'⟩
  refine ⟨⟨delta_ne_zero B, Fintype.card_pos_iff.1 hX.f_pos, by simp, fun P hP => absurd hP (Finset.notMem_empty P),
    aa_fg s B χ cD, fun N N' h h' => ?_⟩, fun N N' h h' k => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := (Transport.inter_transport _ _ (reidx s a b) (Formalism.L2.Ker.HV (ambOf s B χ cD).sc)
      (formV (TaylorLogMetric.area (TaylorLogMetric.lamOf D cc δ)) D.what₂.Tau a b) (alV (ambOf s B χ cD).d (ambOf s B χ cD).sc) (TaylorLogMetric.al D B.tor)
      (lam (ambOf s B χ cD) N N') (lam (ambOf s B χ cD) N N') (TaylorLogMetric.La D B.tor (s.lat N) (s.lat N'))
      (TaylorLogMetric.La D B.tor (s.lat N) (s.lat N')) 0 (form_reidx s _ a b) (hlam a b N N') (hlam a b N N')
      (fun x hx => by
        obtain ⟨m, hm⟩ := hq a b _ _ (hadm N N' h h') (reidx s a b x) ((hlam a b N N' x).1 hx)
        exact alV_eq s B x hm)
      (isHerm_formV _ _ _ _) (hL.1 a b _ _ (hadm N N' h h')).1 (hL.1 a b _ _ (hadm N N' h h')).2).1
    exact ⟨h3 (B.eNat χ a b (s.lat N) (s.lat N')) (hV a b _ _ (hadm N N' h h')).1.2, h1, h2⟩
  · have hd : ContDiff ℂ (k : WithTop ℕ∞) (B.eNat χ a b (s.lat N) (s.lat N')) :=
      GlobalTheory.SCV.contDiff_of_differentiable (hV a b _ _ (hadm N N' h h')).1.1 _
    exact hd.comp (reidx s a b).toLinearMap.toContinuousLinearMap.contDiff
