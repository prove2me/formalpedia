-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBPEq.shiftAtR_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T16:12:48.8157+00:00
-- url     : https://prove2.me/submissions/8395d921-c3af-43cf-91d4-25da0ec0c43e

import Definitions.hex_7a.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutBPEqShift
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_a0.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThmBpAtEqOfShiftR
import Theorems.hex_9e.hex_0d.Thm_Formalism_FourierDecayAlt_P_CutBPEq_ptRep_spec
import Theorems.hex_65.hex_67.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_up
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_6a.hex_49.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_pp
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBPEq
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TBB Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP2
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
attribute [instance] ShiftAtR.iNp ShiftAtR.iIp ShiftAtR.iFp ShiftAtR.iNm ShiftAtR.iIm ShiftAtR.iFm
namespace Formalism.FourierDecayAlt.P.CutBPEq
theorem _root_.solution (hC : CellIdSh) : ∃ c₃ : ℝ, ∀ (P : M.Par) (Wp Wq Wqp Wqm : Type)
    [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
    [NormedAddCommGroup Wqp] [InnerProductSpace ℂ Wqp] [FiniteDimensional ℂ Wqp]
    [NormedAddCommGroup Wqm] [InnerProductSpace ℂ Wqm] [FiniteDimensional ℂ Wqm]
    (p : KB.Pl P Wp Wq) (f : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (b : ℝ) (n₀ : ℕ) (A₀ : ℝ)
    (up up' um um' : ℕ → ℝ) (pp : KB.Pl (shP P up up') Wp Wqp) (pm : KB.Pl (shP P um um') Wp Wqm)
    (Ap : B.Mat P.k P.r → (Wqp →L[ℂ] Wq)) (Am : B.Mat P.k P.r → (Wqm →L[ℂ] Wq)),
    SwapTie p pp → SwapTie p pm →
    WigEquiv p.T.base.z p.T.base.z' p.T.base.π' pp.T.base.π' Ap →
    WigEquiv p.T.base.z p.T.base.z' p.T.base.π' pm.T.base.π' Am →
    PolyOp (n₀ * (P.r + 1)) Ap → PolyOp (n₀ * (P.r + 1)) Am →
    WigUpper p.T.base.z p.T.base.z' n₀ Ap → WigUpper p.T.base.z p.T.base.z' n₀ Am →
    WigLower p.T.base.z p.T.base.z' b n₀ Ap Am →
    c₃ * ((P.r : ℝ) + 1) ^ 2 * ((P.r : ℝ) * ((2 * P.r + P.k + 1 : ℕ) : ℝ) + 1) ≤ A₀ → B.InCC A₀ 1 f →
    ∃ S : ShiftAtR p f b n₀, S.up = up ∧ S.up' = up' ∧ S.um = um ∧ S.um' = um' ∧ S.pp.l0 = pp.l0 ∧
      S.pm.l0 = pm.l0 := by
  obtain ⟨c₃, hC⟩ := hC
  refine ⟨c₃, ?_⟩
  intro P Wp Wq Wqp Wqm _ _ _ _ _ _ _ _ _ _ _ _ p f b n₀ A₀ up up' um um' pp pm Ap Am htp htm hep hem hpp hpm
    hup hum hlo hA₀ hf
  refine ⟨⟨up, up', um, um', Wqp, Wqm, pp, pm, Ap, Am, fun γ => Ap (ptRep p γ), fun γ => Am (ptRep p γ),
    htp.1, htp.2.1, htm.1, htm.2.1, hpp, hpm, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨fun γ hγ hG => hC P Wp Wq Wqp up up' p pp f Ap A₀ htp hep hA₀ hf γ hγ hG,
    fun γ hγ hG => hC P Wp Wq Wqm um um' p pm f Am A₀ htm hem hA₀ hf γ hγ hG, ?_, ?_, ?_⟩
  · intro γ hγ hG v
    obtain ⟨hmem, hGf⟩ := ptRep_spec p hγ hG
    have h := hlo _ hmem (by rw [hGf]; exact hG) v
    rw [hGf] at h
    exact h
  · intro γ hγ hG
    obtain ⟨hmem, hGf⟩ := ptRep_spec p hγ hG
    have h := hup _ hmem
    rw [hGf] at h
    exact h
  · intro γ hγ hG
    obtain ⟨hmem, hGf⟩ := ptRep_spec p hγ hG
    have h := hum _ hmem
    rw [hGf] at h
    exact h
end Formalism.FourierDecayAlt.P.CutBPEq
