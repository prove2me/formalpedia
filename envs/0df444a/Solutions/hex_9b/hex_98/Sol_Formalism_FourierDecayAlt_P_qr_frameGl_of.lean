-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.qr_frameGl_of
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T13:46:37.526263+00:00
-- url     : https://prove2.me/submissions/e489a99b-babb-4f23-b4f6-2ea2a6c2a771

import Definitions.hex_7e.hex_ba.Def_Formalism_HermitianCurvature_FrameExists2
import Definitions.hex_fa.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliCoordinates
import Definitions.hex_83.hex_61.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieListProducts
import Theorems.hex_e7.hex_ea.Thm_Formalism_FourierDecayAlt_P_QrD_dRep_eq
import Theorems.hex_10.hex_ad.Thm_Formalism_FourierDecayAlt_P_Qx8_unitB_lie
import Theorems.hex_58.hex_10.Thm_Formalism_FourierDecayAlt_P_Qx8_hpart_kill
import Theorems.hex_c7.hex_8f.Thm_Formalism_FourierDecayAlt_P_Qx8_frame_orth
import Theorems.hex_e4.hex_6f.Thm_Formalism_FourierDecayAlt_P_LieListProducts_unitB_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open LieListProducts
lemma fg_list_prod_apply {W : Type*} [AddCommGroup W] [Module ℂ W] (L : List (Module.End ℂ W)) (v : W) :
    L.prod v = (L.map fun T : Module.End ℂ W => fun y : W => T y).foldr (fun T h => T h) v := by
  induction L with
  | nil => simp
  | cons T L ih => simp [List.prod_cons, Module.End.mul_apply, ih]
theorem solution : Qr.EcLie → Qr.FrameGl := by
  intro hEc W _ _ _ k r m z π Bs hπ hF
  have ho := hF.2.1
  have hin : ∀ a b, InGlW k r z (unitB (Hpk k r) Bs a b) := by
    intro a b
    have hk := Formalism.FourierDecayAlt.P.Qx8.hpart_kill Bs a b
      (fun c => Formalism.FourierDecayAlt.P.Qx8.frame_orth hF (List.mem_singleton_self z) c)
    have hl := Formalism.FourierDecayAlt.P.Qx8.unitB_lie Bs hF.1 (Fin.last r) a b
    exact ⟨⟨hl.1, hk.1⟩, ⟨hl.2, hk.2⟩⟩
  have Esub : ∀ X Y, InGlW k r z X → InGlW k r z Y → ecOp π (X - Y) = ecOp π X - ecOp π Y := by
    intro X Y hX hY
    have h1 := (hEc W k r z π hπ Y Y hY hY).2.1 (-1)
    have h2 := (hEc W k r z π hπ X _ hX h1.1).1.2
    rw [h1.2] at h2
    have e : X + (-1 : ℂ) • Y = X - Y := by simp [sub_eq_add_neg]
    rw [e] at h2; rw [h2]; simp [sub_eq_add_neg]
  have Ezero : ∀ X, InGlW k r z X → InGlW k r z 0 ∧ ecOp π 0 = 0 := by
    intro X hX
    have h := (hEc W k r z π hπ X X hX hX).2.1 0
    simp only [zero_smul] at h; exact h
  refine ⟨?_, ?_⟩
  · intro a b c d
    have hbr := ((hEc W k r z π hπ _ _ (hin a b) (hin c d)).2.2).2
    rw [Formalism.FourierDecayAlt.P.LieListProducts.unitB_mul (Hpk k r) Bs ho,
      Formalism.FourierDecayAlt.P.LieListProducts.unitB_mul (Hpk k r) Bs ho] at hbr
    obtain ⟨h0, e0⟩ := Ezero _ (hin a b)
    have key : ((ecOp π (unitB (Hpk k r) Bs a b)).comp (ecOp π (unitB (Hpk k r) Bs c d)) -
        (ecOp π (unitB (Hpk k r) Bs c d)).comp (ecOp π (unitB (Hpk k r) Bs a b))) =
        (if b = c then ecOp π (unitB (Hpk k r) Bs a d) else 0) -
          (if d = a then ecOp π (unitB (Hpk k r) Bs c b) else 0) := by
      rw [← hbr]
      split_ifs with h1 h2 h2
      · exact Esub _ _ (hin a d) (hin c b)
      · rw [Esub _ _ (hin a d) h0, e0]
      · rw [Esub _ _ h0 (hin c b), e0]
      · rw [sub_zero, e0, sub_zero]
    refine LinearMap.ext fun v => ?_
    have := congrArg (fun T : W →L[ℂ] W => T v) key
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply] at this
    simp only [EB, LinearMap.sub_apply, Module.End.mul_apply, ContinuousLinearMap.coe_coe]
    rw [this]
    split_ifs <;> simp
  · intro w v
    have hE : ∀ a b y, EcRep (Hpk k r) π (unitB (Hpk k r) Bs a b) y = EB π Bs a b y := by
      intro a b y
      simp only [EcRep, EB, ecOp, ContinuousLinearMap.coe_coe, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply]
      rw [Formalism.FourierDecayAlt.P.QrD.dRep_eq hπ.1 hπ.2 (hin a b).1,
        Formalism.FourierDecayAlt.P.QrD.dRep_eq hπ.1 hπ.2 (hin a b).2]
    simp only [capRep, qmF, qdet, qminor]
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Module.End.mul_apply, Module.End.intCast_apply, ← Int.cast_smul_eq_zsmul ℂ, fg_list_prod_apply,
      List.map_ofFn]
    congr 2
    refine List.ofFn_inj.mpr ?_
    funext j y
    simp only [Function.comp_apply, Tm, id, LinearMap.add_apply, hE]
    split_ifs <;> simp [Module.algebraMap_end_apply, sub_smul] <;> rw [Nat.cast_smul_eq_nsmul]

