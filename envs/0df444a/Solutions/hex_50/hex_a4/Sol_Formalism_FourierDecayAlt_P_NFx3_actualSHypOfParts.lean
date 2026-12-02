-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx3.actualSHypOfParts
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T23:38:54.217647+00:00
-- url     : https://prove2.me/submissions/00d2948a-5d76-4d41-ab3a-58085b4fc43b

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
import Theorems.hex_be.hex_2c.Thm_Formalism_FourierDecayAlt_P_NFx3_spectral
import Theorems.hex_5c.hex_6f.Thm_Formalism_FourierDecayAlt_P_NFx3_zeta_ids
import Theorems.hex_3c.hex_b1.Thm_Formalism_FourierDecayAlt_P_NFx3_comm_ops_of
import Theorems.hex_f0.hex_ac.Thm_Formalism_FourierDecayAlt_P_NFx3_comm_inv
import Theorems.hex_25.hex_c2.Thm_Formalism_FourierDecayAlt_P_NFx3_rep_of
import Theorems.hex_1f.hex_90.Thm_Formalism_FourierDecayAlt_P_NFx3_poly_pad
import Theorems.hex_c3.hex_8e.Thm_Formalism_FourierDecayAlt_P_NFx3_sum_comm_of
import Theorems.hex_6f.hex_5b.Thm_Formalism_FourierDecayAlt_P_NFx3_sum_mkPair
import Theorems.hex_2c.hex_c9.Thm_Formalism_FourierDecayAlt_P_NFx3_smul_mkPair
import Theorems.hex_aa.hex_db.Thm_Formalism_FourierDecayAlt_P_NFx3_neg_mkPair
import Theorems.hex_8b.hex_45.Thm_Formalism_FourierDecayAlt_P_NFx3_star_mkP
import Theorems.hex_f7.hex_70.Thm_Formalism_FourierDecayAlt_P_NFx3_star_xC
import Theorems.hex_2f.hex_4b.Thm_Formalism_FourierDecayAlt_P_NFx3_kapOf_apply
import Theorems.hex_ee.hex_69.Thm_Formalism_FourierDecayAlt_P_NFx3_QQ_apply
import Theorems.hex_cf.hex_d0.Thm_Formalism_FourierDecayAlt_P_NFx3_mdim_last
import Theorems.hex_a2.hex_b0.Thm_Formalism_FourierDecayAlt_P_Qx8_slice_FF
import Theorems.hex_5b.hex_9f.Thm_Formalism_FourierDecayAlt_P_Qx8_Dp_open
import Theorems.hex_61.hex_44.Thm_Formalism_FourierDecayAlt_P_NFx3_neg_fn_pt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Matrix Finset Polynomial
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.NFx1
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem solution : ActualSHypOfParts := by
--EXTRA--
  intro hAS hZ hLead hRDS hTC hTy Wp Wq _ _ _ _ _ _ P z z' π π' hpl X L0 hL0
  have hz : inWb P.k P.r z := hpl.2.1
  have hz' : inWb P.k P.r z' := hpl.2.2.1
  have hL0c := hL0
  obtain ⟨hp, hpb, hc, hci, hcb, hcbi, hζ, hζi, hζb, hζbi, hGG, hGGi, hTT⟩ := hL0
  -- first components of PreLevel relations
  have f01 : X.fn 0 * X.fn 1 = 1 := by have := congrArg Prod.fst L0.ζ_ζi; rw [hζ, hζi] at this; exact this
  have f10 : X.fn 1 * X.fn 0 = 1 := by have := congrArg Prod.fst L0.ζi_ζ; rw [hζ, hζi] at this; exact this
  have f23 : X.fn 2 * X.fn 3 = 1 := by have := congrArg Prod.fst L0.ζb_ζbi; rw [hζb, hζbi] at this; exact this
  have f32 : X.fn 3 * X.fn 2 = 1 := by have := congrArg Prod.fst L0.ζbi_ζb; rw [hζb, hζbi] at this; exact this
  have f45 : X.fn 4 * X.fn 5 = 1 := by have := congrArg Prod.fst L0.GG_GGi; rw [hGG, hGGi] at this; exact this
  have f54 : X.fn 5 * X.fn 4 = 1 := by have := congrArg Prod.fst L0.GGi_GG; rw [hGG, hGGi] at this; exact this
  have f4 : X.fn 4 = X.fn 0 * X.fn 2 - algebraMap ℂ _ L0.TT := by
    have := congrArg Prod.fst L0.GG_def; rw [hGG, hζ, hζb] at this; exact this
  have hZI := fun Y => Formalism.FourierDecayAlt.P.NFx3.zeta_ids hZ hz hz' X Y
  have hfn : ∀ Y j, Commute (X.t Y 1 1) (X.fn j) := by
    intro Y j
    have c0 : Commute (X.t Y 1 1) (X.fn 0) := (hZI Y).2.1
    have c2 : Commute (X.t Y 1 1) (X.fn 2) := (hZI Y).2.2.2.2.2
    have c4 : Commute (X.t Y 1 1) (X.fn 4) := by
      rw [f4]; exact (c0.mul_right c2).sub_right (Algebra.commutes _ _).symm
    fin_cases j
    · exact c0
    · exact Formalism.FourierDecayAlt.P.NFx3.comm_inv c0 f01 f10
    · exact c2
    · exact Formalism.FourierDecayAlt.P.NFx3.comm_inv c2 f23 f32
    · exact c4
    · exact Formalism.FourierDecayAlt.P.NFx3.comm_inv c4 f45 f54
  have hop : ∀ Y l i, Commute (X.t Y 1 1) (X.op l i) := fun Y l i =>
    (hTC Wp Wq P z z' π π' hpl X l i).1 Y 1 1
  obtain ⟨Pj, hs, ho, ht11, hPop, hPfn⟩ :=
    Formalism.FourierDecayAlt.P.NFx3.spectral hRDS hTy hpl X hop hfn
  have mkmul : ∀ a b c d : Module.End ℂ (RadSp P.k P.r z z' π π'),
      Q.mkP a b * Q.mkP c d = Q.mkP (a * c) (d * b) := fun _ _ _ _ => rfl
  have mksub : ∀ a b c d : Module.End ℂ (RadSp P.k P.r z z' π π'),
      Q.mkP a b - Q.mkP c d = Q.mkP (a - c) (b - d) := fun _ _ _ _ => rfl
  have mkadd : ∀ a b c d : Module.End ℂ (RadSp P.k P.r z z' π π'),
      Q.mkP a b + Q.mkP c d = Q.mkP (a + c) (b + d) := fun _ _ _ _ => rfl
  have mkeq : ∀ a b c d : Module.End ℂ (RadSp P.k P.r z z' π π'), a = c → b = d → Q.mkP a b = Q.mkP c d := by
    intro a b c d h1 h2; rw [h1, h2]
  have hQQ : ∀ Y a b, X.QQ Y a b = Q.mkP (X.t Y a b) (X.t (star Y) b a) := fun Y a b => rfl
  refine ⟨Formalism.FourierDecayAlt.P.NFx3.kapOf Pj hs ho, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hζ, hζb, Formalism.FourierDecayAlt.P.NFx3.star_mkP]
  · rw [hTT]; simp
  · intro l
    refine ⟨by rw [hc, hcb, Formalism.FourierDecayAlt.P.NFx3.star_mkP], by rw [hci, hcbi, Formalism.FourierDecayAlt.P.NFx3.star_mkP], ?_⟩
    rw [hp, hpb, Formalism.FourierDecayAlt.P.NFx3.star_mkP, Formalism.FourierDecayAlt.P.NFx3.neg_mkPair, neg_neg]
  · exact (hAS Wp Wq P z z' π π' hpl X).1
  · exact (hAS Wp Wq P z z' π π' hpl X).2
  · intro Y
    rw [hQQ, hGG]
    show _ = Q.mkP (X.fn 4) (X.fn 4) * (Formalism.FourierDecayAlt.P.NFx3.kapOf Pj hs ho) (fun ρ => M.xC P ρ Y)
    rw [Formalism.FourierDecayAlt.P.NFx3.kapOf_apply, mkmul]
    apply mkeq
    · exact ht11 Y
    · rw [ht11 (star Y)]
      simp_rw [Formalism.FourierDecayAlt.P.NFx3.star_xC]
      exact (Formalism.FourierDecayAlt.P.NFx3.sum_comm_of Pj _ (fun ρ => hPfn ρ 4)).eq.symm
  · intro f
    rw [Formalism.FourierDecayAlt.P.NFx3.kapOf_apply, Formalism.FourierDecayAlt.P.NFx3.kapOf_apply,
      Formalism.FourierDecayAlt.P.NFx3.star_mkP]
    simp only [star_star]
  · intro f g hg
    rw [Formalism.FourierDecayAlt.P.NFx3.kapOf_apply]
    exact (Formalism.FourierDecayAlt.P.NFx3.comm_ops_of X L0 hL0c
      (fun l i => Formalism.FourierDecayAlt.P.NFx3.sum_comm_of Pj _ (fun ρ => hPop ρ l i))
      (fun l i => Formalism.FourierDecayAlt.P.NFx3.sum_comm_of Pj _ (fun ρ => hPop ρ l i))).2
      (fun j => Formalism.FourierDecayAlt.P.NFx3.sum_comm_of Pj _ (fun ρ => hPfn ρ j))
      (fun j => Formalism.FourierDecayAlt.P.NFx3.sum_comm_of Pj _ (fun ρ => hPfn ρ j)) g hg
  · obtain ⟨A, hA⟩ := hLead (Wq →L[ℂ] Wp) P.k P.r z z' (Fin.last P.r) hz hz'
    have HA := fun (Φ : RadSp P.k P.r z z' π π') (c : Fin P.r → ℂ) (g : Mx P.k P.r) (hD : (c, g) ∈ DomR P.k P.r z z') (Y : ℂ) =>
      hA _ ((Φ : Fn P.k P.r (Wq →L[ℂ] Wp)) c) (Formalism.FourierDecayAlt.P.Qx8.Dp_open P.k P.r z z')
        (Formalism.FourierDecayAlt.P.Qx8.slice_FF hz hz' Φ.2 hD.1).1 g ⟨hD.2.1, hD.2.2⟩ Y
    have hm : mdim P.k P.r (Fin.last P.r) = P.k + 1 := Formalism.FourierDecayAlt.P.NFx3.mdim_last P.k P.r
    obtain ⟨C00, h00⟩ := Formalism.FourierDecayAlt.P.NFx3.rep_of X 0 0 (P.k + 1) 1 (A 0 0) (fun Φ c g hD Y => by
      have := (HA Φ c g hD Y).1; rw [hm] at this; rw [this]; rfl)
    obtain ⟨C01, h01⟩ := Formalism.FourierDecayAlt.P.NFx3.rep_of X 0 1 P.k (-X.fn 0) (A 0 1) (fun Φ c g hD Y => by
      have := (HA Φ c g hD Y).2.1; rw [hm, Nat.add_sub_cancel] at this
      rw [this, Formalism.FourierDecayAlt.P.NFx3.neg_fn_pt, smul_neg, smul_smul, mul_comm]; rfl)
    obtain ⟨C10, h10⟩ := Formalism.FourierDecayAlt.P.NFx3.rep_of X 1 0 P.k (-X.fn 2) (A 1 0) (fun Φ c g hD Y => by
      have := (HA Φ c g hD Y).2.2.1; rw [hm, Nat.add_sub_cancel] at this
      rw [this, Formalism.FourierDecayAlt.P.NFx3.neg_fn_pt, smul_neg, smul_smul, mul_comm]; rfl)
    obtain ⟨C11, h11⟩ := Formalism.FourierDecayAlt.P.NFx3.rep_of X 1 1 P.k 0 (A 1 1) (fun Φ c g hD Y => by
      have := (HA Φ c g hD Y).2.2.2; rw [hm, Nat.add_sub_cancel] at this
      rw [this]; simp)
    let m : Fin 2 → Fin 2 → ℕ := ![![P.k + 1, P.k], ![P.k, P.k]]
    let ℓ : Fin 2 → Fin 2 → Module.End ℂ (RadSp P.k P.r z z' π π') := ![![1, -X.fn 0], ![-X.fn 2, 0]]
    let Cc : Fin 2 → Fin 2 → ℕ → Module.End ℂ (RadSp P.k P.r z z' π π') := ![![C00, C01], ![C10, C11]]
    have hrep : ∀ Y a b, X.t Y a b = Y ^ (m a b) • ℓ a b + ∑ j ∈ Finset.range (m a b), Y ^ j • Cc a b j := by
      intro Y a b
      fin_cases a <;> fin_cases b
      · exact h00 Y
      · exact h01 Y
      · exact h10 Y
      · exact h11 Y
    have hmn : ∀ a b, m a b < P.k + 2 := by
      intro a b; fin_cases a <;> fin_cases b <;> simp [m]
    let D : Fin 2 → Fin 2 → ℕ → Module.End ℂ (RadSp P.k P.r z z' π π') := fun a b j =>
      if j < m a b then Cc a b j else if j = m a b then ℓ a b else 0
    have hpoly : ∀ Y a b, X.t Y a b = ∑ j ∈ Finset.range (P.k + 2), Y ^ j • D a b j := by
      intro Y a b
      rw [Formalism.FourierDecayAlt.P.NFx3.poly_pad (m a b) (P.k + 2) (hmn a b) (ℓ a b) (Cc a b) Y]
      exact hrep Y a b
    have hstar : ∀ (Y : ℂ) (j : ℕ), (starRingEnd ℂ) (Y ^ j) = (star Y) ^ j := fun Y j => by
      rw [map_pow]; rfl
    refine ⟨P.k + 2, fun a b j => Q.mkP (D a b j) (D b a j), fun Y a b => ?_, fun Y => ?_⟩
    · rw [hQQ, hpoly Y a b, hpoly (star Y) b a, ← Formalism.FourierDecayAlt.P.NFx3.sum_mkPair]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Formalism.FourierDecayAlt.P.NFx3.smul_mkPair, hstar]
    · rw [hQQ, hrep Y 1 0, hrep (star Y) 0 1]
      have e1 : m 1 0 = P.k := rfl
      have e2 : m 0 1 = P.k := rfl
      rw [e1, e2, ← mkadd, ← Formalism.FourierDecayAlt.P.NFx3.sum_mkPair]
      congr 1
      · rw [hζb, Formalism.FourierDecayAlt.P.NFx3.smul_mkPair, hstar, Formalism.FourierDecayAlt.P.NFx3.neg_mkPair]
        show Q.mkP (Y ^ P.k • -X.fn 2) (star Y ^ P.k • -X.fn 0) = _
        rw [smul_neg, smul_neg]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j < P.k := Finset.mem_range.mp hj
        rw [Formalism.FourierDecayAlt.P.NFx3.smul_mkPair, hstar]
        simp only [D, e1, e2, if_pos hj']
  · intro Y
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hZI Y
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hZI (star Y)
    simp only [hQQ, hζ, hζb, mkmul, mksub, mkadd]
    refine ⟨mkeq _ _ _ _ a1 ?_, mkeq _ _ _ _ a2 b6.symm, mkeq _ _ _ _ a3 b5.symm, mkeq _ _ _ _ a4 ?_,
      mkeq _ _ _ _ a5 b3.symm, mkeq _ _ _ _ a6 b2.symm⟩
    · rw [b4]; abel
    · rw [b1]; abel
  · intro Y a b g hg
    rw [hQQ]
    exact (Formalism.FourierDecayAlt.P.NFx3.comm_ops_of X L0 hL0c
      (fun l i => (hTC Wp Wq P z z' π π' hpl X l i).1 Y a b)
      (fun l i => (hTC Wp Wq P z z' π π' hpl X l i).1 (star Y) b a)).1 g hg

