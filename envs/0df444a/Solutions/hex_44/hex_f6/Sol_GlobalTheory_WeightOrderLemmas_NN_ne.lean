-- Prove2me | solution 1 for GlobalTheory.WeightOrderLemmas.NN_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:42:22.584509+00:00
-- url     : https://prove2.me/submissions/0ceb278b-de9f-4761-b14b-b515f4c5e379

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
import Theorems.hex_da.hex_1d.Thm_GlobalTheory_WeightOrderLemmas_aeval_scale
import Theorems.hex_1b.hex_90.Thm_GlobalTheory_WeightOrderLemmas_deg_of_scale
import Theorems.hex_fb.hex_b0.Thm_GlobalTheory_WeightOrderLemmas_shift_rename_self
import Theorems.hex_96.hex_78.Thm_GlobalTheory_WeightOrderLemmas_shift_rename_ne
import Theorems.hex_97.hex_60.Thm_GlobalTheory_WeightOrderLemmas_aeval_hw
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_aa.hex_cb.Thm_Formalism_GradedWeylDivisibility_dualWeylPoint
import Theorems.hex_94.hex_08.Thm_Formalism_GradedWeylDivisibility_hwMem
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WeightOrderLemmas
open MvPolynomial
open scoped MonomialOrder
open Formalism.GradedWeylDivisibility GlobalTheory.FrameRead
variable {Ix : Type} [Fintype Ix] [DecidableEq Ix] {p q n : ℕ} (h : p + q ≤ n) {K : Type} [Field K]
namespace GlobalTheory.WeightOrderLemmas
theorem _root_.solution [CharZero K] (t : Ix) (a : Row Ix p q → ℕ) (ha : Antitone fun i => a (t, Sum.inl i))
    (hb : Antitone fun i => a (t, Sum.inr i)) : NN h K t a ≠ ⊥ := by
  have hp : p ≤ n := by omega
  have hq : q ≤ n := by omega
  obtain ⟨hA1, hA2⟩ := (dualWeylPoint _ _ _ _ _).1 (hwMem K n p hp _ ha)
  obtain ⟨hB1, hB2⟩ := (dualWeylPoint _ _ _ _ _).1 (hwMem K n q hq _ hb)
  have hA := aeval_hw (K := K) hp fun i => a (t, Sum.inl i)
  have hB := aeval_hw (K := K) hq fun i => a (t, Sum.inr i)
  generalize hw K hp _ = A at *
  generalize hw K hq _ = B at *
  let G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) K) := Matrix.of fun a s => X (a, s)
  rw [Submodule.ne_bot_iff]
  refine ⟨aeval (fun v => X (v.1, cx h v.2)) A * aeval (fun v => G.adjugate (cy h v.2) (Fin.rev v.1)) B,
    ⟨rename (fun v => (((t, Sum.inl v.2), id v.1) : Lt Ix p q n)) A *
      rename (fun v => (((t, Sum.inr v.2), Fin.rev v.1) : Lt Ix p q n)) B, ?_, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · refine deg_of_scale fun d _ => ?_
    have e1 := aeval_scale (w := Prod.snd) hA1 (fun i => (C (d (t, Sum.inl i)) : MvPolynomial (Lt Ix p q n) K))
      (fun v => X ((t, Sum.inl v.2), v.1))
    have e2 := aeval_scale (w := Prod.snd) hB1 (fun i => (C (d (t, Sum.inr i)) : MvPolynomial (Lt Ix p q n) K))
      (fun v => X ((t, Sum.inr v.2), Fin.rev v.1))
    rw [map_mul, aeval_rename, aeval_rename]
    simp only [Function.comp_def, id]
    rw [e1, e2, rename_eq_aeval, rename_eq_aeval, Fintype.prod_prod_type, Finset.prod_eq_single t]
    · simp only [res, if_true, Fintype.prod_sum_type, map_mul, map_prod, map_pow, Function.comp_def]
      ring
    · intro s _ hs; simp [res, hs]
    · simp
  · intro s i i' hi c
    rw [map_mul, shift_rename_ne (ρ := fun j => (t, Sum.inr j)) Fin.rev (by simp)]
    congr 1
    by_cases hs : s = t
    · subst hs
      rw [shift_rename_self (ρ := fun j => (s, Sum.inl j)) (fun _ _ => by simp) id, hA2 _ _ hi]
    · rw [shift_rename_ne (ρ := fun j => (t, Sum.inl j)) id (by simp [Ne.symm hs])]
  · intro s i i' hi c
    rw [map_mul, shift_rename_ne (ρ := fun j => (t, Sum.inl j)) id (by simp)]
    congr 1
    by_cases hs : s = t
    · subst hs
      rw [shift_rename_self (ρ := fun j => (s, Sum.inr j)) (fun _ _ => by simp) Fin.rev, hB2 _ _ hi]
    · rw [shift_rename_ne (ρ := fun j => (t, Sum.inr j)) Fin.rev (by simp [Ne.symm hs])]
  · rw [map_mul, map_mul, aeval_rename, aeval_rename, ← AlgHom.comp_apply (blockEmb K t),
      ← AlgHom.comp_apply (blockEmb K t), comp_aeval, comp_aeval]
    congr 3
    · funext v
      simp [gen, blockEmb]
    · funext v
      have := congrFun (congrFun ((blockEmb K t).map_adjugate G) (cy h v.2)) (Fin.rev v.1)
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply] at this
      rw [this]
      simp only [Function.comp_def, val_inr]
      congr 2
      ext1 b k
      simp [gen, G, blockEmb]
  · intro e
    let ev : MvPolynomial (Fin n × Fin n) K →ₐ[K] K := aeval fun v => if v.1 = v.2 then 1 else 0
    have := congrArg ev e
    rw [map_mul, ← AlgHom.comp_apply ev, ← AlgHom.comp_apply ev, comp_aeval, comp_aeval, hA, hB] at this
    · simp at this
    · intro v
      have h1 := congrFun (congrFun (ev.map_adjugate G) (cy h v.2)) (Fin.rev v.1)
      have h2 : ev.mapMatrix G = 1 := by
        ext b k
        simp [ev, G, Matrix.one_apply]
      rw [h2, Matrix.adjugate_one, AlgHom.mapMatrix_apply, Matrix.map_apply] at h1
      rw [h1, Matrix.one_apply]
      congr 1
      simp only [cy, Fin.ext_iff, Fin.val_rev, eq_iff_iff]
      have := v.1.2
      have := v.2.2
      omega
    · intro v
      simp [ev, cx, Fin.ext_iff]
end GlobalTheory.WeightOrderLemmas
