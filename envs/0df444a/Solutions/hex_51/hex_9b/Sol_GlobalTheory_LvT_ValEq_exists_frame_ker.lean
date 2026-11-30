-- Prove2me | solution 1 for GlobalTheory.LvT.ValEq.exists_frame_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:49:04.735456+00:00
-- url     : https://prove2.me/submissions/13e65942-0fae-4ae8-8ed7-a9c9d1919aba

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_f2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValueLatticeAddSubgroupSmulMoveLaws
import Theorems.hex_50.hex_89.Thm_GlobalTheory_LvT_ValEq_mem_std
import Theorems.hex_15.hex_a2.Thm_GlobalTheory_LvT_ValEq_f_sum
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.ValEq
open Formalism.BasicNotions Classical NumberField GlobalTheory.LvT
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
variable {q : ℕ} {F : Type} [Field F] {Lc : LocF q F} {n : ℕ}
namespace GlobalTheory.LvT.ValEq
theorem _root_.solution (p : LocF.PP Lc n) :
    ∃ h : GL (Fin n) Lc.K, ∀ x, Matrix.mulVec (h : Matrix (Fin n) (Fin n) Lc.K) x ∈ p.ker ↔ x ∈ Lc.std n := by
  obtain ⟨h, hh⟩ := p.2.lat
  set e : Fin n → Fin n → Lc.K := fun b => Matrix.mulVec (h : Matrix (Fin n) (Fin n) Lc.K) (Pi.single b 1) with he
  have heL : ∀ b, e b ∈ p.1.L := fun b => (hh _).2 (by
    rw [mem_std]; intro c
    by_cases h : c = b
    · subst h; simp
    · simp [h])
  have hf : ∀ y : Fin n → Lc.O, p.1.f (Matrix.mulVec (h : Matrix (Fin n) (Fin n) Lc.K) (fun b => (y b : Lc.K))) =
      ∑ b, Lc.res (y b) * p.1.f (e b) := by
    intro y
    rw [← f_sum p _ y e heL]
    congr 1
    ext a
    simp [he, Matrix.mulVec, dotProduct, Finset.sum_apply, Subring.smul_def, mul_comm]
  obtain ⟨a, ha⟩ : ∃ a, p.1.f (e a) ≠ 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨x, hx⟩ := p.2.ne
    have hxL : x ∈ p.1.L := by
      by_contra h'; exact hx (p.2.off x h')
    set y := Matrix.mulVec ((h⁻¹ : GL (Fin n) Lc.K) : Matrix (Fin n) (Fin n) Lc.K) x with hy
    have hxy : Matrix.mulVec (h : Matrix (Fin n) (Fin n) Lc.K) y = x := by
      rw [hy, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
    have hyS := (mem_std _).1 ((hh y).1 (hxy ▸ hxL))
    have := hf fun b => ⟨y b, hyS b⟩
    apply hx
    rw [← hxy]
    simpa [hne] using this
  choose c0 hc0 using fun b => Lc.res_surj (p.1.f (e b) / p.1.f (e a))
  let c : Fin n → Lc.O := Function.update c0 a 1
  have hca : c a = 1 := by simp [c]
  have hc : ∀ b, Lc.res (c b) * p.1.f (e a) = p.1.f (e b) := by
    intro b
    by_cases hb : b = a
    · subst hb; simp [hca]
    · simp only [c, Function.update_of_ne hb, hc0]; field_simp
  let m : Matrix (Fin n) (Fin n) Lc.K := Matrix.updateRow 1 a fun b => ((q : Lc.K))⁻¹ * (c b : Lc.K)
  have hma : ∀ y, m.mulVec y a = ((q : Lc.K))⁻¹ * ∑ b, (c b : Lc.K) * y b := by
    intro y
    simp [m, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hmb : ∀ y b, b ≠ a → m.mulVec y b = y b := by
    intro y b hb
    simp [m, Matrix.mulVec, Matrix.updateRow_ne hb, dotProduct, Matrix.one_apply]
  have hsplit : ∀ y : Fin n → Lc.K, ∑ b, (c b : Lc.K) * y b = y a + ∑ b ∈ Finset.univ.erase a, (c b : Lc.K) * y b := by
    intro y
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hca]; simp
  have hq := Lc.q_ne
  have hu : IsUnit m := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro y y' hyy
    have hb : ∀ b, b ≠ a → y b = y' b := fun b hb => by rw [← hmb y b hb, ← hmb y' b hb, hyy]
    have h1 := congrFun hyy a
    rw [hma, hma, hsplit, hsplit] at h1
    have h2 := mul_left_cancel₀ (inv_ne_zero hq) h1
    rw [Finset.sum_congr rfl fun b hb' => by rw [hb b (Finset.ne_of_mem_erase hb')]] at h2
    funext b
    by_cases hba : b = a
    · subst hba; exact add_right_cancel h2
    · exact hb b hba
  have key : ∀ y, Matrix.mulVec (h : Matrix (Fin n) (Fin n) Lc.K) y ∈ p.ker ↔ m.mulVec y ∈ Lc.std n := by
    intro y
    have hres : ∀ hy : ∀ b, y b ∈ Lc.O, p.1.f (Matrix.mulVec (h : Matrix (Fin n) (Fin n) Lc.K) y) = 0 ↔
        ∃ t : Lc.O, ∑ b, (c b : Lc.K) * y b = (q : Lc.K) * t := by
      intro hy
      have h1 := hf fun b => ⟨y b, hy b⟩
      have h2 := Lc.res_ker (∑ b, c b * ⟨y b, hy b⟩)
      have h3 : ∑ b, Lc.res ⟨y b, hy b⟩ * p.1.f (e b) = Lc.res (∑ b, c b * ⟨y b, hy b⟩) * p.1.f (e a) := by
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← hc b, map_mul]; ring
      have h4 : ((∑ b, c b * ⟨y b, hy b⟩ : Lc.O) : Lc.K) = ∑ b, (c b : Lc.K) * y b := by
        push_cast; rfl
      rw [h4] at h2
      rw [← h2]
      change p.1.f (Matrix.mulVec (h : Matrix (Fin n) (Fin n) Lc.K) y) = _ at h1
      rw [h1, h3, mul_eq_zero, or_iff_left ha]
    constructor
    · rintro ⟨h1, h2⟩
      have hy := (mem_std _).1 ((hh y).1 h1)
      obtain ⟨t, ht⟩ := (hres hy).1 h2
      rw [mem_std]
      intro b
      by_cases hb : b = a
      · subst hb
        rw [hma, ht, inv_mul_cancel_left₀ hq]; exact t.2
      · rw [hmb _ _ hb]; exact hy b
    · intro h1
      rw [mem_std] at h1
      have ht : ∑ b, (c b : Lc.K) * y b = (q : Lc.K) * (⟨_, h1 a⟩ : Lc.O) := by
        simp only [hma]; rw [mul_inv_cancel_left₀ hq]
      have hy : ∀ b, y b ∈ Lc.O := by
        intro b
        by_cases hb : b = a
        · subst hb
          have : y b = (q : Lc.K) * m.mulVec y b - ∑ b' ∈ Finset.univ.erase b, (c b' : Lc.K) * y b' := by
            rw [eq_sub_iff_add_eq, ← hsplit, ht]
          rw [this]
          refine Lc.O.sub_mem (Lc.O.mul_mem (natCast_mem _ _) (h1 b)) (Lc.O.sum_mem fun b' hb' => Lc.O.mul_mem (c b').2 ?_)
          rw [← hmb y b' (Finset.ne_of_mem_erase hb')]; exact h1 b'
        · rw [← hmb y b hb]; exact h1 b
      exact ⟨(hh y).2 ((mem_std _).2 hy), (hres hy).2 ⟨_, ht⟩⟩
  obtain ⟨mu, hmu⟩ := hu
  refine ⟨h * mu⁻¹, fun x => ?_⟩
  rw [Units.val_mul, ← Matrix.mulVec_mulVec, key, Matrix.mulVec_mulVec, ← hmu, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, Matrix.one_mulVec]
end GlobalTheory.LvT.ValEq
