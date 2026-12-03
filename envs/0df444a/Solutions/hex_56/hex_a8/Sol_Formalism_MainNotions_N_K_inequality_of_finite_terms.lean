-- Prove2me | solution 1 for Formalism.MainNotions.N.K.inequality_of_finite_terms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:38:54.619912+00:00
-- url     : https://prove2.me/submissions/16572a5f-91d7-4abb-a28b-27bd07c4a72a

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_5c.hex_d5.Def_Formalism_AdmissibleDesigns_HigherColumnInvariantsBound
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ab.hex_8b.Thm_Formalism_NG_epsMap_apply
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
attribute [local simp] Formalism.NG.epsMap_apply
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
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions Formalism.MainNotions.N
namespace Formalism.MainNotions.N.K
theorem _root_.solution (e : ℕ) (he : e ≠ 0) (eO : ℕ∞) (heO : eO = e) (lhs : ℕ∞) (what₂ cols qs : Finset ℕ)
    (rowLen h0d z : ℕ → ℕ∞) (e' j deg : ℕ → ℕ) (vδ s H0 : ℕ∞) (Sha : ℕ → ℕ∞) (hE t cB Nn : ℕ)
    (hR : ∀ w ∈ what₂, rowLen w ≠ ⊤) (hH : ∀ w ∈ cols, h0d w ≠ ⊤) (hv : vδ ≠ ⊤) (hs : s ≠ ⊤)
    (hSha : ∀ k ∈ Finset.Ioo 0 t, Sha k ≠ ⊤) (hH0 : H0 ≠ ⊤) (hz : ∀ w ∈ qs, z w ≠ ⊤)
    (hd : lhs ≤
      ∑ w ∈ what₂, rowLen w +
        ∑ w ∈ cols, (eO * (e' w : ℕ∞) + (j w : ℕ∞) * (eO * (e' w : ℕ∞) + vδ) + 2 * vδ + h0d w) + s +
        ∑ k ∈ Finset.Ioo 0 t, Sha k + eO * (hE : ℕ∞) +
        (t : ℕ∞) * eO * (cB : ℕ∞) * ∑ w ∈ what₂, ((deg w : ℕ∞) + 2) +
        4 * ((Nn : ℕ∞) + t) * ((cols.card : ℕ∞) + 1) * vδ +
        (t : ℕ∞) * (cols.card : ℕ∞) * H0 + (t : ℕ∞) * ∑ w ∈ qs, z w) :
    qU e lhs ≤
      ∑ w ∈ what₂, qU e (rowLen w) +
        ∑ w ∈ cols, ((e' w : ℚ) + (j w : ℚ) * ((e' w : ℚ) + qU e vδ) + 2 * qU e vδ + qU e (h0d w)) +
        qU e s + ∑ k ∈ Finset.Ioo 0 t, qU e (Sha k) + (hE : ℚ) +
        (t : ℚ) * (∑ w ∈ what₂, ((deg w : ℚ) + 2) * (cB : ℚ)) +
        4 * ((Nn : ℚ) + t) * ((cols.card : ℚ) + 1) * qU e vδ +
        (t : ℚ) * (cols.card : ℚ) * qU e H0 + (t : ℚ) * ∑ w ∈ qs, qU e (z w) := by
  subst heO
  obtain ⟨v, rfl⟩ := ENat.ne_top_iff_exists.mp hv
  obtain ⟨sn, rfl⟩ := ENat.ne_top_iff_exists.mp hs
  obtain ⟨h0n, rfl⟩ := ENat.ne_top_iff_exists.mp hH0
  have h1 : ∑ w ∈ what₂, rowLen w = ((∑ w ∈ what₂, (rowLen w).toNat : ℕ) : ℕ∞) := by
    rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun w hw => (ENat.natCast_toNat (hR w hw)).symm
  have h2 : ∑ w ∈ cols, ((e : ℕ∞) * (e' w : ℕ∞) + (j w : ℕ∞) * ((e : ℕ∞) * (e' w : ℕ∞) + (v : ℕ∞)) +
      2 * (v : ℕ∞) + h0d w) =
      ((∑ w ∈ cols, (e * e' w + j w * (e * e' w + v) + 2 * v + (h0d w).toNat) : ℕ) : ℕ∞) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [← ENat.natCast_toNat (hH w hw)]
    simp only [ENat.toNat_natCast]
    push_cast; ring
  have h3 : ∑ k ∈ Finset.Ioo 0 t, Sha k = ((∑ k ∈ Finset.Ioo 0 t, (Sha k).toNat : ℕ) : ℕ∞) := by
    rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun k hk => (ENat.natCast_toNat (hSha k hk)).symm
  have h4 : ∑ w ∈ qs, z w = ((∑ w ∈ qs, (z w).toNat : ℕ) : ℕ∞) := by
    rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun w hw => (ENat.natCast_toNat (hz w hw)).symm
  have h5 : ∑ w ∈ what₂, ((deg w : ℕ∞) + 2) = ((∑ w ∈ what₂, (deg w + 2) : ℕ) : ℕ∞) := by
    push_cast; rfl
  rw [h1, h2, h3, h4, h5] at hd
  norm_cast at hd
  have hl : lhs ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hd
  obtain ⟨L, rfl⟩ := ENat.ne_top_iff_exists.mp hl
  have hL := (ENat.natCast_le_natCast).mp hd
  have hq := (Nat.cast_le (α := ℚ)).mpr hL
  have heq : (e : ℚ) ≠ 0 := by exact_mod_cast he
  have hs1 : ∑ w ∈ what₂, qU e (rowLen w) = ((∑ w ∈ what₂, (rowLen w).toNat : ℕ) : ℚ) / e := by
    rw [Nat.cast_sum, Finset.sum_div]; rfl
  have hs2 : ∑ w ∈ cols, ((e' w : ℚ) + (j w : ℚ) * ((e' w : ℚ) + qU e (v : ℕ∞)) + 2 * qU e (v : ℕ∞) +
      qU e (h0d w)) =
      ((∑ w ∈ cols, (e * e' w + j w * (e * e' w + v) + 2 * v + (h0d w).toNat) : ℕ) : ℚ) / e := by
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [qU, ENat.toNat_natCast]
    push_cast
    field_simp
    try ring
  have hs3 : ∑ k ∈ Finset.Ioo 0 t, qU e (Sha k) = ((∑ k ∈ Finset.Ioo 0 t, (Sha k).toNat : ℕ) : ℚ) / e := by
    rw [Nat.cast_sum, Finset.sum_div]; rfl
  have hs4 : ∑ w ∈ qs, qU e (z w) = ((∑ w ∈ qs, (z w).toNat : ℕ) : ℚ) / e := by
    rw [Nat.cast_sum, Finset.sum_div]; rfl
  have hs5 : ∑ w ∈ what₂, ((deg w : ℚ) + 2) * (cB : ℚ) = ((∑ w ∈ what₂, (deg w + 2) : ℕ) : ℚ) * cB := by
    rw [Nat.cast_sum, Finset.sum_mul]; push_cast; rfl
  rw [hs1, hs2, hs3, hs4, hs5]
  simp only [qU, ENat.toNat_natCast]
  rw [div_le_iff₀ (by positivity)]
  refine hq.trans (le_of_eq ?_)
  push_cast
  field_simp
  try ring
end Formalism.MainNotions.N.K
