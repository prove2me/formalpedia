-- Prove2me | solution 1 for GlobalTheory.TwistRowType.block_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:48:54.179524+00:00
-- url     : https://prove2.me/submissions/7f5b38bc-67fe-459c-b370-10a4cc0804ff

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_75.hex_65.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaQuotientCharMulInvEqOne
import Theorems.hex_03.hex_de.Thm_GlobalTheory_TwistRowType_redHom_apply
import Theorems.hex_50.hex_34.Thm_GlobalTheory_TwistRowType_mem_parL
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.TwistRowType
variable {E : Type} [Field E] [NumberField E]
variable [StarRing E]
namespace GlobalTheory.TwistRowType
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (q : ℕ) (hq0 : q ≠ 0) (hq : (q : 𝓞 E) ∈ P.asIdeal) (kj n : ℕ)
    {g : Sp E (n + 0) ≃ₗ[E] Sp E (n + 0)} (hg : g ∈ stabL E (n + 0) (stdAt E (n + 0) P))
    (hg' : g⁻¹ ∈ stabL E (n + 0) (stdAt E (n + 0) P)) (hp : g ∈ stabL E (n + 0) (LocE.parL P q kj n 0)) :
    (redHom P).mapMatrix (blockD P kj n hg * blockD P kj n hg') = 1 := by
  classical
  have hI1 : IntAt P (1 : E) := by simpa using IntAt.coe P 1
  have hI0 : IntAt P (0 : E) := by simpa using IntAt.coe P 0
  rcases le_or_gt kj n with hkn | hkn
  swap
  · ext s t
    exfalso
    have := s.2
    omega
  set h := g⁻¹ with hh

  have hent : ∀ (f : Sp E (n + 0) ≃ₗ[E] Sp E (n + 0)) (i j : ℕ) (hi : i < n + 0) (hj : j < n + 0),
      Loc.atN (f (Loc.eN E (n + 0) j)) i = LinearMap.toMatrix' f.toLinearMap ⟨i, hi⟩ ⟨j, hj⟩ := by
    intro f i j hi hj
    rw [LinearMap.toMatrix'_apply, LinearEquiv.coe_coe, Loc.atN, dif_pos hi]
    have he : Loc.eN E (n + 0) j = Pi.single (⟨j, hj⟩ : Fin (n + 0)) (1 : E) := by
      funext l
      simp [Loc.eN, Pi.single_apply, Fin.ext_iff]
    rw [he]
  have hMM : LinearMap.toMatrix' g.toLinearMap * LinearMap.toMatrix' h.toLinearMap = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    apply LinearMap.ext
    intro x
    exact g.apply_symm_apply x

  have hpar : ∀ x, g x ∈ LocE.parL P q kj n 0 ↔ x ∈ LocE.parL P q kj n 0 := hp
  have hq0E : (q : E) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  have hqI : IntAt P (q : E) := by simpa using IntAt.coe P (q : 𝓞 E)
  have hredq : redP P (q : E) = 0 := by
    have hc := reduction_coe P (q : 𝓞 E)
    rw [map_natCast] at hc
    rw [hc, Ideal.Quotient.eq_zero_iff_mem]
    exact hq
  have hlow : ∀ u, u < kj → ∀ s, kj + s < n →
      redP P (Loc.atN (g (Loc.eN E (n + 0) u)) (kj + s)) = 0 := by
    intro u hu s hs
    have hmem : Loc.eN E (n + 0) u ∈ LocE.parL P q kj n 0 := by
      rw [mem_parL]
      intro i
      unfold Loc.eN
      by_cases hi : i.1 = u
      · have hc : ¬ (kj ≤ i.1 ∧ i.1 < n) := by omega
        rw [if_pos hi, if_neg hc]
        simpa using hI1
      · rw [if_neg hi, mul_zero]
        exact hI0
    have h2 := (mem_parL P q kj n _).1 ((hpar _).2 hmem) ⟨kj + s, by omega⟩
    have hc : kj ≤ kj + s ∧ kj + s < n := ⟨by omega, hs⟩
    simp only [hc, and_self, ite_true, zpow_one] at h2
    have hval : Loc.atN (g (Loc.eN E (n + 0) u)) (kj + s) =
        (q : E) * ((q : E)⁻¹ * g (Loc.eN E (n + 0) u) ⟨kj + s, by omega⟩) := by
      rw [Loc.atN, dif_pos (by omega : kj + s < n + 0), ← mul_assoc, mul_inv_cancel₀ hq0E, one_mul]
    rw [hval, reduction_mul hqI h2, hredq, zero_mul]

  have hid : ∀ s t : Fin (n - kj), ∑ u ∈ Finset.range (n + 0),
      Loc.atN (g (Loc.eN E (n + 0) u)) (kj + s.1) * Loc.atN (h (Loc.eN E (n + 0) (kj + t.1))) u =
      if s = t then 1 else 0 := by
    intro s t
    have hs : kj + s.1 < n + 0 := by omega
    have ht : kj + t.1 < n + 0 := by omega
    have h3 := congrFun (congrFun hMM ⟨kj + s.1, hs⟩) ⟨kj + t.1, ht⟩
    rw [Matrix.mul_apply, Matrix.one_apply] at h3
    rw [← Fin.sum_univ_eq_sum_range]
    convert h3 using 1
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [hent g _ _ hs u.2, hent h _ _ u.2 ht]
    · simp [Fin.ext_iff]
  ext s t
  rw [RingHom.mapMatrix_apply, Matrix.map_apply]
  set X := (blockD P kj n hg * blockD P kj n hg') s t with hXdef
  set Y : intSub P := ∑ u ∈ Finset.range kj,
    (⟨Loc.atN (g (Loc.eN E (n + 0) u)) (kj + s.1), intAt_entry P hg _ _⟩ : intSub P) *
      ⟨Loc.atN (h (Loc.eN E (n + 0) (kj + t.1))) u, intAt_entry P hg' _ _⟩ with hYdef
  have hY : ((Y : intSub P) : E) = ∑ u ∈ Finset.range kj,
      Loc.atN (g (Loc.eN E (n + 0) u)) (kj + s.1) * Loc.atN (h (Loc.eN E (n + 0) (kj + t.1))) u := by
    rw [hYdef]
    push_cast
    rfl
  have hXE : ((X : intSub P) : E) = ∑ x ∈ Finset.range (n - kj),
      Loc.atN (g (Loc.eN E (n + 0) (kj + x))) (kj + s.1) *
        Loc.atN (h (Loc.eN E (n + 0) (kj + t.1))) (kj + x) := by
    rw [hXdef, Matrix.mul_apply]
    push_cast
    rw [← Fin.sum_univ_eq_sum_range (fun x => Loc.atN (g (Loc.eN E (n + 0) (kj + x))) (kj + s.1) *
        Loc.atN (h (Loc.eN E (n + 0) (kj + t.1))) (kj + x)) (n - kj)]
    rfl
  have hsum := hid s t
  rw [show Finset.range (n + 0) = Finset.range (kj + (n - kj)) from congrArg _ (by omega),
    Finset.sum_range_add] at hsum
  have hXY : X + Y = (1 : Matrix (Fin (n - kj)) (Fin (n - kj)) (intSub P)) s t := by
    apply Subtype.ext
    rw [Matrix.one_apply]
    show (X : E) + (Y : E) = _
    rw [hXE, hY, add_comm, hsum]
    split_ifs <;> rfl
  have hred : redHom P Y = 0 := by
    rw [hYdef, map_sum]
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [map_mul]
    simp only [redHom_apply]
    rw [hlow u (Finset.mem_range.1 hu) s.1 (by omega), zero_mul]
  have h4 := congrArg (redHom P) hXY
  rw [map_add, hred, add_zero] at h4
  rw [h4, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp
end GlobalTheory.TwistRowType
