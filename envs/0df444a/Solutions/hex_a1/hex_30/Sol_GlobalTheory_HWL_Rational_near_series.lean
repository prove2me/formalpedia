-- Prove2me | solution 1 for GlobalTheory.HWL.Rational.near_series
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:17:24.724497+00:00
-- url     : https://prove2.me/submissions/33d35859-e78e-4111-ada1-23abacd08912

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_f6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixFrobeniusSubOneBijectiveModSubring
import Definitions.hex_6f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicClosed
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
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
attribute [local simp] GlobalTheory.Decompl.crd_tmul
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


section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Decompl
namespace GlobalTheory.HWL.Rational
section Abstract
variable {R E B : Type} [CommRing R] [CommRing E] [CommRing B] {p : ℕ}
variable {O : Type} [CommRing O] {n : ℕ}
private theorem near_mono_lemma {A : Type} [CommRing A] (ι : A →+* R) (τ : A) {m : ℕ} {x : R}
    (h : Near ι p (ι τ) (m + 1) x) : Near ι p (ι τ) m x := by
  obtain ⟨a, r, hx⟩ := h
  exact ⟨τ * a, r, by rw [hx, map_mul, pow_succ]; ring⟩
end Abstract
end GlobalTheory.HWL.Rational
end

set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Decompl
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Rational
variable {R E B : Type} [CommRing R] [CommRing E] [CommRing B] {p : ℕ}
variable {O : Type} [CommRing O] {n : ℕ}
namespace GlobalTheory.HWL.Rational
theorem _root_.solution (ι : B →+* R) (io : LetA O n →+* B) (hu : IsUnit (ι (io letπ)))
    (h0 : ∀ c : ZMod n → O, Near ι p (ι (io letπ)) 1 (ι (io fun i => PowerSeries.C (c i))) →
      ∀ i, (p : O) ∣ c i) (m : ℕ) :
    ∀ a : LetA O n, Near ι p (ι (io letπ)) m (ι (io a)) →
      ∃ a1 a2 : LetA O n, a = letπ ^ m * a1 + (p : LetA O n) * a2 := by
  obtain ⟨u, hu'⟩ := hu
  induction m with
  | zero => intro a _; exact ⟨a, 0, by ring⟩
  | succ m ih =>
    intro a ha
    obtain ⟨a1, a2, h12⟩ := ih a (near_mono_lemma ι (io letπ) ha)
    obtain ⟨b, r, hb⟩ := ha
    obtain ⟨c, hc⟩ : ∃ c : ZMod n → O, c = fun i => PowerSeries.constantCoeff (a1 i) := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s : LetA O n,
        a1 = letπ * s + (fun i => PowerSeries.C (c i) : LetA O n) :=
      ⟨fun i => PowerSeries.mk fun j => PowerSeries.coeff (j + 1) (a1 i), funext fun i => by
        rw [hc]; exact PowerSeries.eq_X_mul_shift_add_const (a1 i)⟩
    have h12' : a = letπ ^ m * (letπ * s + (fun i => PowerSeries.C (c i) : LetA O n)) +
        (p : LetA O n) * a2 := by
      rw [← hs]; exact h12
    have E2 := congrArg (fun z => ι (io z)) h12'
    simp only [map_add, map_mul, map_pow, map_natCast] at E2
    have hVm : (↑u⁻¹ : R) ^ m * ι (io letπ) ^ m = 1 := by
      rw [← mul_pow, ← hu', Units.inv_mul, one_pow]
    have hnear1 : Near ι p (ι (io letπ)) 1 (ι (io fun i => PowerSeries.C (c i))) := by
      refine ⟨b - io s, ↑u⁻¹ ^ m * (r - ι (io a2)), ?_⟩
      rw [map_sub]
      linear_combination (↑u⁻¹ : R) ^ m * hb - (↑u⁻¹ : R) ^ m * E2 -
        (ι (io fun i => PowerSeries.C (c i)) - ι (io letπ) * ι b + ι (io letπ) * ι (io s)) * hVm
    choose c' hc' using h0 c hnear1
    have hC : (fun i => PowerSeries.C (c i) : LetA O n) =
        (p : LetA O n) * (fun i => PowerSeries.C (c' i) : LetA O n) := funext fun i => by
      show PowerSeries.C (c i) = (p : PowerSeries O) * PowerSeries.C (c' i)
      rw [hc' i, map_mul, map_natCast]
    refine ⟨s, letπ ^ m * (fun i => PowerSeries.C (c' i) : LetA O n) + a2, ?_⟩
    linear_combination h12 + letπ ^ m * hs + letπ ^ m * hC
end GlobalTheory.HWL.Rational
