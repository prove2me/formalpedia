-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_errDiv_le_889ccbe4fe50
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:47:13.237137+00:00
-- url     : https://prove2.me/submissions/f71d9ad3-8da8-41f5-9970-8ca2a31d5afd

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_c9.hex_6f.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLCurveA
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_fe.hex_e2.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureA
import Definitions.hex_63.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_GreenMassError
import Definitions.hex_a0.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_SystemIndependence
import Definitions.hex_02.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceRate
import Definitions.hex_b5.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassError
import Theorems.hex_7c.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_formNonneg_of_posPot_3c3408826deb
import Theorems.hex_46.hex_29.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_formNonneg_pullback_95f0e4378312
import Theorems.hex_25.hex_23.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_smooth_comp_holoMap_a66d6dae13cb
import Theorems.hex_3a.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_mInt_le_of_abs_le_b89e41c36e78
import Theorems.hex_05.hex_75.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_one_le_exp_one_9805f5061f5d
import Theorems.hex_2b.hex_11.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_abs_gap_le_7b8be87e60d7
import Theorems.hex_72.hex_43.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_isPotential_alt_c652c106eeb2
import Theorems.hex_ec.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_continuous_gap_a40bfac33268
import Theorems.hex_0e.hex_14.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_locPot_add___5019fd99b813
import Theorems.hex_6f.hex_95.Thm_ReciprocityTheory_AnForm_M_PLC_mInt_congr_phi
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_05.hex_63.Thm_ReciprocityTheory_AnForm_M_isPotentialPullback
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_1c.hex_32.Thm_ReciprocityTheory_AnForm_M_massIndep
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_a5.hex_92.Thm_ReciprocityTheory_AnForm_M_sncClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology
open ReciprocityTheory.AnForm (levi)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPosPot HoloMap mInt MIntegrable)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.GreenMassError
variable {D : ℕ} {W : Type} [TopologicalSpace W]
namespace GroundTheory.Heights₂.Heights.AnalyticLimit.GreenMassError
theorem _root_.solution [CompactSpace W] [T2Space W] (S : UIData D W) (a : ℕ) (ha : a < D + 1)
    {t₀ t : ℝ} (ht : 0 < t) (htt : t ≤ t₀) (h0 : S.ell₀ ≤ ell t₀) (he : Real.exp 1 ≤ ell t₀) :
    S.errDiv a ha t₀ t ≤ ∑ k, (S.mult k : ℝ) * (nearBound S.C t₀ *
      mInt (S.B k) (restrictForms (S.comp k) (restForms S.Om.pot S.th a)) (fun _ => 1) +
        |S.C₁| * (|S.CE| * (Real.log (ell t₀) ^ (D + 1) / ell t₀))) := by
  have ht0 : 0 < t₀ := ht.trans_le htt
  have h0t : S.ell₀ ≤ ell t :=
    h0.trans (Real.log_le_log (inv_pos.2 ht0) (inv_anti₀ ht htt))
  unfold UIData.errDiv UIData.divInt
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have : CompactSpace (S.comp k) := isCompact_iff_compactSpace.mp
    (ReciprocityTheory.AnForm.M.sncClosed S.A S.L S.s S.mult S.comp S.s_snc k).isCompact
  have hholo := S.B_holo k
  have hpotW : ∀ i : Fin D, IsPotential S.A (restForms S.Om.pot (S.T t) a i) := by
    intro i
    unfold restForms
    split_ifs
    · exact isPotential_alt S ht h0t _
    · exact S.Om.isPot
  have hpot : ∀ i, IsPotential (S.B k) (restrictForms (S.comp k) (S.rest a t) i) := fun i =>
    ReciprocityTheory.AnForm.M.isPotentialPullback S.A (S.B k) Subtype.val hholo _ (hpotW i)
  have hnnW : ∀ i : Fin D, FormNonneg S.A S.Yo (restForms S.Om.pot (S.T t) a i) := by
    intro i
    unfold restForms
    split_ifs
    · exact (S.form _ t ht h0t).1.nonneg
    · exact formNonneg_of_posPot S.A S.Yo _ S.Om.pos
  have hnn : ∀ i, FormNonneg (S.B k) (Subtype.val ⁻¹' S.Yo)
      (restrictForms (S.comp k) (S.rest a t) i) := fun i =>
    formNonneg_pullback S.A (S.B k) Subtype.val hholo S.Yo _ (hpotW i) (hnnW i)
  have hg := ReciprocityTheory.AnForm.M.mIntegrableCont (S.B k) _ hpot _
    ((continuous_gap S a ha ht htt h0).comp continuous_subtype_val)
  have htail := S.tailComp k a (Nat.lt_succ_iff.mp ha) t ht h0t (ell t₀) he
  have key := mInt_le_of_abs_le (S.B k) (Subtype.val ⁻¹' S.Yo) _ hpot hnn (S.bdComp_analytic k)
    (S.bdComp_interior k) hg htail.1 (nearBound S.C t₀) |S.C₁| (fun z hz => by
      have hb := abs_gap_le S a ha ht htt h0 he hz
      have hind : (tail (Subtype.val ⁻¹' S.Yo) (S.r ∘ Subtype.val) (ell t₀)).indicator
          (fun x => Real.log ((S.r ∘ Subtype.val) x)) z =
          (tail S.Yo S.r (ell t₀)).indicator (fun y => Real.log (S.r y)) z.val := by
        rfl
      rw [hind]
      exact hb)
  have hmass : mInt (S.B k) (restrictForms (S.comp k) (S.rest a t)) (fun _ => 1) =
      mInt (S.B k) (restrictForms (S.comp k) (restForms S.Om.pot S.th a)) (fun _ => 1) := by
    have hpotθ : ∀ i, IsPotential (S.B k)
        (restrictForms (S.comp k) (restForms S.Om.pot S.th a) i) := by
      intro i
      refine ReciprocityTheory.AnForm.M.isPotentialPullback S.A (S.B k) Subtype.val hholo _ ?_
      unfold restForms
      split_ifs
      · exact (S.form _ t ht h0t).1.th_pot
      · exact S.Om.isPot
    have hsm : ∀ i, (S.B k).Smooth ((fun i : Fin D => if (i : ℕ) < a then
        S.u i.castSucc t ∘ Subtype.val else fun _ => (0 : ℝ)) i) := by
      intro i
      dsimp only
      split_ifs
      · exact smooth_comp_holoMap S.A (S.B k) Subtype.val hholo (S.form _ t ht h0t).2
      · exact fun _ => contDiffOn_const
    rw [← ReciprocityTheory.AnForm.M.massIndep (S.B k) _ _ hpotθ hsm]
    apply ReciprocityTheory.AnForm.M.PLC.mInt_congr_phi
    intro i x y
    simp only [restrictForms, restForms, UIData.rest, UIData.T, curForms, potForm]
    split_ifs <;> simp [locPot_add_φ, LocPot.ofFun, LocPot.pullback]
  rw [hmass] at key
  have hℓ : 0 < ell t₀ := lt_of_lt_of_le (Real.exp_pos 1) he
  have hlog : 0 ≤ Real.log (ell t₀) := Real.log_nonneg (one_le_exp_one.trans he)
  have htb := htail.2.trans (show S.CE * Real.log (ell t₀) ^ (D + 1) / ell t₀ ≤
      |S.CE| * (Real.log (ell t₀) ^ (D + 1) / ell t₀) by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (div_nonneg (pow_nonneg hlog _) hℓ.le))
  have := mul_le_mul_of_nonneg_left htb (abs_nonneg S.C₁)
  unfold UIData.rest UIData.T at key ⊢
  linarith
end GroundTheory.Heights₂.Heights.AnalyticLimit.GreenMassError
