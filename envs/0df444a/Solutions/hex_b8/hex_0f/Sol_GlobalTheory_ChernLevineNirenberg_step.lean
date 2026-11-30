-- Prove2me | solution 1 for GlobalTheory.ChernLevineNirenberg.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:45:58.555831+00:00
-- url     : https://prove2.me/submissions/6bca9324-3210-4ee3-9e0e-8c6dc07bddcf

import Mathlib
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_93.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralBoundUnitPotentials
import Theorems.hex_81.hex_b2.Thm_GlobalTheory_ChernLevineNirenberg_continuous_of_smooth
import Theorems.hex_fb.hex_e3.Thm_GlobalTheory_ChernLevineNirenberg_mInt_neg
import Theorems.hex_8f.hex_31.Thm_GlobalTheory_ChernLevineNirenberg_cons_isPotential
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_ChernLevineNirenberg_cons_isPsh
import Theorems.hex_6f.hex_18.Thm_ReciprocityTheory_AnForm_M_byPartsSymm
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_6d.hex_59.Thm_ReciprocityTheory_AnForm_M_mIntAdd
import Theorems.hex_d4.hex_e7.Thm_ReciprocityTheory_AnForm_M_mIntLinear
import Theorems.hex_22.hex_e1.Thm_ReciprocityTheory_AnForm_M_mIntNonneg
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_a5.hex_90.Thm_ReciprocityTheory_AnForm_M_stokes


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory
open GlobalTheory.ChernLevineNirenberg
variable {X : Type} [TopologicalSpace X]
namespace GlobalTheory.ChernLevineNirenberg
theorem _root_.solution {n : ℕ} [CompactSpace X] [T2Space X] (A : FinHolAtlas (n + 1) X) (Om : LocPot X)
    (τ : Fin n → LocPot X) (w v : X → ℝ) (hOm : IsPotential A Om) (hOmP : IsPsh A Om)
    (hτ : ∀ i, IsPotential A (τ i)) (hτP : ∀ i, IsPsh A (τ i)) (hw : A.Smooth w)
    (hwP : IsPsh A (Om + LocPot.ofFun w)) (hv : A.Smooth v) (hv1 : ∀ x, -1 ≤ v x)
    (hv0 : ∀ x, v x ≤ 0) :
    mInt A (Fin.cons (Om + LocPot.ofFun v) τ) (fun x => -w x) ≤
        mInt A (Fin.cons Om τ) (fun x => -w x) + mInt A (Fin.cons Om τ) (fun _ => 1) := by
  have cw := continuous_of_smooth A w hw
  have cv := continuous_of_smooth A v hv
  have pv := isPotential_ofFun A v hv
  have pw := isPotential_ofFun A w hw
  have pOmw := isPotentialAdd A Om _ hOm pw
  have I : ∀ P, IsPotential A P → ∀ g : X → ℝ, Continuous g →
      MIntegrable A (Fin.cons P τ) g := fun P hP g hg =>
    mIntegrableCont A _ (cons_isPotential A P τ hP hτ) g hg
  have h1 := mIntAdd A Om (LocPot.ofFun v) τ hOm pv hτ (fun x => -w x)
    (I _ hOm _ cw.neg) (I _ pv _ cw.neg)
  have h1' : mInt A (Fin.cons (LocPot.ofFun v) τ) (fun x => -w x) =
      -mInt A (Fin.cons (LocPot.ofFun v) τ) w :=
    mInt_neg A _ (cons_isPotential A _ τ pv hτ) w cw
  have h2 := byPartsSymm A w v hw hv τ hτ
  have h3 := mIntAdd A Om (LocPot.ofFun w) τ hOm pw hτ v (I _ hOm _ cv) (I _ pw _ cv)
  have h4 : mInt A (Fin.cons Om τ) v ≤ 0 := by
    have := mIntNonneg A (Fin.cons Om τ) (cons_isPotential A _ τ hOm hτ)
      (cons_isPsh A _ τ hOmP hτP) (fun x => -v x) (fun x => by linarith [hv0 x])
    rw [mInt_neg A _ (cons_isPotential A _ τ hOm hτ) v cv] at this
    linarith
  have h5 : 0 ≤ mInt A (Fin.cons (Om + LocPot.ofFun w) τ) v +
      mInt A (Fin.cons (Om + LocPot.ofFun w) τ) (fun _ => 1) := by
    have := mIntNonneg A (Fin.cons (Om + LocPot.ofFun w) τ) (cons_isPotential A _ τ pOmw hτ)
      (cons_isPsh A _ τ hwP hτP) (fun x => 1 * v x + 1) (fun x => by linarith [hv1 x])
    rw [mIntLinear A _ (cons_isPotential A _ τ pOmw hτ) 1 v (fun _ => 1) (I _ pOmw _ cv)
      (I _ pOmw _ continuous_const)] at this
    linarith
  have h6 := mIntAdd A Om (LocPot.ofFun w) τ hOm pw hτ (fun _ => 1)
    (I _ hOm _ continuous_const) (I _ pw _ continuous_const)
  have h7 := stokes A w hw τ hτ
  linarith
end GlobalTheory.ChernLevineNirenberg
