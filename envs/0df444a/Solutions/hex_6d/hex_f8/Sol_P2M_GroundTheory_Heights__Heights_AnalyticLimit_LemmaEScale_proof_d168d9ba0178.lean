-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_LemmaEScale_proof_d168d9ba0178
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:04:44.351482+00:00
-- url     : https://prove2.me/submissions/99747e41-bd42-4850-868e-8f8023603062

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_4a.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaEScale
import Definitions.hex_5c.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLemmaEScale
import Theorems.hex_b7.hex_17.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_isPsh_of___eq_884b2003ae73
import Theorems.hex_4f.hex_55.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_mInt_rsmul_all_c39477c9a46e
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_37.hex_76.Thm_ReciprocityTheory_AnForm_M_isPotentialRsmul
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_4d.hex_24.Thm_ReciprocityTheory_AnForm_M_isPshAdd
import Theorems.hex_67.hex_b3.Thm_ReciprocityTheory_AnForm_M_isPshRsmul
import Theorems.hex_6c.hex_c9.Thm_ReciprocityTheory_AnForm_M_mIntRsmul
import Theorems.hex_02.hex_61.Thm_ReciprocityTheory_AnForm_M_mIntSymm
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_a1.hex_64.Thm_ReciprocityTheory_AnForm_M_maMeasureMono
import Theorems.hex_10.hex_40.Thm_ReciprocityTheory_AnForm_M_maMeasure_thm
import Theorems.hex_da.hex_6f.Thm_ReciprocityTheory_AnForm_M_st_mInt_congr_phi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPsh mInt maMeasure isPotentialAdd
  isPotentialRsmul isPotential_ofFun isPshAdd isPshRsmul maMeasureMono maMeasure_thm mIntegrableCont
  mIntSymm mIntRsmul st_mInt_congr_phi)
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace LemmaEScale
theorem _root_.solution : LemmaEScale.Statement := by
  intro D X _ _ _ A Om M v hM hv hpsh
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  have hM0 : M ≠ 0 := by positivity
  have hP : ∀ i, IsPotential A (potForm Om.pot (v i)) := fun i =>
    isPotentialAdd A _ _ Om.isPot (isPotential_ofFun A _ (hv i))
  have hW : ∀ i, IsPotential A (potForm Om.pot fun x => v i x / M) := fun i =>
    isPotentialAdd A _ _ Om.isPot (isPotential_ofFun A _ fun j => (hv i j).div_const M)
  have hQ := isPotentialRsmul A (M - 1) _ Om.isPot
  have hQpsh := isPshRsmul A (M - 1) _ (by linarith) Om.isPot Om.isPsh
  refine ⟨fun i => ?_, fun g hg hg0 => ?_⟩
  · have h1 := isPshRsmul A M⁻¹ _ (by positivity) (hP i) (hpsh i)
    have h2 := isPshRsmul A (1 - M⁻¹) _ (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hM)
      Om.isPot Om.isPsh
    refine isPsh_of_φ_eq (isPshAdd A _ _ (isPotentialRsmul A _ _ (hP i))
      (isPotentialRsmul A _ _ Om.isPot) h1 h2) (fun x y hy => ⟨hy, hy.1⟩) ?_
    funext x y
    show Om.pot.φ x y + v i y / M = M⁻¹ * (Om.pot.φ x y + v i y) + (1 - M⁻¹) * Om.pot.φ x y
    field_simp
    ring
  have hmono := maMeasureMono A _ (fun _ => Om.pot.rsmul (M - 1)) hP hpsh (fun _ => hQ)
    (fun _ => hQpsh)
  have hS : ∀ i, IsPotential A (potForm Om.pot (v i) + Om.pot.rsmul (M - 1)) := fun i =>
    isPotentialAdd A _ _ (hP i) hQ
  have hSpsh : ∀ i, IsPsh A (potForm Om.pot (v i) + Om.pot.rsmul (M - 1)) := fun i =>
    isPshAdd A _ _ (hP i) hQ (hpsh i) hQpsh
  obtain ⟨_, hT'⟩ := maMeasure_thm A _ hP hpsh
  obtain ⟨_, hS'⟩ := maMeasure_thm A _ hS hSpsh
  have hgm := hg.measurable
  have e1 := (hT' g hgm).2 (mIntegrableCont A _ hP g hg)
  have e2 := (hS' g hgm).2 (mIntegrableCont A _ hS g hg)
  have hint := (hS' g hgm).1.1 (mIntegrableCont A _ hS g hg)
  have hle : mInt A (fun i => potForm Om.pot (v i)) g ≤
      mInt A (fun i => potForm Om.pot (v i) + Om.pot.rsmul (M - 1)) g := by
    rw [e1, e2]
    exact integral_mono_measure hmono (Filter.Eventually.of_forall hg0) hint
  have e3 : mInt A (fun i => potForm Om.pot (v i) + Om.pot.rsmul (M - 1)) g =
      mInt A (fun i => (potForm Om.pot fun x => v i x / M).rsmul M) g := by
    refine st_mInt_congr_phi A (fun i => ?_) g
    funext x y
    show Om.pot.φ x y + v i y + (M - 1) * Om.pot.φ x y = M * (Om.pot.φ x y + v i y / M)
    field_simp
    ring
  rw [e3, mInt_rsmul_all A M _ hW] at hle
  exact hle
end LemmaEScale
end GroundTheory.Heights₂.Heights.AnalyticLimit
