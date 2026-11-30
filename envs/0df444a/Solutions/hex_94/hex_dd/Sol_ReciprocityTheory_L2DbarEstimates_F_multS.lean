-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.F.multS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:29:10.199749+00:00
-- url     : https://prove2.me/submissions/878e15bf-a414-418e-891a-8fe9365f5ec3

import Definitions.hex_4d.hex_e2.Def_ReciprocityTheory_L2DbarEstimates_Localization_UnweightBackStatement
import Definitions.hex_83.hex_f9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_Imports
import Definitions.hex_6e.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Localization_IntegrableOnCompactOfLocL2
import Definitions.hex_b6.hex_8f.Def_ReciprocityTheory_L2DbarEstimates_Localization_MultAdj
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_51.hex_95.Thm_ReciprocityTheory_L2DbarEstimates_Ck_db
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_03.hex_45.Thm_ReciprocityTheory_L2DbarEstimates_F_integrableOn_compact_of_locL2
import Theorems.hex_07.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_F_locL2_form_component
import Theorems.hex_e2.hex_f1.Thm_ReciprocityTheory_L2DbarEstimates_F_locL2_two_form_component
import Theorems.hex_47.hex_9e.Thm_ReciprocityTheory_L2DbarEstimates_F_multA_int_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cb.hex_e4.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_ck
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
import Theorems.hex_26.hex_83.Thm_ReciprocityTheory_L2DbarEstimates_db_mul
import Theorems.hex_15.hex_16.Thm_ReciprocityTheory_L2DbarEstimates_tsupport_db_subset
import Theorems.hex_5d.hex_35.Thm_ReciprocityTheory_L2DbarEstimates_vol_isFiniteMeasureOnCompacts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.F
open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace ComplexConjugate ContDiff
noncomputable section
namespace ReciprocityTheory.L2DbarEstimates.F
theorem _root_.solution (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] : MultSStatement n M := by
  intro z hz η f σ hηs hf hσ hW φ hφ j k
  beta_reduce
  haveI : IsFiniteMeasureOnCompacts (vol n z) := ReciprocityTheory.L2DbarEstimates.vol_isFiniteMeasureOnCompacts n z hz
  have he : ReciprocityTheory.L2DbarEstimates.Smooth n z (fun y => (η y : ℂ)) := hηs
  have hφs : ReciprocityTheory.L2DbarEstimates.Smooth n z φ := hφ.1
  have hψs : ReciprocityTheory.L2DbarEstimates.Smooth n z (fun y => (η y : ℂ) * φ y) :=
    ReciprocityTheory.L2DbarEstimates.Smooth.mul n z _ _ he hφs
  have hψ : IsTest n z (fun y => (η y : ℂ) * φ y) := ⟨hψs, hφ.2.mul_left⟩
  have h1 := hW _ hψ j k
  beta_reduce at h1
  have hcφ : Continuous φ := ReciprocityTheory.L2DbarEstimates.Smooth.continuous n z hz φ hφs
  have hdbψ : ∀ i x, db n z i (fun y => (η y : ℂ) * φ y) x =
      db n z i (fun y => (η y : ℂ)) x * φ x + (η x : ℂ) * db n z i φ x := fun i x =>
    ReciprocityTheory.L2DbarEstimates.db_mul n z _ _ (ReciprocityTheory.L2DbarEstimates.Smooth.ck n z 1 _ he)
      (ReciprocityTheory.L2DbarEstimates.Smooth.ck n z 1 _ hφs) i x
  have hint : ∀ (a : Fin n) (c : M → ℂ), Continuous c → HasCompactSupport c →
      Integrable (fun x => f x a * c x) (vol n z) := fun a c hc hcs =>
    multA_int_mul _ _ c (fun K hK => integrableOn_compact_of_locL2 _ _ (locL2_form_component _ f hf a) K hK) hc hcs
  have hcψ : ∀ i, Continuous (db n z i (fun y => (η y : ℂ) * φ y)) := fun i =>
    ReciprocityTheory.L2DbarEstimates.Smooth.continuous n z hz _ (ReciprocityTheory.L2DbarEstimates.Smooth.db n z i _ hψs)
  have hsψ : ∀ i, HasCompactSupport (db n z i (fun y => (η y : ℂ) * φ y)) := fun i =>
    hψ.2.mono' ((subset_tsupport _).trans (ReciprocityTheory.L2DbarEstimates.tsupport_db_subset n z i _))
  have hcη : ∀ i, Continuous (fun x => db n z i (fun y => (η y : ℂ)) x * φ x) := fun i =>
    (ReciprocityTheory.L2DbarEstimates.Smooth.continuous n z hz _ (ReciprocityTheory.L2DbarEstimates.Smooth.db n z i _ he)).mul hcφ
  have hH : Integrable (fun x => f x k * db n z j (fun y => (η y : ℂ) * φ y) x -
      f x j * db n z k (fun y => (η y : ℂ) * φ y) x) (vol n z) :=
    (hint k _ (hcψ j) (hsψ j)).sub (hint j _ (hcψ k) (hsψ k))
  have hW' : Integrable (fun x => f x k * (db n z j (fun y => (η y : ℂ)) x * φ x) -
      f x j * (db n z k (fun y => (η y : ℂ)) x * φ x)) (vol n z) :=
    (hint k _ (hcη j) hφ.2.mul_left).sub (hint j _ (hcη k) hφ.2.mul_left)
  have hS : Integrable (fun x => σ x j k * ((η x : ℂ) * φ x)) (vol n z) :=
    multA_int_mul _ _ _ (fun K hK => integrableOn_compact_of_locL2 _ _ (locL2_two_form_component _ σ hσ j k) K hK)
      (ReciprocityTheory.L2DbarEstimates.Smooth.continuous n z hz _ hψs) hψ.2
  have eL : ∀ x, ((η x : ℂ) • f x) k * db n z j φ x - ((η x : ℂ) • f x) j * db n z k φ x =
      (f x k * db n z j (fun y => (η y : ℂ) * φ y) x -
        f x j * db n z k (fun y => (η y : ℂ) * φ y) x) -
      (f x k * (db n z j (fun y => (η y : ℂ)) x * φ x) -
        f x j * (db n z k (fun y => (η y : ℂ)) x * φ x)) := by
    intro x
    rw [hdbψ, hdbψ]
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  have eR : ∀ x, ((η x : ℂ) * σ x j k +
      wedge (fun i => db n z i (fun y => (η y : ℂ)) x) (fun i => f x i) j k) * φ x =
      σ x j k * ((η x : ℂ) * φ x) +
      (f x k * (db n z j (fun y => (η y : ℂ)) x * φ x) -
        f x j * (db n z k (fun y => (η y : ℂ)) x * φ x)) := by
    intro x
    simp only [wedge]
    ring
  rw [funext eL, funext eR, integral_sub hH hW', integral_add hS hW', h1]
  ring
end ReciprocityTheory.L2DbarEstimates.F
