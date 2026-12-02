-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_BaseTwistSecs_twistSys_secs_eq_secOver_f362216ba854
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:05:31.649974+00:00
-- url     : https://prove2.me/submissions/7d9f6a27-e826-4696-95c2-5c97002f04b5

import Mathlib
import Definitions.hex_6b.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisRest
import Definitions.hex_7e.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ZpowMemSubringOfInvMem
import Definitions.hex_dc.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEq
import Theorems.hex_44.hex_97.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_BaseTwistSecs_chartRingOver_oneBlock_eq_8da643562cef
import Theorems.hex_71.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_BaseTwistSecs_mem_secOver_oneBlock_9d0e92aae104
import Theorems.hex_b3.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRingOver_oneBlock_a2be6766052d
import Theorems.hex_0d.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRingOver_oneBlock_eq_d84b65246377
import Theorems.hex_f6.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_secOver_oneBlock_ad6f7df0d1b0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.BaseTwistSecs
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.BaseTwistSecs
theorem _root_.solution {N : ℕ} (x : Fin (N + 1) → Ω) (n : ℤ) :
    (Kleiman.twistSys S x n).secs = secOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) (fun _ => n) := by
  ext t
  rw [mem_secOver_oneBlock]
  constructor
  · intro ht j hj
    have htj : t ∈ Kleiman.twistMod S x n (Kleiman.singleChart hj) := by
      have := (Submodule.mem_iInf _).mp ht (Kleiman.singleChart hj)
      exact this
    rw [Kleiman.twistMod_eq_span n _ (Finset.mem_singleton_self j), Submodule.mem_span_singleton] at htj
    obtain ⟨a, rfl⟩ := htj
    have hA := (chartRingOver_oneBlock x (S := S) (fun _ => j) hj).symm.trans (chartRingOver_oneBlock_eq x (fun _ => j))
    rw [← hA, Kleiman.chartRing_smul_def, zpow_neg, mul_assoc, mul_inv_cancel₀ (zpow_ne_zero n hj), mul_one]
    exact a.2
  · intro h
    refine (Submodule.mem_iInf _).mpr fun I => ?_
    obtain ⟨j, hjI⟩ := I.2.1
    have hj : x j ≠ 0 := (Kleiman.mem_support x).mp (I.2.2 hjI)
    have hA := (chartRingOver_oneBlock x (S := S) (fun _ => j) hj).symm.trans (chartRingOver_oneBlock_eq x (fun _ => j))
    have hmem : t * x j ^ (-n) ∈ Kleiman.chartRing S x I :=
      Kleiman.chartRing_mono (Finset.singleton_subset_iff.mpr hjI) (hA ▸ h j hj)
    change t ∈ Kleiman.twistMod S x n I
    rw [Kleiman.twistMod_eq_span n I hjI, Submodule.mem_span_singleton]
    refine ⟨⟨_, hmem⟩, ?_⟩
    rw [Kleiman.chartRing_smul_def]
    show t * x j ^ (-n) * x j ^ n = t
    rw [zpow_neg]
    exact inv_mul_cancel_right₀ (zpow_ne_zero n hj) t
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.BaseTwistSecs
