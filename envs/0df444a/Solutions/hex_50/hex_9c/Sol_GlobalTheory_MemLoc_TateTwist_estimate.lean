-- Prove2me | solution 1 for GlobalTheory.MemLoc.TateTwist.estimate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:11:55.124099+00:00
-- url     : https://prove2.me/submissions/19f810f8-75b7-4fde-98a3-dac3fc617f22

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_75.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AxSenTateComplexPadicFixedClosure
import Definitions.hex_28.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSubOnePowTotient
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_9e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfTateTwistInvariantFiniteExtension
import Theorems.hex_5a.hex_b9.Thm_GlobalTheory_MemLoc_TateTwist_bound
import Theorems.hex_fe.hex_03.Thm_GlobalTheory_MemLoc_TateTwist_decomp
import Theorems.hex_55.hex_47.Thm_GlobalTheory_MemLoc_TateTwist_Vz_stable
import Theorems.hex_af.hex_24.Thm_GlobalTheory_MemLoc_TateTwist_zeta_pow
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemLoc_TateTwist_zeta_prim
import Theorems.hex_5f.hex_ad.Thm_GlobalTheory_MemLoc_TateTwist_Fz_mono
import Theorems.hex_97.hex_48.Thm_UnitOfRootAlt_Bridge_CrisLoc_unitOfRootSeries_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.TateTwist
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.MemLoc.TateTwist
theorem _root_.solution (C : Core l) (n : ℕ) (hn : 1 ≤ n) (g : GQ l) (hg : g ∈ (Fz (C.ζ n)).fixingSubgroup)
    (c : ℚ_[l]) (y₀ y : Om l) (h₀ : y₀ ∈ Fz (C.ζ n)) (hy : y ∈ ⨆ k, Fz (C.ζ k)) :
    ∃ b : Om l, ‖(l : Om l)‖ * ‖b - y₀‖ ≤ ‖y - y₀‖ ∧
      ‖(l : Om l)‖ * (‖c - 1‖ * ‖b‖) ≤ ‖g y * algebraMap _ _ c - y‖ := by
  have hy' : y ∈ ((⨆ k, Fz (C.ζ k) : IntermediateField _ _) : Set (Om l)) := hy
  rw [IntermediateField.coe_iSup_of_directed (Fz_mono C).directed_le, Set.mem_iUnion] at hy'
  obtain ⟨m, hm⟩ := hy'
  have hm' : y ∈ Fz (C.ζ (n + m)) := Fz_mono C (Nat.le_add_left m n) hm
  rw [← zeta_pow C n m] at hg h₀
  obtain ⟨b, hb, w, hw, rfl⟩ := decomp _ (l ^ m) y hm'
  have hz := zeta_prim C (n + m)
  refine ⟨b, ?_, ?_⟩
  · have := bound n m _ hn hz (b - y₀) w (sub_mem hb h₀) hw
    rwa [sub_add_eq_add_sub] at this
  · have hc : ∀ d : ℚ_[l], algebraMap _ (Om l) d ∈ Fz (C.ζ (n + m) ^ l ^ m) := fun d =>
      IntermediateField.algebraMap_mem _ d
    have := bound n m _ hn hz (algebraMap _ _ (c - 1) * b) (algebraMap _ _ c * g w - w)
      (mul_mem (hc _) hb) (sub_mem ((Vz _ _).smul_mem ⟨_, hc c⟩ (Vz_stable n m _ hz g hg w hw)) hw)
    rw [norm_mul, norm_algebraMap'] at this
    convert this using 2
    rw [map_add, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg b hb, map_sub, map_one]
    ring
end GlobalTheory.MemLoc.TateTwist
