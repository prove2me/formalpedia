-- Prove2me | solution 1 for GlobalTheory.CompactOpenLattice.vlat_sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:58:47.390427+00:00
-- url     : https://prove2.me/submissions/4f140bac-28cf-40b1-8b82-8fa5f2f7f85c

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ed.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingTrRep
import Definitions.hex_2c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveHomogeneousOperatorLinear
import Definitions.hex_65.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergInnerPreserving
import Definitions.hex_48.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLinearOperatorL2Isometry
import Definitions.hex_bd.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIntertwinerUniqueScalar
import Theorems.hex_17.hex_e7.Thm_GlobalTheory_CompactOpenLattice_mem_vlat
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_b2.hex_d5.Thm_GlobalTheory_SchurLin_mem_dualBall


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.WeilTr MeasureTheory
open scoped Matrix ENNReal
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompactOpenLattice
open Filter Topology GlobalTheory.SchurLin ComplexConjugate
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {κ : Type} [Fintype κ]
namespace GlobalTheory.CompactOpenLattice
theorem _root_.solution {ψ : AddChar K ℂ} (t : K) (x : κ → K) (hx : x ∉ vlat ψ t) :
    ∃ y : κ → K, ψ (x ⬝ᵥ y) ≠ 1 ∧ ∀ u ∈ vlat ψ t, ψ (u ⬝ᵥ y) = 1 := by
  classical
  rw [mem_vlat] at hx
  push_neg at hx
  obtain ⟨i, hi⟩ := hx
  rw [mem_dualBall] at hi
  push_neg at hi
  obtain ⟨o, ho, hne⟩ := hi
  have hsum : ∀ z : κ → K, z ⬝ᵥ Pi.single i (o * t) = o * (t * z i) := by
    intro z
    rw [dotProduct_single]
    ring
  exact ⟨Pi.single i (o * t), by rw [hsum]; exact hne,
    fun u hu => by rw [hsum]; exact (mem_vlat.1 hu i) o ho⟩
end GlobalTheory.CompactOpenLattice
