-- Prove2me | solution 1 for GlobalTheory.StdLatDeg.map_coord_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:35:44.303109+00:00
-- url     : https://prove2.me/submissions/ebd20b51-ef7c-42de-bc2d-166eb202c84f

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_80.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeLeKernelAddImageStatement
import Definitions.hex_db.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeStdSublatticeNonpos
import Theorems.hex_2b.hex_42.Thm_GlobalTheory_StdLatDeg_coord_apply
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul


attribute [local simp] GlobalTheory.StdLatDeg.coord_apply

set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory
open scoped ComplexOrder
open GlobalTheory GlobalTheory.StdLatDeg
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.StdLatDeg
theorem _root_.solution {n : ℕ} (i : Fin n) :
    (stdLat K n).map ((coord K i).restrictScalars (𝓞 K)) ≤ stdLat K 1 := by
  unfold stdLat
  rw [Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  rcases eq_or_ne k i with rfl | h
  · refine Submodule.subset_span ⟨0, ?_⟩
    funext j
    rw [Subsingleton.elim j 0]
    simp
  · have : ((coord K i).restrictScalars (𝓞 K)) (Pi.single k 1 : Fin n → K) = 0 := by
      funext j
      simp [Pi.single_eq_of_ne h.symm]
    simp only [this]
    exact Submodule.zero_mem _
end GlobalTheory.StdLatDeg
