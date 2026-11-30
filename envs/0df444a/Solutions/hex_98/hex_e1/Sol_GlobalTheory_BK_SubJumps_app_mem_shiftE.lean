-- Prove2me | solution 1 for GlobalTheory.BK.SubJumps.app_mem_shiftE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:38:01.231541+00:00
-- url     : https://prove2.me/submissions/60e9cb9f-104e-4785-9482-caf7401e2e36

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_f8.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EulerEAddSmulMemEisensteinShiftGraded
import Definitions.hex_70.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemAnalyticFiltrationIffLatticeFiltrationAdd
import Definitions.hex_fb.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLOfEPowSmulMem
import Definitions.hex_76.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinJumpsSubsetOfSplitMono
import Theorems.hex_48.hex_38.Thm_GlobalTheory_BK_mem_shiftE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.SubJumps
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a]
  [TameDescentExponentData K l e a] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {η H : ℕ}
namespace GlobalTheory.BK.SubJumps
theorem _root_.solution {P : PhiMod O K l e a ι} {Q : PhiMod O K l e a κ} (F : Hom P Q)
    {B : Subalgebra O K⟦X⟧} {W₀ : Submodule B (Vec K a ι)} {W₁ : Submodule B (Vec K a κ)}
    (h : ∀ v ∈ W₀, F.app v ∈ W₁) (k : ℤ) {v : Vec K a ι} (hv : v ∈ shiftE l e k W₀) :
    F.app v ∈ shiftE l e k W₁ := by
  rw [mem_shiftE] at hv ⊢
  rw [← LinearMap.map_smul]
  exact h _ hv
end GlobalTheory.BK.SubJumps
