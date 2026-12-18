-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Rw.Resize.exists_gens_LLC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T09:07:55.374808+00:00
-- url     : https://prove2.me/submissions/aa47ef7f-9d92-4494-8fac-f8fe624291ca

import Mathlib
import Definitions.hex_19.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FixedCoefficientFieldInComplex
import Definitions.hex_24.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_W1idxUnionW1jwFinite
import Definitions.hex_38.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteNonzeroIndexPlacesReferenceTuple
import Theorems.hex_32.hex_ac.Thm_GlobalTheory_EX_Scales_mem_univ
import Theorems.hex_8c.hex_7b.Thm_GlobalTheory_Mem_Base_mem_LLC
import Theorems.hex_64.hex_79.Thm_GlobalTheory_Mem_R3_DatApi_sum_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Rw.Resize
variable {B : Base}
variable {f : Top.Fr B.toPre} {T : TwDat B}
namespace GlobalTheory.Mem.R3.Rw.Resize
theorem _root_.solution (B : Base) : ∃ S₂ : Finset ℂ, (∀ z ∈ S₂, IsAlgebraic ℚ z) ∧
    B.LLC ≤ IntermediateField.adjoin ℚ (S₂ : Set ℂ) := by
  classical
  let b := Module.finBasis ℚ B.LL
  refine ⟨Finset.univ.image fun i => B.embLL (b i), ?_, ?_⟩
  · intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (b i)).algHom B.embLL.toRatAlgHom
  · intro z hz
    obtain ⟨x, rfl⟩ := B.mem_LLC.1 hz
    have e : B.embLL x = ∑ i, (b.repr x i) • B.embLL (b i) := by
      conv_lhs => rw [← b.sum_repr x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact map_rat_smul B.embLL _ _
    rw [e]
    refine sum_mem fun i _ => IntermediateField.smul_mem _ (IntermediateField.subset_adjoin _ _ ?_)
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
end GlobalTheory.Mem.R3.Rw.Resize
