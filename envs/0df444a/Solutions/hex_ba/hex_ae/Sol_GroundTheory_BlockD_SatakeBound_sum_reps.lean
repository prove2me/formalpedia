-- Prove2me | solution 1 for GroundTheory.BlockD.SatakeBound.sum_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:49:23.744443+00:00
-- url     : https://prove2.me/submissions/0d6ecc81-9af9-4a18-b797-b36c8af5667c

import Mathlib
import Definitions.hex_b0.hex_17.Def_Formalism_UnipotentAdelicQuotients_ThmBInSatake
import Definitions.hex_dc.hex_5b.Def_GroundTheory_IdeleRoots_TorusPowers_SatakeBoundGroup
import Definitions.hex_9f.hex_43.Def_GroundTheory_IdeleRoots_TorusPowers_SatakeBoundReps
import Theorems.hex_4a.hex_d8.Thm_GroundTheory_BlockD_SatakeBound_mk_gMat_eq
import Theorems.hex_f5.hex_29.Thm_P2M_GroundTheory_BlockD_SatakeBound_gMat_injective__49c22f91b4b7

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.BlockD
open GroundTheory.BlockD.SatakeBound
open HeckeCharacterZeroLocus.ThmBIn
open GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GLnLocal Iwasawa Finset Matrix
open scoped ValuativeRel
attribute [local instance] GroundTheory.Automorphic.Spherical.fintypeResidue
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GroundTheory.BlockD.SatakeBound
theorem _root_.solution {M : Type*} [AddCommMonoid M] (r : ℕ) (f : GL (Fin n) F → M) :
    ∑ γ ∈ reps F n r, f γ = ∑ S ∈ powersetCard r (univ : Finset (Fin n)), ∑ c : Pairs S → 𝓀[F], f (gMat S c) := by
  classical
  rw [reps, sum_biUnion]
  · refine sum_congr rfl fun S _ => ?_
    rw [sum_image fun c _ c' _ h => gMat_injective' S h]
  · intro S _ S' _ hne
    rw [Function.onFun, disjoint_left]
    intro x hx hx'
    obtain ⟨c, -, rfl⟩ := mem_image.1 hx
    obtain ⟨c', -, hc'⟩ := mem_image.1 hx'
    exact hne (mk_gMat_eq (congrArg QuotientGroup.mk hc'.symm))
end GroundTheory.BlockD.SatakeBound
