-- Prove2me | solution 1 for GlobalTheory.CuspGeo.RedBasisPf.isZBasis_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:20:59.601869+00:00
-- url     : https://prove2.me/submissions/e5d2e18f-aaa4-4ae6-bd03-3f270d52268e

import Mathlib
import Definitions.hex_e9.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRealCoord
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_29.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SiegelCover
import Definitions.hex_12.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelSetEntryBoundOfLatticeMin
import Definitions.hex_f8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ReducedBasisIntegralConjEntriesBoundedStatement
import Definitions.hex_63.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelReducedIntegralFormBoundedEntriesStatement
import Definitions.hex_59.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CuspIntegralBasisCovolumeConstant
import Definitions.hex_18.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MulMatTranspose
import Definitions.hex_3d.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TraceFormRealCoordinatesIntegralGramStatement
import Definitions.hex_58.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsReducedBasisBoundedTypeOfInstance
import Theorems.hex_89.hex_06.Thm_GlobalTheory_CuspGeo_RedBasisPf_sum_change
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.S GlobalTheory.CuspGeo GlobalTheory.ClassFin
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CuspGeo GlobalTheory.CuspGeo.RedBasisPf
variable (I : AutInst)
namespace GlobalTheory.CuspGeo.RedBasisPf
theorem _root_.solution {N : ℕ} (e : Fin N → Fin I.n → I.E) (he : IsZBasis I e)
    (M : Matrix (Fin N) (Fin N) ℤ) (hM : IsUnit M.det) : IsZBasis I (fun j => ∑ i, M i j • e i) := by
  obtain ⟨hli, hspan⟩ := he
  have hinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM
  have hinv' : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM
  refine ⟨?_, fun u => ?_⟩
  · rw [Fintype.linearIndependent_iff] at hli ⊢
    intro g hg i
    rw [sum_change] at hg
    have hMg : M *ᵥ g = 0 := funext (hli _ hg)
    have hg' : g = M⁻¹ *ᵥ (M *ᵥ g) := by rw [Matrix.mulVec_mulVec, hinv', Matrix.one_mulVec]
    rw [hg', hMg, Matrix.mulVec_zero]
    rfl
  · rw [hspan u]
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨M⁻¹ *ᵥ z, ?_⟩
      rw [sum_change, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    · rintro ⟨w, rfl⟩
      exact ⟨M *ᵥ w, sum_change I M e w⟩
end GlobalTheory.CuspGeo.RedBasisPf
