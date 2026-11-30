-- Prove2me | solution 1 for GlobalTheory.LoopC.FrEqv.mul_mem_NLam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:17:17.461057+00:00
-- url     : https://prove2.me/submissions/153d1f81-d488-494f-811e-e6e9a721c024

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_7d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardBiUnionLe
import Theorems.hex_55.hex_32.Thm_GlobalTheory_LoopC_FrEqv_mem_gmap
import Theorems.hex_92.hex_2a.Thm_GlobalTheory_LoopC_FrEqv_aut_mem_iff
import Theorems.hex_19.hex_19.Thm_GlobalTheory_LoopC_FrEqv_Xflag_mono
import Theorems.hex_f7.hex_25.Thm_GlobalTheory_LoopC_FrEqv_X_le_orth
import Theorems.hex_69.hex_0e.Thm_GlobalTheory_LoopC_FrEqv_trans_sub_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.FrEqv
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
  {Λ : Submodule (𝓞 E) S.V} {F : LFlag S r T}
namespace GlobalTheory.LoopC.FrEqv
theorem _root_.solution {n m : S.V ≃ₗ[E] S.V} (hn : n ∈ NLam Λ F) (hm : m ∈ NLam Λ F) : m * n ∈ NLam Λ F := by
  have hsymm : ∀ {k : S.V ≃ₗ[E] S.V}, IsAutLam S Λ k → ∀ y, k.symm y ∈ Λ ↔ y ∈ Λ := fun hk y => by
    rw [← aut_mem_iff hk, LinearEquiv.apply_symm_apply]
  refine ⟨⟨(Formalism.HermitianLatticesTheory.isom S.hT).mul_mem hm.1.1 hn.1.1, ?_⟩,
    fun j => trans_sub_mem n m (Xflag_mono j) (hn.2.1 j) (hm.2.1 j),
    trans_sub_mem n m X_le_orth hn.2.2 hm.2.2⟩
  ext x
  rw [mem_gmap]
  exact (hsymm hn.1 _).trans (hsymm hm.1 _)
end GlobalTheory.LoopC.FrEqv
