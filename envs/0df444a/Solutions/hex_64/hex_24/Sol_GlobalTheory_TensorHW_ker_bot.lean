-- Prove2me | solution 1 for GlobalTheory.TensorHW.ker_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:41:05.263575+00:00
-- url     : https://prove2.me/submissions/fe008925-6519-4d36-92ff-28e32c94c9cd

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
import Theorems.hex_71.hex_9d.Thm_GlobalTheory_TensorHW_same_of_pos
import Theorems.hex_0d.hex_2b.Thm_GlobalTheory_TensorHW_same_tri
import Theorems.hex_45.hex_6c.Thm_GlobalTheory_TensorHW_isKC_Eab
import Theorems.hex_09.hex_e7.Thm_GlobalTheory_TensorHW_isKC_comm
import Theorems.hex_5e.hex_82.Thm_GlobalTheory_TensorHW_kc_ind
import Theorems.hex_00.hex_08.Thm_GlobalTheory_TensorHW_lie_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory GlobalTheory.TensorHW
variable {p q : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.TensorHW
theorem _root_.solution {act : Mat p q →ₗ[ℂ] Module.End ℂ V} (hL : IsKLieAct act) {μ : Ix p q → ℚ}
    (hirr : ∀ W, KStable act W → W = ⊥ ∨ W = ⊤) (φ : V →ₗ[ℂ] ℂ) {v : V} (hφ : φ v ≠ 0)
    (h1 : ∀ a y, φ (act (Eab a a) y) = ((μ a : ℚ) : ℂ) * φ y)
    (h2 : ∀ a b, posC a b → ∀ y, φ (act (Eab b a) y) = 0) (N : Submodule ℂ V)
    (hN : N ≤ LinearMap.ker φ) (hN' : ∀ a b, posC a b → N ≤ N.comap (act (Eab a b))) : N = ⊥ := by
  set S : Set (Submodule ℂ V) :=
    {N | N ≤ LinearMap.ker φ ∧ ∀ a b, posC a b → N ≤ N.comap (act (Eab a b))} with hS
  have hT : sSup S ∈ S := by
    refine ⟨sSup_le fun M hM => hM.1, fun a b hab => sSup_le fun M hM => ?_⟩
    exact (hM.2 a b hab).trans (Submodule.comap_mono (le_sSup hM))
  set T := sSup S with hTdef
  set T' := T ⊔ ⨆ (Z : Mat p q) (_ : IsKC Z), T.map (act Z) with hT'def
  have hmem : ∀ Z, IsKC Z → ∀ y ∈ T, act Z y ∈ T' := by
    intro Z hZ y hy
    exact Submodule.mem_sup_right ((le_iSup₂_of_le
      (f := fun (Z : Mat p q) (_ : IsKC Z) => T.map (act Z)) Z hZ le_rfl :
      T.map (act Z) ≤ _) (Submodule.mem_map_of_mem hy))
  have hT' : T' ∈ S := by
    constructor
    · refine sup_le hT.1 (iSup₂_le fun Z hZ => ?_)
      rintro _ ⟨y, hy, rfl⟩
      refine kc_ind act _ y (fun a b hab => ?_) hZ
      rcases same_tri hab with rfl | h | h
      · have : φ y = 0 := hT.1 hy
        rw [LinearMap.mem_ker, h1, this, mul_zero]
      · exact hT.1 (hT.2 a b h hy)
      · exact h2 b a h y
    · intro a b hab
      have hE := isKC_Eab (same_of_pos hab)
      refine sup_le (fun y hy => hmem _ hE y hy) (iSup₂_le fun Z hZ => ?_)
      rintro _ ⟨y, hy, rfl⟩
      rw [Submodule.mem_comap, lie_apply hL hE hZ]
      exact Submodule.add_mem _ (hmem Z hZ _ (hT.2 a b hab hy)) (hmem _ (isKC_comm hE hZ) y hy)
  have hK : KStable act T := fun Z hZ y hy => le_sSup hT' (hmem Z hZ y hy)
  rcases hirr _ hK with h | h
  · exact le_bot_iff.1 (h ▸ le_sSup (show N ∈ S from ⟨hN, hN'⟩))
  · exact absurd (hT.1 (h ▸ Submodule.mem_top : v ∈ T)) hφ
end GlobalTheory.TensorHW
