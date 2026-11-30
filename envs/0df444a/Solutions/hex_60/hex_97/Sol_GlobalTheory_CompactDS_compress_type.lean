-- Prove2me | solution 1 for GlobalTheory.CompactDS.compress_type
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:28:32.7382+00:00
-- url     : https://prove2.me/submissions/fbbe9ba7-fe34-4b3b-85dc-f74c25c62be5

import Mathlib
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasModelOfAntitone
import Theorems.hex_1b.hex_a4.Thm_GlobalTheory_CompactDS_kset_eq
import Theorems.hex_15.hex_5d.Thm_GlobalTheory_CompactDS_ujset_eq
import Theorems.hex_1f.hex_3a.Thm_GlobalTheory_CompactDS_compress_coe
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.Mem.Vol
open scoped TensorProduct InnerProductSpace Kronecker
open GlobalTheory GlobalTheory.CompactDS
variable {N : ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
namespace GlobalTheory.CompactDS
theorem _root_.solution {T : Matrix (Fin N) (Fin N) ℂ → (E →L[ℂ] E)} (hT : IsURepOn (UJset (allPos N)) T)
    {Λ : Fin N → ℝ} {S : Submodule ℂ E} (hS : IsKTypeOf (allPos N) T Λ S) :
    Nontrivial S ∧ IsURepOn (UJset (allPos N)) (compress T S) ∧ IsKTypeOf (allPos N) (compress T S) Λ ⊤ := by
  obtain ⟨-, hst, hirr, ⟨v, hv, hv0, hw⟩, hd⟩ := hS
  have hc : ∀ g ∈ Formalism.REAL.Kset (allPos N), ∀ x : S, (compress T S g x : E) = T g x :=
    fun g hg x => compress_coe hst hg x
  have hUK : UJset (allPos N) = Formalism.REAL.Kset (allPos N) := by rw [ujset_eq, kset_eq]
  have hv1 : (⟨v, hv⟩ : S) ≠ 0 := fun h => hv0 (congrArg Subtype.val h)
  rw [hUK] at hT ⊢
  obtain ⟨⟨h1, hm⟩, hn, hcont⟩ := hT
  refine ⟨⟨_, _, hv1⟩, ⟨⟨?_, fun a ha b hb => ?_⟩, fun g hg x => ?_, fun x => ?_⟩, inferInstance,
    fun _ _ _ _ => trivial, fun S' _ hS' => ?_, ⟨⟨v, hv⟩, trivial, hv1, fun θ hθ => ?_⟩, fun μ x _ hx hxw => ?_⟩
  · ext x
    rw [hc 1 (by rw [kset_eq]; exact one_mem _), h1]; rfl
  · ext x
    have hab : a * b ∈ Formalism.REAL.Kset (allPos N) := by
      rw [kset_eq] at ha hb ⊢; exact mul_mem ha hb
    rw [hc _ hab, hm a ha b hb, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hc a ha, hc b hb]
  · rw [← Submodule.norm_coe, hc g hg, hn g hg, Submodule.norm_coe]
  · exact S.orthogonalProjectionOnto.continuous.comp_continuousOn (hcont x)
  · have h := hirr (S'.map S.subtype) (Submodule.map_subtype_le S S') (by
      rintro g hg _ ⟨y, hy, rfl⟩
      exact ⟨_, hS' g hg y hy, hc g hg y⟩)
    rcases h with h | h
    · left
      exact Submodule.map_injective_of_injective S.injective_subtype (by rw [h, Submodule.map_bot])
    · right
      exact Submodule.map_injective_of_injective S.injective_subtype (by rw [h, Submodule.map_subtype_top])
  · apply Subtype.ext
    rw [hc _ hθ]
    exact hw θ hθ
  · refine hd μ x x.2 (fun h => hx (Subtype.ext h)) fun θ hθ => ?_
    rw [← hc _ hθ, hxw θ hθ]; rfl
end GlobalTheory.CompactDS
