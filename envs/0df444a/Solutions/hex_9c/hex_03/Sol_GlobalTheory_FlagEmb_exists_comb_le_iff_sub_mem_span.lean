-- Prove2me | solution 1 for GlobalTheory.FlagEmb.exists_comb_le_iff_sub_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T20:28:39.892818+00:00
-- url     : https://prove2.me/submissions/ba026729-031f-416c-81e9-fd95697feb00

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_06.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentCombinationEigenAction
import Definitions.hex_73.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesAgreeOnLieEmbeddingChart
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open Formalism.MainNotions.DIV.Cons (intO)
noncomputable section
open GlobalTheory GlobalTheory.FlagEmb
theorem _root_.solution {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    (v : Fin n → M) (i : Fin n) (y : M) :
    (∃ cf : Fin n → R, (∀ j, i < j → cf j = 0) ∧ y = ∑ j, cf j • v j) ↔
      ∃ d : R, y - d • v i ∈ Submodule.span R (v '' {j | j < i}) := by
  constructor
  · rintro ⟨cf, hcf, rfl⟩
    refine ⟨cf i, ?_⟩
    have key : ∀ j, cf j • v j =
        (if j < i then cf j • v j else 0) + (if j = i then cf i • v i else 0) := by
      intro j
      rcases lt_trichotomy j i with h | h | h
      · simp [h, h.ne]
      · subst h; simp
      · simp [hcf j h, not_lt.2 h.le, h.ne']
    rw [Finset.sum_congr rfl (fun j _ => key j), Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ _), add_sub_cancel_right]
    refine Submodule.sum_mem _ (fun j _ => ?_)
    split_ifs with h
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, h, rfl⟩)
    · exact Submodule.zero_mem _
  · rintro ⟨d, hd⟩
    obtain ⟨l, hl, hl'⟩ := (Finsupp.mem_span_image_iff_linearCombination R).1 hd
    refine ⟨fun j => l j + if j = i then d else 0, fun j hj => ?_, ?_⟩
    · have : l j = 0 := by
        by_contra hne
        have h2 : j < i := hl (Finsupp.mem_support_iff.2 hne)
        exact absurd (lt_trans h2 hj) (lt_irrefl _)
      simp [this, hj.ne']
    · rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)] at hl'
      simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [hl']
      abel
