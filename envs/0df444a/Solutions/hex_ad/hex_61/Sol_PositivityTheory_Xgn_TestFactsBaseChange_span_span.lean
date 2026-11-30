-- Prove2me | solution 1 for PositivityTheory.Xgn.TestFactsBaseChange.span_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:53:30.779121+00:00
-- url     : https://prove2.me/submissions/be7dedbf-afef-45e6-a6ea-7cab2d799afa

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_8c.hex_97.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TestFactsBaseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestFactsBaseChange
namespace PositivityTheory.Xgn.TestFactsBaseChange
theorem _root_.solution {o Ω C V W : Type} [CommRing o] [Field Ω] [Field C] [Algebra o Ω] [Algebra o C]
    [Algebra Ω C] [AddCommGroup V] [Module Ω V] [AddCommGroup W] [Module C W]
    (R₁ : Subalgebra o Ω) (RC : Subalgebra o C) (h : ∀ a ∈ R₁, algebraMap Ω C a ∈ RC)
    (f : V → W) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hs : ∀ (a : Ω) x, f (a • x) = algebraMap Ω C a • f x)
    (g : V → V) (hg : ∀ x, g x = x) (S : Set V) :
    spanOver RC (f '' (spanOver R₁ (g '' S) : Set V)) = spanOver RC (f '' S) := by
  have h0 : f 0 = 0 := by simpa using hs 0 0
  have hn : ∀ x, f (-x) = -f x := fun x => by simpa using hs (-1) x
  apply le_antisymm
  · refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨c, hc, _, ⟨v, hv, rfl⟩, rfl⟩
    show c • f v ∈ spanOver RC (f '' S)
    induction hv using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a, ha, _, ⟨e, he, rfl⟩, rfl⟩ := hx
      rw [hs, hg, smul_smul]
      exact AddSubgroup.subset_closure ⟨_, RC.mul_mem hc (h a ha), _, ⟨e, he, rfl⟩, rfl⟩
    | zero => rw [h0, smul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [hadd, smul_add]; exact add_mem hx hy
    | neg x _ hx => rw [hn, smul_neg]; exact neg_mem hx
  · refine AddSubgroup.closure_mono ?_
    rintro _ ⟨c, hc, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨c, hc, _, ⟨v, AddSubgroup.subset_closure
      ⟨1, R₁.one_mem, v, ⟨v, hv, hg v⟩, (one_smul _ _).symm⟩, rfl⟩, rfl⟩
end PositivityTheory.Xgn.TestFactsBaseChange
