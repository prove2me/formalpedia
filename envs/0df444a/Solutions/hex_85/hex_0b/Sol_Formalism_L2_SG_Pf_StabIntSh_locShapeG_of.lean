-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabIntSh.locShapeG_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:39:20.50077+00:00
-- url     : https://prove2.me/submissions/1553e41b-79f1-4e62-a31c-95c1c40b844c

import Mathlib
import Definitions.hex_f9.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfL
import Definitions.hex_19.hex_e7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfG
import Theorems.hex_e8.hex_73.Thm_Formalism_L2_SG_Pf_StabIntSh_intLow_iff_G
import Theorems.hex_f5.hex_7d.Thm_Formalism_L2_SG_Pf_StabIntSh_intUp_iff_G
import Theorems.hex_89.hex_66.Thm_Formalism_L2_SG_Pf_StabIntSh_locEntry_iff_G
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open ValuativeRel NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabIntSh
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (δ : ∀ p : PlF D, (D.s.atP p).Fp)
  (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (hA : ∀ q, Agree δ M q) (p : PlF D)
  (g : Loc.SplitG (M p).L) (hs : (M p).split = some g)
theorem solution (hQ : QLocG D) : LocShapeG D := by
  intro δ M p hA hsome a b ha hb
  obtain ⟨g, hs⟩ := Option.isSome_iff_exists.1 hsome
  rw [intLow_iff_G δ M hA p g hs ha hb, intUp_iff_G δ M hA p g hs ha hb]
  constructor
  · rintro ⟨h1, h2⟩ i j hji
    obtain ⟨x1, v1, t1, ht1, e1⟩ := h1 i j hji
    obtain ⟨u2, y2, t2, ht2, e2⟩ := h2 i j hji
    refine (locEntry_iff_G δ M hA p g hs hQ a b i j hji).2
      ⟨⟨x1, y2⟩, ⟨u2, v1⟩, ⟨t1, ht1, by rw [mul_sub]; exact e1⟩, ⟨-t2, neg_mem ht2, ?_⟩⟩
    rw [mul_sub, mul_neg, ← e2]; ring
  · intro h
    refine ⟨fun i j hji => ?_, fun i j hji => ?_⟩
    · obtain ⟨⟨x1, -⟩, ⟨-, v1⟩, ⟨t1, ht1, e1⟩, -⟩ := (locEntry_iff_G δ M hA p g hs hQ a b i j hji).1 (h i j hji)
      exact ⟨x1, v1, t1, ht1, by rw [← mul_sub]; exact e1⟩
    · obtain ⟨⟨-, y1⟩, ⟨u1, -⟩, -, ⟨t2, ht2, e2⟩⟩ := (locEntry_iff_G δ M hA p g hs hQ a b i j hji).1 (h i j hji)
      refine ⟨u1, y1, -t2, neg_mem ht2, ?_⟩
      rw [mul_neg, ← e2]; ring
