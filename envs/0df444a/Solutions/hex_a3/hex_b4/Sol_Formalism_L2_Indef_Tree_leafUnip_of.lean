-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.leafUnip_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:33:15.803031+00:00
-- url     : https://prove2.me/submissions/9d1f1a28-f1cb-4dfc-8a00-61e99c98a526

import Mathlib
import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_fc.hex_1c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CharIdem
import Definitions.hex_38.hex_a5.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_IndexUBound
import Definitions.hex_86.hex_2e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_MirabIndex
import Definitions.hex_00.hex_e1.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_IsMackeyPiUpperUnipotentProdCharacter
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_ba.hex_88.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnipVal
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Theorems.hex_f2.hex_ee.Thm_Formalism_L2_Indef_Tree_vw_level
import Theorems.hex_c1.hex_b4.Thm_Formalism_L2_Indef_Tree_card_piU_level

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain CategoryTheory
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {c : OnConst}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {kf : ι → Type} [∀ v, Field (kf v)] [∀ v, Fintype (kf v)] {n : ℕ}
variable {Pm : ∀ v, Subgroup (GL (Fin (n + 1)) (kf v))} {Uv : ∀ v, Subgroup (Pm v)}
namespace Formalism.L2.Indef.Tree
theorem _root_.solution (O : OnObj S (∀ v, Pm v) c) (fN : ℕ) (hG : IsLevelGroups kf n Pm Uv)
    (hSq : LeafLevelSq O kf fN) (hU : TieU O Uv) (hN : TieLevelNum O n fN) : LeafUnip O := by
  obtain ⟨hp1, hp2, h12, hor, hc1, hc2⟩ := hSq
  obtain ⟨hf, hr⟩ := hN
  refine ⟨by rw [hr]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)], fun w _ => ?_⟩
  rw [hU, card_piU_level hG O.g1 O.g2 fN h12 hor hc1 hc2, vw_level w hp1 hp2 h12, hf, hr]
  have hev : 2 ∣ (n + 1) * n := by
    have := Nat.even_mul_succ_self n
    rw [mul_comm] at this
    exact even_iff_two_dvd.mp this
  have hT : (((n + 1) * n / 2 : ℕ) : ℝ) = ((n : ℝ) + 1) * n / 2 := by
    rw [Nat.cast_div hev (by norm_num)]
    push_cast
    ring
  congr 1
  split_ifs
  · push_cast
    rw [hT]
    ring
  · rfl
end Formalism.L2.Indef.Tree
