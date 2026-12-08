-- Prove2me | solution 3 for KernelRank.shiftW_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:40:29.252504+00:00
-- url     : https://prove2.me/submissions/e5c6b85f-0e9a-4c5e-bbe5-93efe508800c

import Definitions.hex_55.hex_85.Def_ImportCompatibility_Normability
import Definitions.hex_86.hex_c6.Def_KernelRankLean_Translations
import Definitions.hex_6d.hex_68.Def_KernelRankLean_Semigroup
import Definitions.hex_a7.hex_dc.Def_KernelRankLean_Complexification
import Definitions.hex_a9.hex_bb.Def_KernelRankLean_TranslationSemigroup
set_option autoImplicit true
open NNReal
open KernelRank
variable {𝕜 : Type*} [Field 𝕜]
variable (φ : ℝ → 𝕜)
theorem solution (t : ℝ≥0) (g : translateSpan φ) (u : ℝ≥0) :
    (shiftW φ t g : ℝ≥0 → 𝕜) u = (g : ℝ≥0 → 𝕜) (u + t) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
