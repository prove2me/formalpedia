-- Prove2me | solution 3 for GroundTheory.Global.IdeleGroup.finiteProjAbove_infiniteEmbedAbove
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:10:38.382666+00:00
-- url     : https://prove2.me/submissions/ef02b04b-cbe4-4e55-b5bd-d9eb80c6b089

import Mathlib
import Definitions.hex_b5.hex_46.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Places
import Definitions.hex_dd.hex_9e.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Infinite
import Definitions.hex_9c.hex_c1.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_InfinitePlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum AdeleBaseChange SemiLocal
open scoped NumberField.AdeleRing
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
open GroundTheory.Global.IdeleGroup
variable (v : InfinitePlace K)
omit [NumberField K]
theorem solution (v' : HeightOneSpectrum (𝓞 K))
    (y : (w : v.placesOver L) → (w.1.Completion)ˣ) :
    finiteProjAbove v' (infiniteEmbedAbove v y) = 1 := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold finiteProjAbove; try unfold infiniteEmbedAbove; first | rfl | ring | abel | norm_num | simp_all | grind)
