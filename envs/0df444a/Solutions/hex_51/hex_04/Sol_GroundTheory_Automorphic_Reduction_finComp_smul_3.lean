-- Prove2me | solution 3 for GroundTheory.Automorphic.Reduction.finComp_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:49:48.78089+00:00
-- url     : https://prove2.me/submissions/c1c73e95-b21e-4e24-86aa-6e4c3eca2987

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_81.hex_a8.Def_GroundTheory_AutomorphicForms_ReductionHeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
theorem solution (v : HeightOneSpectrum (𝓞 K)) (s : 𝔸[K]) (y : Fin n → 𝔸[K]) :
    finComp v (s • y) = s.2 v • finComp v y := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold finComp; first | rfl | omega | ring | norm_num | simp_all | grind)
