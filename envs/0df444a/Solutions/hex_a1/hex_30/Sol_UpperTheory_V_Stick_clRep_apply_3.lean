-- Prove2me | solution 3 for UpperTheory.V.Stick.clRep_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:41:43.885992+00:00
-- url     : https://prove2.me/submissions/89e8f0d5-1771-4d7a-92ce-eacbbaa45f19

import Mathlib
import Definitions.hex_8b.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_Mk0IdMapCongr
import Definitions.hex_8a.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_StickelbergerAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain UpperTheory.V.Kum
open UpperTheory UpperTheory.V UpperTheory.V.Stick
variable (K : Type) [Field K] [NumberField K]
theorem solution (σ : Gal(K/ℚ)) (c : ClassGroup (𝓞 K)) :
    clRep K σ (Additive.ofMul c) = Additive.ofMul (clMap σ.toRingEquiv c) := by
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
  | (try unfold clRep; try unfold Additive.ofMul; try unfold clMap; first | rfl | simp_all | ring | omega | grind | aesop)
