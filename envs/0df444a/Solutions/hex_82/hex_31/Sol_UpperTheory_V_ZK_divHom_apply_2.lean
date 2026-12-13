-- Prove2me | solution 2 for UpperTheory.V.ZK.divHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:52:23.305969+00:00
-- url     : https://prove2.me/submissions/7a3b442e-9e7f-42b3-9bcd-2db4d4c61a40

import Mathlib
import Definitions.hex_d0.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_HasVal
import Definitions.hex_2d.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_ValuationUnitNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open UpperTheory UpperTheory.V UpperTheory.V.ZK
variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F]
theorem solution (α : Fˣ) (P : HeightOneSpectrum (𝓞 F)) :
    divHom F (Additive.ofMul α) P = ordP P α := by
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
  | (try unfold divHom; try unfold Additive.ofMul; try unfold ordP; first | rfl | simp_all | ring | omega | grind | aesop)
