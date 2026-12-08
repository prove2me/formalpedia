-- Prove2me | solution 3 for UpperTheory.V.Stick.mem_conjI
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:56:21.036523+00:00
-- url     : https://prove2.me/submissions/c3c14c7d-6c94-47e9-9db1-d0b93fe87b23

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
variable (M : ℕ) [NeZero M] (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K]
theorem solution (P : Ideal (𝓞 K)) (b : (ZMod M)ˣ) (x : 𝓞 K) : x ∈ conjI M K P b ↔ sgO M K b x ∈ P := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold conjI; try unfold sgO; first | tauto | simp_all | grind | aesop)
