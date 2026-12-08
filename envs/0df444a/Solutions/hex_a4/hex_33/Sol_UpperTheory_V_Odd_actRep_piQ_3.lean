-- Prove2me | solution 3 for UpperTheory.V.Odd.actRep_piQ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T17:00:36.771937+00:00
-- url     : https://prove2.me/submissions/fe54c90d-6fc9-4777-a513-298098711f14

import Definitions.hex_a9.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimeSetBoundDataOfPrimitiveChar
import Definitions.hex_7b.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemZpowersIff
import Definitions.hex_8b.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_Mk0IdMapCongr
import Definitions.hex_21.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ZeroMemUnrHom
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Bern
open UpperTheory UpperTheory.V UpperTheory.V.Odd
variable {Ω : Type} [Field Ω]
variable (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
variable {E}
variable {Ω} [IsAlgClosure E Ω] {l : ℕ} [Fact l.Prime]
theorem solution (D : LData E Ω l) (e : ℤ) {N : ℕ} (ρ : (ZMod N)ˣ →* (E ≃ₐ[ℚ] E)) (b : (ZMod N)ˣ) :
    actRep D e ρ (piQ ρ b) = galoisActionOnCohomology D e (ρ b).toRingEquiv := by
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
  | (try unfold actRep; try unfold piQ; try unfold galoisActionOnCohomology; first | rfl | omega | ring | norm_num | simp_all | grind)
