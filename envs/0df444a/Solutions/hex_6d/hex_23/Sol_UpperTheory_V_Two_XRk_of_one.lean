-- Prove2me | solution 1 for UpperTheory.V.Two.XRk.of_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:56:21.556989+00:00
-- url     : https://prove2.me/submissions/cd3decb0-52a1-4e81-961a-a38cfa1511ee

import Definitions.hex_8b.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_Mk0IdMapCongr
import Definitions.hex_79.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StmtFields
import Definitions.hex_2c.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_LemmaK
import Definitions.hex_bc.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ModulusAdjoinISqrtNegPrimes
import Theorems.hex_95.hex_f4.Thm_UpperTheory_V_Two_CardLe_of_injective
import Theorems.hex_a2.hex_7d.Thm_UpperTheory_V_Two_xDual_one
import Theorems.hex_d2.hex_66.Thm_UpperTheory_V_Two_xDual_le_charOff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum
open scoped Pointwise
open UpperTheory UpperTheory.V
open UpperTheory.V.Two
variable (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
variable {F Ω}
namespace UpperTheory.V.Two
namespace XRk
theorem _root_.solution {l : ℕ} {U : Subgroup (G F Ω)} {r : ℕ} (h : XRk l 1 U r) (N : ℕ) : XRk l N U r := by
  have hle : XDual N U (ZMod l) (ZMod l) ≤ XDual 1 U (ZMod l) (ZMod l) := by
    rw [xDual_one]
    exact xDual_le_charOff N 1 U l
  exact CardLe.of_injective h (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
end XRk
end UpperTheory.V.Two
