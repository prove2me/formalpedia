-- Prove2me | solution 1 for UpperTheory.V.Tower.descHom_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:57:16.917268+00:00
-- url     : https://prove2.me/submissions/11256eea-b5f2-41f2-987c-66e3c99e9ef6

import Definitions.hex_bc.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_XTwApplyApply
import Definitions.hex_c2.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ClPullApply
import Definitions.hex_39.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_FnCycMap
import Definitions.hex_6a.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_GalOfCyc
import Definitions.hex_95.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalQuot
import Definitions.hex_4c.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_IdealNormClassCongr
import Theorems.hex_ba.hex_c9.Thm_UpperTheory_V_Base_galQuot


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
open scoped nonZeroDivisors
open UpperTheory UpperTheory.V UpperTheory.V.Tower
variable {k Ω : Type} [Field k] [NumberField k] [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω]
variable (L : Type) [Field L] [NumberField L] [Algebra k L] [Algebra L Ω] [IsScalarTower k L Ω] [IsAlgClosure L Ω]
variable [Normal k L]
namespace UpperTheory.V.Tower
theorem _root_.solution {M : Type} [Monoid M] (π : G k Ω →* M) (h : ∀ g ∈ galOf k L Ω, π g = 1) (g : G k Ω) :
    descHom L π h (resG L g) = π g := by
  have h1 := ((galQuot k L Ω).1 (resG L g)).choose_spec
  show π ((galQuot k L Ω).1 (resG L g)).choose = π g
  generalize ((galQuot k L Ω).1 (resG L g)).choose = a at h1 ⊢
  have : a⁻¹ * g ∈ galOf k L Ω := by
    rw [← (galQuot k L Ω).2.1, MonoidHom.mem_ker, map_mul, map_inv, h1, inv_mul_cancel]
  rw [← mul_one (π a), ← h _ this, ← map_mul, mul_inv_cancel_left]
end UpperTheory.V.Tower
