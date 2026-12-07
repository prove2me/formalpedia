-- Prove2me | solution 1 for UpperTheory.V.Tower.yGal_res
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T08:01:35.023336+00:00
-- url     : https://prove2.me/submissions/f2ef0eb1-f7ca-4e44-bdf9-ad32dabe30f6

import Definitions.hex_bc.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_XTwApplyApply
import Definitions.hex_c2.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ClPullApply
import Definitions.hex_39.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_FnCycMap
import Definitions.hex_6a.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_GalOfCyc
import Definitions.hex_95.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalQuot
import Definitions.hex_4c.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_IdealNormClassCongr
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
variable (k Ω) (l : ℕ) [Fact l.Prime] (N : ℕ)
theorem solution (e : ℤ) (g : G k Ω) : yGal k Ω L l N e (resG L g) = yRep l N (galOf k L Ω) (galOf k L Ω) e g := by
  have h : ∀ u ∈ galOf k L Ω, yRep l N (galOf k L Ω) (galOf k L Ω) e u = 1 := fun u hu => LinearMap.ext fun y => by
    obtain ⟨x, rfl⟩ := Representation.Coinvariants.mk_surjective _ y
    exact Representation.Coinvariants.mk_self_apply _ (⟨u, hu⟩ : galOf k L Ω) x
  change yRep l N (galOf k L Ω) (galOf k L Ω) e ((galQuot k L Ω).1 (resG L g)).choose =
    yRep l N (galOf k L Ω) (galOf k L Ω) e g
  have h1 := ((galQuot k L Ω).1 (resG L g)).choose_spec
  generalize ((galQuot k L Ω).1 (resG L g)).choose = a at h1 ⊢
  have hm : g⁻¹ * a ∈ galOf k L Ω := by
    rw [← (galQuot k L Ω).2.1, MonoidHom.mem_ker, map_mul, map_inv, h1, inv_mul_cancel]
  symm
  rw [← mul_one (yRep l N (galOf k L Ω) (galOf k L Ω) e g), ← h _ hm, ← map_mul, mul_inv_cancel_left]
