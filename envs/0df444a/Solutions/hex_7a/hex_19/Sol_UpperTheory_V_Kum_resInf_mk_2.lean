-- Prove2me | solution 2 for UpperTheory.V.Kum.resInf_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:17:57.22419+00:00
-- url     : https://prove2.me/submissions/b896bc2b-32d8-4c83-a160-0e5abc522d93

import Mathlib
import Definitions.hex_2a.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PartsSign
import Definitions.hex_0a.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_ConjStableShaFam
import Definitions.hex_8b.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_Mk0IdMapCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base
open scoped nonZeroDivisors
open UpperTheory UpperTheory.V UpperTheory.V.Kum
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] {l : ℕ} [Fact l.Prime]
theorem solution (D : LData F Ω l) (e : ℤ) (z : Z1 (qzTw D e)) (u : Uinf F Ω l) :
    resInf D e (Submodule.Quotient.mk z) u = z.1 (toGS Ω _ u.1) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
