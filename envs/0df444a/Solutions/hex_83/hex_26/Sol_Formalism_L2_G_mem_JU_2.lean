-- Prove2me | solution 2 for Formalism.L2.G.mem_JU
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:56:12.337197+00:00
-- url     : https://prove2.me/submissions/88f8c5f4-5037-4e40-bd25-1a3db2f43d9c

import Definitions.hex_1c.hex_5e.Def_Formalism_SatakeDualWeyl_StatementC
import Definitions.hex_16.hex_03.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SignBlockDeterminant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}
  (σE : E →ₐ[F] E) (J : Matrix (Fin N) (Fin N) E) (v : HeightOneSpectrum (𝓞 F))
  (spl : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F) (fr : GL (Fin N) (v.adicCompletion F))
theorem solution (a t : ℕ) (fixLast : Bool) (fc : ℕ) (x : GL (Fin N) (E ⊗[F] v.adicCompletion F)) :
    x ∈ JU σE J v spl fr a t fixLast fc ↔ x ∈ UPts σE J (v.adicCompletion F) ∧
      fr⁻¹ * bc ((RingHom.fst _ _).comp spl.toRingHom) x * fr ∈ JLoc F v N a t fixLast fc := by 
  exact Iff.rfl
