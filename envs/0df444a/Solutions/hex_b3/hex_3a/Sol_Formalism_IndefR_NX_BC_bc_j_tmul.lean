-- Prove2me | solution 1 for Formalism.IndefR.NX.BC.bc_j_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:33:11.330577+00:00
-- url     : https://prove2.me/submissions/ea3ab7bc-ce6c-41da-8087-ea01e4ace9c7

import Definitions.hex_b4.hex_f3.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_GoodPartLeTypeSubspace
import Definitions.hex_ca.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_Objects
import Definitions.hex_cd.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_CoreBC
import Theorems.hex_17.hex_03.Thm_Formalism_IndefR_NX_BC_jbc_tmul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.NX Formalism.IndefR.NX.BC
variable {Ks L0 : Type} [Field L0] [NumberField L0] [Field Ks] [NumberField Ks] [Algebra Ks L0]
variable (L : Type) [Field L] [NumberField L] [Algebra L0 L] [Algebra Ks L] [IsScalarTower Ks L0 L]
variable {WL : Type} [AddCommGroup WL] [Module L0 WL] [Module Ks WL] [IsScalarTower Ks L0 WL]
variable {W : (L0 →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)]
variable {G0 : Type} [Group G0]
variable (A : Arith.FormsL L0 Ks WL W G0)
namespace Formalism.IndefR.NX.BC
theorem _root_.solution (σ : L →+* ℂ) (a : L) (x : WL) :
    (bc L A).j σ (a ⊗ₜ[L0] x : L ⊗[L0] WL) = σ a • A.j (σ.comp (algebraMap L0 L)) x :=
  jbc_tmul A.j σ a x
end Formalism.IndefR.NX.BC
