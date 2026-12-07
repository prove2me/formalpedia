-- Prove2me | solution 2 for Formalism.HermitianLattices.Ext.L3.D2.NO.scal_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:48:44.868012+00:00
-- url     : https://prove2.me/submissions/45a9ac53-2a1a-490d-9a28-9737115529fe

import Definitions.hex_5f.hex_62.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsDualBound
import Definitions.hex_ac.hex_e3.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsMulEqUnifPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.D2
variable {K F : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
open Formalism.HermitianLattices.Ext.L3.D2.NO
theorem solution {κ : Type} (𝔭 : Ideal (𝓞 F)) (a : K) (v : κ × κ → (pK K 𝔭 0).toAddSubgroup)
    (i j : κ) : scal κ 𝔭 a v i j = a * (v (i, j) : K) := by 
  rfl
