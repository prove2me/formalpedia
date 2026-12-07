-- Prove2me | solution 2 for Formalism.MainNotions.BridgeLemVR.mem_locR_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:47:19.396486+00:00
-- url     : https://prove2.me/submissions/44db4a8b-6150-4ca2-b77e-6de5793aad6c

import Definitions.hex_be.hex_7a.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsMassConstOne
import Definitions.hex_33.hex_06.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_MassLandA
import Definitions.hex_0b.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemVR
import Theorems.hex_be.hex_52.Thm_Formalism_HermitianLattices_Ext_L3_WA_mem_locR_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemVR
open NumberField Formalism.HermitianLatticesTheory Formalism.ThetaLiftIndependence Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.RankOne nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [StarRing K]
theorem solution (p : Ideal (𝓞 K)) (x : K) :
    x ∈ locR (K := K) p ↔ ∃ s ∈ hcompl (K := K) p, s • x ∈ (1 : Submodule (𝓞 K) K) := by 
  exact Iff.rfl
