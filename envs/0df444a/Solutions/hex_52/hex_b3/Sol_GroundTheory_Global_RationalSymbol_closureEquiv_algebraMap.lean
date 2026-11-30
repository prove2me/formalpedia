-- Prove2me | solution 1 for GroundTheory.Global.RationalSymbol.closureEquiv_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:30:55.815129+00:00
-- url     : https://prove2.me/submissions/30a0906a-de1b-4abc-8fee-73252e570df4

import Mathlib
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
import Definitions.hex_8d.hex_5a.Def_GroundTheory_LocalFields_ExplicitQp
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
import Definitions.hex_29.hex_71.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField
noncomputable section
open GroundTheory.Global.RationalSymbol
variable (v : HeightOneSpectrum (𝓞 ℚ))
namespace GroundTheory.Global.RationalSymbol
theorem _root_.solution (x : v.adicCompletion ℚ) :
    closureEquiv v (algebraMap _ (AlgebraicClosure (v.adicCompletion ℚ)) x) =
      algebraMap ℚ_[prime v] (AlgebraicClosure ℚ_[prime v]) (padicRingEquiv v x) :=
  IsAlgClosure.equivOfEquiv_algebraMap _ _ _ x
end GroundTheory.Global.RationalSymbol
