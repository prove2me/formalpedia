-- Prove2me | solution 1 for P2M_Formalism_L2_PairingIndexBounds_Ent_mem_deltaL__3087d4aecfd0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:08:34.224634+00:00
-- url     : https://prove2.me/submissions/11440114-f6a5-4343-8047-fa32ca6d583f

import Definitions.hex_f4.hex_ad.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_InterpolationHolds
import Definitions.hex_1f.hex_05.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_FockRSmulLeft

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.MainNotions.G
namespace Formalism.L2.PairingIndexBounds.Ent
theorem _root_.solution {O K : Type} [CommRing O] [Field K] [Algebra O K] {n : ℕ} {ν : Fin n → ℕ} {g : Matrix (Fin n) (Fin n) K}
    {F : MvPolynomial (Fin n × Fin n) K} :
    F ∈ deltaL O K n ν g ↔ rowAct K g F ∈ (weyl O n n le_rfl ν).map (toK O K) := Iff.rfl
end Formalism.L2.PairingIndexBounds.Ent
