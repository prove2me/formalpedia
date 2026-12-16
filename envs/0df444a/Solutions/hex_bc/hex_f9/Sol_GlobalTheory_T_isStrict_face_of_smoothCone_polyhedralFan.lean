-- Prove2me | solution 1 for GlobalTheory.T.isStrict_face_of_smoothCone_polyhedralFan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:53:31.057371+00:00
-- url     : https://prove2.me/submissions/9a6e750c-86c1-4407-b2ce-cb4237314db7

import Mathlib
import Definitions.hex_cb.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStrictFaceOfSmoothConePolyhedralFan
import Mathlib
import Definitions.hex_b5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotIsPrimZero
import Definitions.hex_2e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStrictFaceOfSmoothConePolyhedralFanStatement
import Theorems.hex_e9.hex_cd.Thm_GlobalTheory_PolFan_FaceStrict_isStrict_face_of_isCone


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O) (φ : InvFun O) (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X], IsPolyFanOn bar φ X → Dominates bar X → ∀ (m m' : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X) (s : Fin m' ↪ Fin m), IsCone bar φ γ → IsStrict bar φ fun i => γ (s i) := by
  first | exact @GlobalTheory.PolFan.FaceStrict.isStrict_face_of_isCone | exact GlobalTheory.PolFan.FaceStrict.isStrict_face_of_isCone | (intros; apply GlobalTheory.PolFan.FaceStrict.isStrict_face_of_isCone <;> assumption)
end _root_.GlobalTheory.T
