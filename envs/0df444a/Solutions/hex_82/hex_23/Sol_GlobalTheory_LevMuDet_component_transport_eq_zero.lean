-- Prove2me | solution 1 for GlobalTheory.LevMuDet.component_transport_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-17T23:24:43.420329+00:00
-- url     : https://prove2.me/submissions/86b54689-6493-4760-806b-29a438aa14cd

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiEntryInvariant
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_df.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowEqSpan
import Definitions.hex_b4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DetIntOfLevel
import Definitions.hex_f9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MuCharacterDetLevelEqLocalTameProduct
import Theorems.hex_a2.hex_c5.Thm_GlobalTheory_LevMuDet_component_map_eq_zero
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_cb.hex_70.Thm_GlobalTheory_TwU_mem_seamP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LevMuDet
open GlobalTheory.Mem.Col2 GlobalTheory.Mem.ReadEx GlobalTheory.Mem.LocTriv Formalism.L2.Host
open Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Fields} (s : Seam D X)
variable {s} (ι : AfE X.F X.E ≃+* AfE D.host.F D.host.E) (hrat : ∀ x : X.E, ι (x ⊗ₜ[X.F] 1) = s.iE x ⊗ₜ[D.host.F] 1)
  (hint : ∀ y, ι y ∈ RInt D.host.F D.host.E ↔ y ∈ RInt X.F X.E)
include hrat hint
namespace GlobalTheory.LevMuDet
theorem _root_.solution {P : HeightOneSpectrum (𝓞 X.E)} {z : AfE X.F X.E} (hz : evP X.F P z = 0) : evP D.host.F (seamP s P) (ι z) = 0 :=
  component_map_eq_zero ι.toRingHom (fun y hy => (hint y).2 hy)
    (fun b hb => ⟨RingOfIntegers.mapRingEquiv s.iE b, (mem_seamP s P b).2 hb, hrat b⟩) hz
end GlobalTheory.LevMuDet
