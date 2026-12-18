-- Prove2me | solution 1 for GlobalTheory.ChainPts.SysB.KerRho.toBase_omegaMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T01:02:43.836078+00:00
-- url     : https://prove2.me/submissions/75108821-e5db-4f52-9995-4e1d96424e17

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_77.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBaseChangeFiniteProjectiveReflexive
import Definitions.hex_b0.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingChainExists
import Definitions.hex_82.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeNakayamaApproximation
import Definitions.hex_22.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSMulRegularOfIsReflexive
import Definitions.hex_21.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaMapHodgeTate
import Theorems.hex_66.hex_c1.Thm_GlobalTheory_PDivGroup_SemiHom_omega_naturality


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.GroupBplus (IsPropG TorsionMap dualVec EF_dualVec)
open GlobalTheory.RingChain (RChain IsOf)
open GlobalTheory.PDivGroup (muRoot omegaMap tateMap dualHom dlog hodgeTate)
open GlobalTheory.PerfdLat (PrismData ConstTate eps dualBaseChange bcTate bcChar)
open GlobalTheory.Published (CycPerfd)
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB GlobalTheory.ChainPts.SysB.KerRho
namespace GlobalTheory.ChainPts.SysB.KerRho
theorem _root_.solution {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (R : Type) [CommRing R] [Algebra A R]
    {G G' : PDivGroup p A} (f : G ⟶ G') (w : G'.omega) : (G.toBase R).omega (omegaMap G G' f w) =
      omegaMap _ _ (PDivGroup.baseChangeMap R f) ((G'.toBase R).omega w) :=
  PDivGroup.SemiHom.omega_naturality _ _ f _ (fun _ _ => rfl) w
end GlobalTheory.ChainPts.SysB.KerRho
