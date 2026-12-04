-- Prove2me | solution 1 for GlobalTheory.SmallThetaModules.exists_locP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:16:16.936177+00:00
-- url     : https://prove2.me/submissions/6e7418c9-9b14-4710-98b9-bc56ae712102

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_1a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaXNonemptyProvisional
import Definitions.hex_64.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotForallNonemptyLocP
import Theorems.hex_64.hex_68.Thm_GlobalTheory_SmallThetaModules_pureT_mlin
import Theorems.hex_b4.hex_75.Thm_GlobalTheory_SmallThetaModules_pureT_span
import Theorems.hex_82.hex_bd.Thm_GlobalTheory_SmallThetaModules_pureT_sep
import Theorems.hex_35.hex_34.Thm_GlobalTheory_SmallThetaModules_exists_lift
import Theorems.hex_17.hex_ea.Thm_GlobalTheory_SmallThetaModules_exists_module
import Theorems.hex_a8.hex_d0.Thm_GlobalTheory_SmallThetaModules_exists_thetaMap
import Theorems.hex_92.hex_4d.Thm_P2M_GlobalTheory_SmallThetaModules_exists_thetaMap__b4bd8d6464f6
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.KudlaSiegelWeil
open GlobalTheory GlobalTheory.SmallThetaModules
variable {D : D7} {X : ThetaX D}
namespace GlobalTheory.SmallThetaModules
theorem _root_.solution (L : LocW D X) (hL : PureSep L) :
    ∃ P : LocP L, ∀ V V' W α β v,
      (∃ f, IsThetaMap L V W β (β / α) v (P.piRep V V' W α β v) f ∧ f (L.vac V W v) ≠ 0) →
        P.pL V V' W α β v (L.vac V W v) ≠ 0 := by
  choose M iA iM π hπ using fun (V _V' W : HS D) (α β : X.Chr) v => exists_module L V W β (β / α) v
  choose p hp hp0 hpv using fun (V V' W : HS D) (α β : X.Chr) v =>
    exists_thetaMap' L V W β (β / α) v (π V V' W α β v)
  choose q hq hq0 hqv using fun (V V' W : HS D) (α β : X.Chr) v =>
    exists_thetaMap L V' W α (α / β) v (π V V' W α β v) (p V V' W α β v (L.vac V W v))
  choose P hP using fun (V V' W : HS D) (α β : X.Chr) =>
    exists_lift (L.vac V W) (L.pure V W) (hL V W) (fun v => p V V' W α β v (L.vac V W v)) (p V V' W α β)
  choose Q hQ using fun (V V' W : HS D) (α β : X.Chr) =>
    exists_lift (L.vac V' W) (L.pure V' W) (hL V' W) (fun v => p V V' W α β v (L.vac V W v)) (q V V' W α β)
  exact ⟨{
    PiT := M
    piRep := π
    pi_def := hπ
    pL := p
    pL' := q
    pL_th := hp
    pL'_th := hq
    pL_ne := hp0
    pL'_ne := hq0
    pL'_sph := fun V V' W α β v _ h => hqv V V' W α β (Sum.inl v) h
    PiG := fun V V' W α β => RTens fun v => p V V' W α β v (L.vac V W v)
    purePi := fun V V' W α β => pureT fun v => p V V' W α β v (L.vac V W v)
    purePi_mlin := fun V V' W α β ξ v c x y h => by classical exact pureT_mlin h v c x y
    purePi_span := fun V V' W α β => pureT_span _
    purePi_sep := fun V V' W α β l hl => pureT_sep _ l hl
    pG := P
    pG' := Q
    pG_pure := hP
    pG'_pure := hQ }, hpv⟩
end GlobalTheory.SmallThetaModules
