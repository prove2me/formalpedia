-- Prove2me | solution 1 for GlobalTheory.HodgeCoh.secTrace_restrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T17:56:03.24128+00:00
-- url     : https://prove2.me/submissions/2aa6708a-d839-42bf-a93a-6d0df70e676d

import Mathlib
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgePull
import Definitions.hex_41.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormResFormPullFormPull
import Theorems.hex_5e.hex_f1.Thm_GlobalTheory_HodgeCoh_isIso_map_homOfLE
import Theorems.hex_f6.hex_af.Thm_P2M_GlobalTheory_HodgeCoh_isIso___app_0242f1fb4d0e
import Theorems.hex_d0.hex_ba.Thm_GlobalTheory_HodgeCoh_preimage_square
import Theorems.hex_bb.hex_03.Thm_GlobalTheory_HodgeCoh_app_square
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_42.hex_bc.Thm_GlobalTheory_HodgeCoh_algTrace_of_isPushout
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HodgeCoh GlobalTheory.CechDR
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HodgeCoh
namespace GlobalTheory.HodgeCoh
theorem _root_.solution {k : Type} [CommRing k] {X X' : Scheme.{0}} {s : X ⟶ Sp k}
    {s' : X' ⟶ Sp k} {f : X' ⟶ X} [IsFinite f] [Etale f] (V : X.Opens) {U : X.Opens}
    (hU : IsAffineOpen U) (hUV : U ≤ V) (hU' : IsAffineOpen (V.ι ⁻¹ᵁ U))
    (h : (f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U) ≤ (f ⁻¹ᵁ V).ι ⁻¹ᵁ (f ⁻¹ᵁ U)) (b' : Sec s' (f ⁻¹ᵁ U)) :
    secTrace (f := f ∣_ V) (V.ι ≫ s) ((f ⁻¹ᵁ V).ι ≫ s') hU'
        (Sec.res ((f ⁻¹ᵁ V).ι ≫ s') h (appSec s' ((f ⁻¹ᵁ V).ι ≫ s') (f ⁻¹ᵁ V).ι (f ⁻¹ᵁ U) b')) =
      appSec s (V.ι ≫ s) V.ι U (secTrace s s' hU b') := by
  have hw : (f ⁻¹ᵁ V).ι ≫ f = f ∣_ V ≫ V.ι := (morphismRestrict_ι f V).symm
  letI := secAlg s s' f U
  letI : Algebra (Sec s U) (Sec (V.ι ≫ s) (V.ι ⁻¹ᵁ U)) := (appSec s (V.ι ≫ s) V.ι U).toAlgebra
  letI : Algebra (Sec s' (f ⁻¹ᵁ U)) (Sec ((f ⁻¹ᵁ V).ι ≫ s') ((f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U))) :=
    ((Sec.res ((f ⁻¹ᵁ V).ι ≫ s') h : _ →+* _).comp
      (appSec s' ((f ⁻¹ᵁ V).ι ≫ s') (f ⁻¹ᵁ V).ι (f ⁻¹ᵁ U))).toAlgebra
  letI := secAlg (V.ι ≫ s) ((f ⁻¹ᵁ V).ι ≫ s') (f ∣_ V) (V.ι ⁻¹ᵁ U)
  letI : Algebra (Sec s U) (Sec ((f ⁻¹ᵁ V).ι ≫ s') ((f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U))) :=
    ((appSec (V.ι ≫ s) ((f ⁻¹ᵁ V).ι ≫ s') (f ∣_ V) (V.ι ⁻¹ᵁ U)).comp
      (appSec s (V.ι ≫ s) V.ι U)).toAlgebra
  have hsq : ∀ b : Sec s U, appSec (V.ι ≫ s) ((f ⁻¹ᵁ V).ι ≫ s') (f ∣_ V) (V.ι ⁻¹ᵁ U)
      (appSec s (V.ι ≫ s) V.ι U b) = Sec.res ((f ⁻¹ᵁ V).ι ≫ s') h
        (appSec s' ((f ⁻¹ᵁ V).ι ≫ s') (f ⁻¹ᵁ V).ι (f ⁻¹ᵁ U) (appSec s s' f U b)) :=
    fun b ↦ (app_square hw U h b).symm
  haveI : IsScalarTower (Sec s U) (Sec (V.ι ≫ s) (V.ι ⁻¹ᵁ U))
      (Sec ((f ⁻¹ᵁ V).ι ≫ s') ((f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U))) := .of_algebraMap_eq fun _ ↦ rfl
  haveI : IsScalarTower (Sec s U) (Sec s' (f ⁻¹ᵁ U))
      (Sec ((f ⁻¹ᵁ V).ι ≫ s') ((f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U))) := .of_algebraMap_eq hsq
  haveI : IsIso (CommRingCat.ofHom (algebraMap (Sec s U) (Sec (V.ι ≫ s) (V.ι ⁻¹ᵁ U)))) :=
    isIso_ι_app V U hUV
  haveI : IsIso (CommRingCat.ofHom (algebraMap (Sec s' (f ⁻¹ᵁ U))
      (Sec ((f ⁻¹ᵁ V).ι ≫ s') ((f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U))))) := by
    have : IsIso ((f ⁻¹ᵁ V).ι.app (f ⁻¹ᵁ U)) := isIso_ι_app _ _ (f.preimage_mono hUV)
    have : IsIso ((f ⁻¹ᵁ V : Scheme.{0}).presheaf.map (homOfLE h).op) :=
      isIso_map_homOfLE h (preimage_square hw U)
    change IsIso ((f ⁻¹ᵁ V).ι.app (f ⁻¹ᵁ U) ≫ (f ⁻¹ᵁ V : Scheme.{0}).presheaf.map (homOfLE h).op)
    infer_instance
  haveI : Algebra.IsPushout (Sec s U) (Sec s' (f ⁻¹ᵁ U)) (Sec (V.ι ≫ s) (V.ι ⁻¹ᵁ U))
      (Sec ((f ⁻¹ᵁ V).ι ≫ s') ((f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U))) :=
    CommRingCat.isPushout_iff_isPushout.1 (IsPushout.of_vert_isIso ⟨by ext b; exact (hsq b).symm⟩)
  haveI := this.symm
  haveI := sec_finite (s := s) (s' := s') (f := f) hU
  haveI := sec_etale (s := s) (s' := s') (f := f) hU
  haveI := sec_finite (s := V.ι ≫ s) (s' := (f ⁻¹ᵁ V).ι ≫ s') (f := f ∣_ V) hU'
  haveI := sec_etale (s := V.ι ≫ s) (s' := (f ⁻¹ᵁ V).ι ≫ s') (f := f ∣_ V) hU'
  haveI := projective_of_etale (Sec s U) (Sec s' (f ⁻¹ᵁ U))
  haveI := projective_of_etale (Sec (V.ι ≫ s) (V.ι ⁻¹ᵁ U))
    (Sec ((f ⁻¹ᵁ V).ι ≫ s') ((f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U)))
  change algTrace (Sec (V.ι ≫ s) (V.ι ⁻¹ᵁ U)) (Sec ((f ⁻¹ᵁ V).ι ≫ s') ((f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U)))
      (algebraMap (Sec s' (f ⁻¹ᵁ U)) (Sec ((f ⁻¹ᵁ V).ι ≫ s') ((f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U))) b') =
    algebraMap (Sec s U) (Sec (V.ι ≫ s) (V.ι ⁻¹ᵁ U)) (algTrace (Sec s U) (Sec s' (f ⁻¹ᵁ U)) b')
  exact algTrace_of_isPushout (C := Sec (V.ι ≫ s) (V.ι ⁻¹ᵁ U))
    (C' := Sec ((f ⁻¹ᵁ V).ι ≫ s') ((f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U))) b'
end GlobalTheory.HodgeCoh
