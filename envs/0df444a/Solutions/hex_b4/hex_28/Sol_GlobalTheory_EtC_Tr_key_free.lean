-- Prove2me | solution 1 for GlobalTheory.EtC.Tr.key_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:18:12.334375+00:00
-- url     : https://prove2.me/submissions/3d49cc05-fdaf-46d6-8934-f46cf513c0ad

import Mathlib
import Definitions.hex_36.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsZeroFreeSchOfIsEmpty
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageCochainExists
import Definitions.hex_06.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZmodSemilinear
import Definitions.hex_08.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RedCompatOfFiniteEtale
import Theorems.hex_b0.hex_61.Thm_GlobalTheory_EtC_Tr_exists_free_restr
import Theorems.hex_38.hex_96.Thm_GlobalTheory_EtC_Tr_isTransfer_reduce
import Theorems.hex_5e.hex_2f.Thm_GlobalTheory_EtC_CupSpec_freeGen_res
import Theorems.hex_41.hex_92.Thm_GlobalTheory_EtC_CupSpec_free_exists
import Theorems.hex_2d.hex_02.Thm_GlobalTheory_EtC_CupSpec_free_ext
import Theorems.hex_59.hex_14.Thm_GlobalTheory_EtC_CupSpec_map_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Tr
open GlobalTheory.EtC.CupSpec
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
namespace GlobalTheory.EtC.Tr
theorem _root_.solution {Z X : Scheme.{0}} {f : Z ⟶ X} {I : Shv R} {J : Shv S} (A : freeSch R Z ⟶ I) (B : freeSch S Z ⟶ J)
    (ρ' : I ⟶ (restr φ).obj J)
    (hAB : ∀ V z, Sec.map B (freeGen S (yoneda.obj Z) V z) = Sec.map ρ' (Sec.map A (freeGen R (yoneda.obj Z) V z)))
    {tR : freeSch R X ⟶ freeSch R Z} (htR : IsTransfer R f tR) {tS : freeSch S X ⟶ freeSch S Z}
    (huniq : ∀ t, IsTransfer S f t → t = tS) (U : Scheme.{0}) (y : U ⟶ X) :
    Sec.map B (Sec.map tS (freeGen S (yoneda.obj X) U y)) =
      Sec.map ρ' (Sec.map A (Sec.map tR (freeGen R (yoneda.obj X) U y))) := by
  obtain ⟨ι, hι⟩ := exists_free_restr φ (yoneda.obj Z)
  obtain ⟨t', ht'⟩ := free_exists (R := S) (yoneda.obj X) (freeSch S Z)
    (fun U y => show Sec (freeSch S Z) U from Sec.map ι (Sec.map tR (freeGen R (yoneda.obj X) U y)))
    (fun V U g y => by
      refine (map_res ι g _).trans ?_
      change Sec.map ι (Sec.res g (Sec.map tR (freeGen R (yoneda.obj X) U y))) = _
      rw [map_res, freeGen_res])
  have hT := huniq t' (isTransfer_reduce φ htR ι hι t' ht')
  subst hT
  rw [ht']
  have hm : ι ≫ (restr φ).map B = A ≫ ρ' := free_ext _ _ (fun V z => by
    change Sec.map B (Sec.map ι (freeGen R (yoneda.obj Z) V z)) = Sec.map ρ' (Sec.map A (freeGen R (yoneda.obj Z) V z))
    rw [hι]
    exact hAB V z)
  exact congrArg (fun g => Sec.map g (Sec.map tR (freeGen R (yoneda.obj X) U y))) hm
end GlobalTheory.EtC.Tr
