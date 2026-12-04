-- Prove2me | solution 1 for UpperTheory.Gal.G3.pExtGood
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:16:44.391198+00:00
-- url     : https://prove2.me/submissions/b9ac8afc-3a8c-47ac-9954-714ac9853ec3

import Definitions.hex_a2.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_SplitsBasic
import Definitions.hex_90.hex_38.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PExtGood
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.GalV GlobalTheory.HodgeCoh TensorProduct UpperTheory.Gal.G3
open UpperTheory.Gal.Int.Geo (FEt Cover gen piece IsHEig)
universe u v
namespace UpperTheory.Gal.G3
theorem _root_.solution :
    (∀ {B : Scheme.{0}} {R : Type} [Field R] (T : Th.{u} B R) (L : Type) [Field L] [Algebra R L] {Z Y : Scheme.{0}} (p : Z ⟶ B) (q : Y ⟶ B) (s : Y ⟶ Z) (tr : T.H q →ₗ[R] T.H p), T.IsTr p q s tr → (T.ext L).IsTr p q s (tr.baseChange L)) → ExtGood.{u} := by
  intro htr B R _ T L _ _ hG
  refine ⟨?_, ?_⟩
  · intro Z W p r c hc G _ _ a hgal
    have hinj := hG.inj p r c hc G a hgal
    show Function.Injective (LinearMap.baseChange L (T.pull c hc))
    rw [LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ hinj
  · intro Z Y p q s _ _ hs
    obtain ⟨tr, htr'⟩ := hG.tr p q s hs
    exact ⟨tr.baseChange L, htr T L p q s tr htr'⟩
end UpperTheory.Gal.G3
