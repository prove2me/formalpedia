-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Model_res_spread_24b90255a68c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:44:55.92848+00:00
-- url     : https://prove2.me/submissions/ea96dcb6-75cb-488c-81e1-85bc3650c89d

import Mathlib
import Definitions.hex_e0.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadGlue
import Definitions.hex_25.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsIsoGlueTwo
import Definitions.hex_04.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PVectorBundleLocal
import Definitions.hex_80.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadBundle
import Definitions.hex_b9.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_GlueCoherence
import Definitions.hex_bf.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadGlue
import Theorems.hex_6b.hex_15.Thm_P2M_GroundTheory_Heights__Heights_Model_mapIso_pullbackCompIso_refl_d1a5cb173cc5
import Theorems.hex_0c.hex_82.Thm_P2M_GroundTheory_Heights__Heights_Model_pullbackCompIso_comp__3ff0e312897d
import Theorems.hex_3b.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_Model_pullbackIsoAlong_refl_4b91b8287c9c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_Model_pullbackIsoAlong_refl_4b91b8287c9c



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Model
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace GroundTheory.Heights₂.Heights.Model
theorem _root_.solution {T' T V W Q Y : Scheme.{0}} (u : T' ⟶ T) {g : T ⟶ V} {ℓ : V ⟶ W} {t : T ⟶ Q}
    {gW : Q ⟶ W} {ιQ : Q ⟶ Y} {ι : T ⟶ Y} (mRh : g ≫ ℓ = t ≫ gW) (hιQ : t ≫ ιQ = ι)
    {g' : T' ⟶ V} {s : T' ⟶ Q} {ι' : T' ⟶ Y} (eg : u ≫ g = g') (es : u ≫ t = s) (eι : u ≫ ι = ι')
    (A : g' ≫ ℓ = s ≫ gW) (B : s ≫ ιQ = ι') {E' : W.Modules} {E : Y.Modules}
    (α : (Scheme.Modules.pullback gW).obj E' ≅ (Scheme.Modules.pullback ιQ).obj E) :
    pullbackCompIso eg (Iso.refl ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback ℓ).obj E'))) ≪≫
      (Scheme.Modules.pullback u).mapIso ((pullbackCompIso mRh (Iso.refl _)).symm ≪≫
        pullbackCompIso (rfl : t ≫ gW = t ≫ gW) α ≪≫ (pullbackCompIso hιQ (Iso.refl _)).symm) ≪≫
      (pullbackCompIso eι (Iso.refl ((Scheme.Modules.pullback ι).obj E))).symm =
    (pullbackCompIso A (Iso.refl _)).symm ≪≫ pullbackCompIso (rfl : s ≫ gW = s ≫ gW) α ≪≫
      (pullbackCompIso B (Iso.refl _)).symm := by
  have k1 : u ≫ t ≫ gW = s ≫ gW := by rw [← Category.assoc, es]
  have h1 := mapIso_pullbackCompIso_refl u mRh eg k1 A E'
  have h2 := pullbackCompIso_comp' u (rfl : t ≫ gW = t ≫ gW) es k1 rfl α
  have h2' : (Scheme.Modules.pullback u).mapIso (pullbackCompIso (rfl : t ≫ gW = t ≫ gW) α) =
      (pullbackCompIso k1 (Iso.refl _)).symm ≪≫ pullbackCompIso (rfl : s ≫ gW = s ≫ gW) α ≪≫
        pullbackCompIso es (Iso.refl _) := by
    rw [h2]
    simp only [Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.symm_self_id, Iso.trans_refl]
  have h3 := mapIso_pullbackCompIso_refl u hιQ es eι B E
  simp only [Functor.mapIso_trans, Functor.mapIso_symm, h1, h2', h3]
  simp only [Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc, Iso.self_symm_id_assoc,
    Iso.self_symm_id, Iso.trans_refl]
end GroundTheory.Heights₂.Heights.Model
