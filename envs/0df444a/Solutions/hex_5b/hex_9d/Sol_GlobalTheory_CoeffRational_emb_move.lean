-- Prove2me | solution 1 for GlobalTheory.CoeffRational.emb_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:56:43.82837+00:00
-- url     : https://prove2.me/submissions/3faa3e6c-af08-442c-adef-8680d9104d89

import Mathlib
import Definitions.hex_3a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselDatumAuxiliaryVectorOrthogonalImage
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
import Definitions.hex_89.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ActEEqOfConjRelated
import Definitions.hex_d7.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffRational
import Theorems.hex_09.hex_51.Thm_GlobalTheory_CoeffRational_emb_fix
import Theorems.hex_76.hex_24.Thm_GlobalTheory_CoeffRational_emb_iA
import Theorems.hex_39.hex_ef.Thm_GlobalTheory_CoeffRational_vecA_add
import Theorems.hex_49.hex_47.Thm_GlobalTheory_CoeffRational_vecA_emb
import Theorems.hex_cb.hex_c1.Thm_Formalism_HC_D7_exists_rep
import Theorems.hex_9c.hex_7a.Thm_GlobalTheory_BesselCompare_exists_rep
import Theorems.hex_44.hex_4d.Thm_GlobalTheory_RootExch_iA_add
import Theorems.hex_8c.hex_df.Thm_GlobalTheory_RootExch_iA_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.BesselData GlobalTheory.RootExch
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CoeffRational
open GlobalTheory.BesselCompare
variable {D : D7} {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
namespace GlobalTheory.CoeffRational
theorem _root_.solution (hι : HSpace.IsIsomEmb A B ι) {γ : GA D B} {h : GA D A} (hγ : EmbRel B A ι γ h) (x : B.V) :
    ∃ t, (mt B γ).mulVec (vecA B x) = vecA B x + iA ι t := by
  obtain ⟨a, ha⟩ := exists_rep A ((B.hT x).comp ι)
  have h1 : ∀ y, B.hD (x - ι a) (ι y) = 0 := fun y => hD_swap_zero (by
    show B.hT (x - ι a) (ι y) = 0
    rw [map_sub, LinearMap.sub_apply, hι a y, ha, LinearMap.comp_apply, sub_self])
  have h2 : vecA B x = vecA B (x - ι a) + iA ι (vecA A a) := by
    rw [← vecA_emb, ← vecA_add, sub_add_cancel]
  refine ⟨(mt A h).mulVec (vecA A a) + -vecA A a, ?_⟩
  rw [h2, Matrix.mulVec_add, emb_fix hγ h1, emb_iA hγ, iA_add, iA_neg]
  abel
end GlobalTheory.CoeffRational
