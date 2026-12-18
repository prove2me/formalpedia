-- Prove2me | solution 1 for GlobalTheory.SemiAbKer.kernel_props
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:26:37.352073+00:00
-- url     : https://prove2.me/submissions/2086eb70-3fdc-4720-9db9-3366f76c5f35

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_c9.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowFlatLocallyQuasiFinite
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_34.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyClosedAnalyticNonempty
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_c3.hex_20.Thm_GlobalTheory_IsAffineQuotient_quasiCompact
import Theorems.hex_db.hex_e4.Thm_GlobalTheory_LocLift_HasForm_of_comp
import Theorems.hex_dd.hex_4e.Thm_GlobalTheory_ProjBlowup_Proportional_of_comp
import Theorems.hex_09.hex_40.Thm_GlobalTheory_Retract_quasiCompact
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_c7.hex_35.Thm_GlobalTheory_SemiAbMulFlat_flat_and_locallyQuasiFinite_pow
import Theorems.hex_94.hex_24.Thm_GlobalTheory_Serre_IsTensor_quasiCompact
import Theorems.hex_38.hex_67.Thm_GlobalTheory_TangentCrit_locallyOfFinitePresentation_of_comp
import Theorems.hex_92.hex_d8.Thm_GlobalTheory_UU_TorusCompat_of_comp
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SemiAbKer
namespace GlobalTheory.SemiAbKer
theorem _root_.solution : ∀ (R : Type) [CommRing R] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ (N : ℕ), N ≠ 0 →
    IsSeparated (pullback.fst ((𝟙 G) ^ N : G ⟶ G).left η[G].left ≫ G.hom) ∧
      LocallyOfFinitePresentation (pullback.fst ((𝟙 G) ^ N : G ⟶ G).left η[G].left ≫ G.hom) ∧
      QuasiCompact (pullback.fst ((𝟙 G) ^ N : G ⟶ G).left η[G].left ≫ G.hom) ∧
      QuasiSeparated (pullback.fst ((𝟙 G) ^ N : G ⟶ G).left η[G].left ≫ G.hom) ∧
      LocallyQuasiFinite (pullback.fst ((𝟙 G) ^ N : G ⟶ G).left η[G].left ≫ G.hom) ∧
      Flat (pullback.fst ((𝟙 G) ^ N : G ⟶ G).left η[G].left ≫ G.hom) := by
  intro R _ G _ _ hG N hN
  have := hG.smooth
  have := hG.separated
  have := hG.quasiCompact
  set f : G.left ⟶ G.left := ((𝟙 G) ^ N : G ⟶ G).left with hf
  set e : Sp R ⟶ G.left := η[G].left with he
  have hfw : f ≫ G.hom = G.hom := Over.w _
  have hew : e ≫ G.hom = 𝟙 _ := Over.w η[G]
  have hπ : pullback.fst f e ≫ G.hom = pullback.snd f e := by
    rw [← hfw, ← Category.assoc, pullback.condition, Category.assoc, hew, Category.comp_id]
  obtain ⟨hfl, hqf⟩ := GlobalTheory.SemiAbMulFlat.flat_and_locallyQuasiFinite_pow _ G hG N hN
  have : LocallyOfFinitePresentation (f ≫ G.hom) := by rw [hfw]; infer_instance
  have : LocallyOfFinitePresentation f := GlobalTheory.TangentCrit.locallyOfFinitePresentation_of_comp f G.hom
  have : QuasiCompact (f ≫ G.hom) := by rw [hfw]; infer_instance
  have : QuasiCompact f := QuasiCompact.of_comp f G.hom
  have : IsSeparated (f ≫ G.hom) := by rw [hfw]; infer_instance
  have : IsSeparated f := IsSeparated.of_comp f G.hom
  have : Flat f := hfl
  have : LocallyQuasiFinite f := hqf
  rw [hπ]
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, ?_, inferInstance⟩
  infer_instance
end GlobalTheory.SemiAbKer
