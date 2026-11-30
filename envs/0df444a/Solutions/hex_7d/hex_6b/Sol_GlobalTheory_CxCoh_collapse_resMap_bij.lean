-- Prove2me | solution 1 for GlobalTheory.CxCoh.collapse_resMap_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:25:07.848418+00:00
-- url     : https://prove2.me/submissions/cc7d435a-40e3-469e-8365-9a2a4f4c7aac

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_65.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JoinedMapsAgreeCohomologyZeroOneInstancesStatement
import Definitions.hex_41.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JoinedMapsAgreeCohomologyTwoInstancesStatement
import Definitions.hex_c5.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalH0BijectiveH1InjectiveUniversesStatement
import Definitions.hex_97.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalH1SurjectiveUniversesStatement
import Definitions.hex_ac.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalH2InjectiveAllUniversesStatement
import Definitions.hex_00.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalH2SurjectiveUniversesStatement
import Definitions.hex_dd.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourTermComplexRestrictionBijectiveCollapse
import Theorems.hex_c1.hex_08.Thm_GlobalTheory_CxCoh_Collapse_bij_of_two
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_e5.hex_fd.Thm_GlobalTheory_CxCoh_CxMap_cohomOne_pullback_comp
import Theorems.hex_8b.hex_01.Thm_GlobalTheory_CxCoh_CxMap_cohomTwo_pullback_comp
import Theorems.hex_df.hex_be.Thm_GlobalTheory_CxCoh_CxMap_cohomZero_pullback_comp
import Theorems.hex_8f.hex_e9.Thm_GlobalTheory_T_joinedMapsAgreeCohomologyTwo_instances
import Theorems.hex_7b.hex_bf.Thm_GlobalTheory_T_joinedMapsAgreeCohomologyZeroOne_instances
import Theorems.hex_9d.hex_92.Thm_GlobalTheory_T_vertical_h0_bijective_h1_injective_universes
import Theorems.hex_70.hex_bc.Thm_GlobalTheory_T_vertical_h1_surjective_universes
import Theorems.hex_cc.hex_1f.Thm_GlobalTheory_T_vertical_h2_injective_three_universe_pairs
import Theorems.hex_ed.hex_87.Thm_GlobalTheory_T_vertical_h2_surjective_universes


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.CxCoh
set_option autoImplicit false
noncomputable section
open GlobalTheory.CxCoh.Collapse
namespace GlobalTheory.CxCoh
theorem _root_.solution : ∀ (C : Type 1) [Category.{0} C] (D : Type) [Category.{0} D] (K : Cx C) (ℓ : D ⥤ C)
    (q : C ⥤ D) (S : C ⥤ C) (u : 𝟭 C ⟶ S) (w : q ⋙ ℓ ⟶ S) (ε : 𝟭 D ⟶ ℓ ⋙ q), (∀ T, K.QAt (u.app T)) →
    (∀ U, K.QAt (ℓ.map (ε.app U) ≫ w.app (ℓ.obj U))) → (K.resMap ℓ).Bij := by
  intro C _ D _ K ℓ q S u w ε hu hε
  let U := uMap K S u
  let W := wMap K ℓ q S w
  let E := eMap K ℓ q S w ε
  have jU : U.Joined (K.resMap S) u := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have jW : ((K.resMap ℓ).comp W).Joined (K.resMap S) w := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have jE : E.Joined (W.comp ((K.res S).resMap ℓ)) ε :=
    ⟨fun _ x ↦ (K.M0.map_comp _ _ x).symm, fun _ x ↦ (K.M1.map_comp _ _ x).symm,
      fun _ x ↦ (K.M2.map_comp _ _ x).symm⟩
  have qU : U.QAll := hu
  have qE : E.QAll := hε
  have a0U := GlobalTheory.T.vertical_h0_bijective_h1_injective_universes.1 U qU
  have a1U := GlobalTheory.T.vertical_h1_surjective_universes.1 U qU
  have a2U := GlobalTheory.T.vertical_h2_injective_three_universe_pairs.1 U qU
  have a3U := GlobalTheory.T.vertical_h2_surjective_universes.1 U qU
  have a0E := GlobalTheory.T.vertical_h0_bijective_h1_injective_universes.2.2 E qE
  have a1E := GlobalTheory.T.vertical_h1_surjective_universes.2.2 E qE
  have a2E := GlobalTheory.T.vertical_h2_injective_three_universe_pairs.2.2 E qE
  have a3E := GlobalTheory.T.vertical_h2_surjective_universes.2.2 E qE
  have oU := GlobalTheory.T.joinedMapsAgreeCohomologyZeroOne_instances.1 _ _ _ jU
  have oW := GlobalTheory.T.joinedMapsAgreeCohomologyZeroOne_instances.1 _ _ _ jW
  have oE := GlobalTheory.T.joinedMapsAgreeCohomologyZeroOne_instances.2.2 _ _ _ jE
  have tU := GlobalTheory.T.joinedMapsAgreeCohomologyTwo_instances.1 _ _ _ jU
  have tW := GlobalTheory.T.joinedMapsAgreeCohomologyTwo_instances.1 _ _ _ jW
  have tE := GlobalTheory.T.joinedMapsAgreeCohomologyTwo_instances.2.2 _ _ _ jE
  refine ⟨bij_of_two _ W.h0 ((K.res S).resMap ℓ).h0 U.h0 E.h0 (fun x ↦ ?_) (fun y ↦ ?_) a0U.1 a0E.1,
    bij_of_two _ W.h1 ((K.res S).resMap ℓ).h1 U.h1 E.h1 (fun x ↦ ?_) (fun y ↦ ?_) ⟨a0U.2, a1U⟩ ⟨a0E.2, a1E⟩,
    bij_of_two _ W.h2 ((K.res S).resMap ℓ).h2 U.h2 E.h2 (fun x ↦ ?_) (fun y ↦ ?_) ⟨a2U, a3U⟩ ⟨a2E, a3E⟩⟩
  · rw [oU.1, ← oW.1, CxMap.cohomZero_pullback_comp]
  · rw [oE.1, CxMap.cohomZero_pullback_comp]
  · rw [oU.2, ← oW.2, CxMap.cohomOne_pullback_comp]
  · rw [oE.2, CxMap.cohomOne_pullback_comp]
  · rw [tU, ← tW, CxMap.cohomTwo_pullback_comp]
  · rw [tE, CxMap.cohomTwo_pullback_comp]
end GlobalTheory.CxCoh
