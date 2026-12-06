-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CompUnitary.compUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:06:21.099184+00:00
-- url     : https://prove2.me/submissions/18709126-1641-4512-b861-74240910b3bd

import Mathlib
import Definitions.hex_e9.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupEig
import Definitions.hex_ab.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoDefiniteUnitaryAdelicUnitaryGroup
import Definitions.hex_41.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAdaptedTriangularBounded
import Definitions.hex_3a.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactImageEqUniv
import Definitions.hex_3e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductOfLocalLevelsUnitaryIsOpenIsCompactIsLeve
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_c8.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FixedPlaceUnitaryLocalPointsEquivLocalUnitaryGro
import Definitions.hex_e1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceUnitaryLocalPointsEquivGL
import Definitions.hex_30.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DiscreteTopologyRationalPointsHermitianSpace
import Definitions.hex_4a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_InnerEqZeroOfNotUEquiv
import Definitions.hex_ca.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactUnitHolds
import Theorems.hex_d6.hex_79.Thm_GlobalTheory_CompanionTheory_CompUnitary_isUnitarisable_of_embedding
import Theorems.hex_e9.hex_9d.Thm_GlobalTheory_CompanionTheory_CompUnitary_setup
import Theorems.hex_a4.hex_21.Thm_GlobalTheory_CompanionTheory_CompUnitary_surjective_of_cLoc
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_b5.hex_6c.Thm_GlobalTheory_LGrp_isUnitarisable_iff
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_05.hex_d6.Thm_UpperTheory_MU_aut


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.AutomorphicL2Unitary
open scoped TensorProduct InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CompUnitary
namespace GlobalTheory.CompanionTheory.CompUnitary
theorem _root_.solution : PositivityTheory.Rg.BcB.F.Eig.CompUnit := by
  rintro E _ _ _ n π hπ w σ ⟨p, hp, hirr, f, hf0, hfm, hf⟩
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := setup (E := E) n
  have hs := surjective_of_cLoc n w p hp
  letI : MeasurableSpace (UA E n) := borel _
  haveI : BorelSpace (UA E n) := ⟨rfl⟩
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    obtain ⟨-, h1⟩ := (GlobalTheory.CuspRep.isIrreducible_iff _).1 hirr
    have hW : ∀ g v, v ∈ LinearMap.ker f → σ.ρ g v ∈ LinearMap.ker f := fun g v hv => by
      obtain ⟨x, rfl⟩ := hs g
      rw [LinearMap.mem_ker] at hv ⊢
      rw [hf, hv, map_zero]
    rcases h1 _ hW with h | h
    · exact h
    · exact absurd (LinearMap.ker_eq_top.1 h) hf0
  exact (GlobalTheory.LGrp.isUnitarisable_iff _).1 (isUnitarisable_of_embedding (ratU E n) t6 σ.ρ p hs (locU n w).subtype f hinj
    (fun v => (hπ.aut _ (hfm v)).cont) (fun v => (hπ.aut _ (hfm v)).left) (fun x v y => by rw [hf]; rfl))
end GlobalTheory.CompanionTheory.CompUnitary
