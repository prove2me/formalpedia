-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Iwa.at_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T01:31:46.612485+00:00
-- url     : https://prove2.me/submissions/c1ec6730-0e07-4907-b6ab-705f23efcfbc

import Definitions.hex_b0.hex_8d.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_MemLineStab
import Definitions.hex_2f.hex_09.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_ExistsSelfDual
import Definitions.hex_9f.hex_14.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasMain
import Definitions.hex_bc.hex_7f.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Inertof
import Definitions.hex_42.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddConjEqOneOfFormallyUnramified
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0c.hex_83.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_MemLatWIff
import Theorems.hex_e2.hex_d1.Thm_PositivityTheory_ThKG_Loc_Iwa_compFin_smul
import Theorems.hex_39.hex_78.Thm_PositivityTheory_ThKG_Loc_Iwa_compInf_smul
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_38.hex_0a.Thm_GlobalTheory_AdelicU_Supp_adTens_ext
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_05.hex_56.Thm_GlobalTheory_SecRingIso_FnCorresp_one
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Iwa
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels PositivityTheory.ThK PositivityTheory.ThKH.Iwas
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {v : Pl F}
namespace PositivityTheory.ThKG.Loc.Iwa
theorem _root_.solution {J : Matrix (Fin n) (Fin n) E} (z : GLoc σ J v) : At (evFin F v) ((matHom _ σ J (emb σ J v z)).1 - 1) := by
  intro a ha
  ext i j
  have one : ∀ {S : Type} [CommRing S] (f : AE F E →+* S), f ((1 : Matrix (Fin n) (Fin n) (AE F E)) i j) =
      (1 : Matrix (Fin n) (Fin n) S) i j := fun f => congrFun (congrFun (Matrix.map_one f (map_zero _) (map_one _)) i) j
  change a • ((matHom _ σ J (emb σ J v z)).1 i j - (1 : Matrix (Fin n) (Fin n) (AE F E)) i j) = 0
  refine Supp.adTens_ext (fun w => ?_) fun u => ?_
  · have := congrArg (fun x => (matHom _ σ J x).1 i j) (projArch_emb σ J w v z)
    rw [compInf_smul, map_sub, one, map_zero]
    exact smul_eq_zero_of_right _ (sub_eq_zero.2 this)
  · rw [compFin_smul, map_zero]
    by_cases h : u = v
    · subst h; rw [ha, zero_smul]
    · have := congrArg (fun x => (matHom _ σ J x).1 i j) (proj_emb_ne σ J h z)
      rw [map_sub, one]
      exact smul_eq_zero_of_right _ (sub_eq_zero.2 this)
end PositivityTheory.ThKG.Loc.Iwa
