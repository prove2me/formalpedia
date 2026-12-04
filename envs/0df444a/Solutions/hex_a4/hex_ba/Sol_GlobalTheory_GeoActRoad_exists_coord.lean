-- Prove2me | solution 1 for GlobalTheory.GeoActRoad.exists_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T04:09:30.485593+00:00
-- url     : https://prove2.me/submissions/f5694d4b-719c-4162-90ad-de96d1a24818

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_LevelGroupLifts
import Definitions.hex_7c.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InjectiveOfIndep
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_ce.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetReducedBlockEqResidueDet
import Definitions.hex_ed.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelActionMemCuspFormsOfActionLaws
import Definitions.hex_68.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelActionCuspFormRepresentation
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelActionPreservesIntegralCuspForms
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedLatticeStabilizerIffBasisIntegral
import Definitions.hex_b8.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralAdelicCoordinatesLatticeMod
import Definitions.hex_9f.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelGroupMatrixIsomorphism
import Definitions.hex_3c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ActLevFullLevelGroupFramedPoints
import Definitions.hex_f8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankOneBaseWeightEqCmTheta
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_49.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PrincipalLevelEqHalfMarkingStabilizer
import Definitions.hex_9c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelAtEachIndex
import Definitions.hex_d5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceLatticeFractionalMultipleAgree
import Definitions.hex_76.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UpperLeftBlockEqSubmatrixOfRankEq
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_7d.hex_3c.Thm_GlobalTheory_GeoActCompare_resI_eq_zero_iff
import Theorems.hex_d3.hex_1b.Thm_GlobalTheory_GeoActCompare_resI_oToS
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.L2.Pj
  Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level)
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GeoActRoad
variable {D : D7} {V : HSp D}
variable {β : GL (Fin V.rank) (EAf D)} {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)}
namespace GlobalTheory.GeoActRoad
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ} {I : Ideal (𝓞 E)}
    (hI : I ≠ ⊥) {M : ℕ} (hM : (M : 𝓞 E) ∈ I) {La : Type} [AddCommGroup La] [Module (𝓞 E) La]
    (ρ : La →+ (Fin n → Formalism.L2.Herm.intAf F E)) (h1 : ∀ (b : 𝓞 E) a, ρ (b • a) = oToS F E b • ρ a)
    (h2 : ∀ s, ∃ a s', s = ρ a + M • s') (h3 : ∀ a, (∀ i, ρ a i ∈ idS F I) → a ∈ I • (⊤ : Submodule (𝓞 E) La)) :
    ∃ φ : (La ⧸ I • (⊤ : Submodule (𝓞 E) La)) ≃ₗ[𝓞 E] (Fin n → 𝓞 E ⧸ I),
      ∀ a i, φ (Submodule.Quotient.mk a) i = GlobalTheory.GeoActCompare.resI F I hI (ρ a i) := by
  let φ₀ : La →ₗ[𝓞 E] (Fin n → 𝓞 E ⧸ I) :=
    { toFun := fun a i => GlobalTheory.GeoActCompare.resI F I hI (ρ a i)
      map_add' := fun a b => funext fun i => by rw [map_add, Pi.add_apply, map_add]; rfl
      map_smul' := fun b a => funext fun i => by
        rw [h1, Pi.smul_apply, smul_eq_mul, map_mul, GlobalTheory.GeoActCompare.resI_oToS]
        exact (Algebra.smul_def _ _).symm }
  have hs : Function.Surjective φ₀ := fun t => by
    choose u hu using fun i => Ideal.Quotient.mk_surjective (t i)
    obtain ⟨a, s', e⟩ := h2 fun i => oToS F E (u i)
    refine ⟨a, funext fun i => ?_⟩
    have e1 := congrArg (GlobalTheory.GeoActCompare.resI F I hI) (congrFun e i)
    have e2 : ((M : ℕ) : 𝓞 E ⧸ I) = 0 := by rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem.2 hM]
    rw [GlobalTheory.GeoActCompare.resI_oToS, hu, Pi.add_apply, map_add, Pi.smul_apply, map_nsmul, nsmul_eq_mul, e2, zero_mul,
      add_zero] at e1
    exact e1.symm
  have hk : I • (⊤ : Submodule (𝓞 E) La) = LinearMap.ker φ₀ := by
    refine le_antisymm (Submodule.smul_le.2 fun b hb a _ => ?_) fun a ha => h3 a fun i => ?_
    · rw [LinearMap.mem_ker, map_smul]
      funext i
      rw [Pi.smul_apply, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.2 hb, zero_mul]
      rfl
    · exact (GlobalTheory.GeoActCompare.resI_eq_zero_iff _ hI _).1 (congrFun ha i)
  exact ⟨(Submodule.quotEquivOfEq _ _ hk).trans (φ₀.quotKerEquivOfSurjective hs), fun _ _ => rfl⟩
end GlobalTheory.GeoActRoad
