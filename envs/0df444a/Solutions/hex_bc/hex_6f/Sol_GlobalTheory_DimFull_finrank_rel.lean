-- Prove2me | solution 1 for GlobalTheory.DimFull.finrank_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:18:35.985036+00:00
-- url     : https://prove2.me/submissions/1cd0c84f-63e9-44fe-85c1-d09f542f898b

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_13.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SignAtBasePlaceEqEmbedding
import Definitions.hex_5d.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMapMemMult
import Definitions.hex_21.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodPartFullEqKilled
import Definitions.hex_ee.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryMatchingLatticesMatchesSphericalOpsStatement
import Definitions.hex_15.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLabelThetaLiftSpaceIffDualStatement
import Definitions.hex_3f.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftLevelsGoodPrimesPropertiesStatement
import Definitions.hex_2a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelOperatorsAtPrimeOffLevelDatumStatement
import Definitions.hex_58.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSphericalOperatorsRowsNormalEigenspacesStatement
import Definitions.hex_55.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalOperatorsFormsOnRankSpaceNormalStatement
import Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankWEigenpartEqRowsFullHecke
import Theorems.hex_71.hex_17.Thm_GlobalTheory_DimFull_hecke_Y
import Theorems.hex_8b.hex_19.Thm_GlobalTheory_DimFull_good_of_hecke
import Theorems.hex_71.hex_31.Thm_GlobalTheory_DimFull_count
import Theorems.hex_f2.hex_e7.Thm_P2M_GlobalTheory_DimFull_star_levChi__d584fc286304
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_f3.hex_e8.Thm_Formalism_IndefR_Mult_dualPar_dualPar
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_29.hex_28.Thm_GlobalTheory_ConjDS_exists_conjModel
import Theorems.hex_d6.hex_56.Thm_GlobalTheory_ConjFull_conj_rank_full
import Theorems.hex_7e.hex_1d.Thm_GlobalTheory_CuspMult_CutFull_mem_partFull_iff
import Theorems.hex_24.hex_e5.Thm_GlobalTheory_PartDims_exists_conjModel
import Theorems.hex_2c.hex_27.Thm_GlobalTheory_PartDims_finrank_comap
import Theorems.hex_f0.hex_3f.Thm_GlobalTheory_PartDims_gaL_star
import Theorems.hex_de.hex_aa.Thm_GlobalTheory_PartDims_goodPart_le_flag
import Theorems.hex_41.hex_c6.Thm_GlobalTheory_PartDims_mem_levi_flag_of_mem_parabolic
import Theorems.hex_62.hex_19.Thm_GlobalTheory_PartDims_sign_at_base_place_eq_embedding
import Theorems.hex_0b.hex_38.Thm_GlobalTheory_T_star_idemOf_coeff_eq_self
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram)
open GlobalTheory GlobalTheory.DimFull
open GlobalTheory.CuspMult GlobalTheory.PartDims
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
namespace GlobalTheory.DimFull
theorem _root_.solution {s : ℕ} (hs : A.fam.Ok s) (hC : Core R F) (hX : GoodStable A.X) (hD : CuspDecomp D) (hM : MultEq R) {SF} (hSF : IsSF R SF)
    (P : Subgroup G) (ψ : P →* D.what₂.LLˣ) (i : Fin D.R.m) (c : Pl D.host.E → List ℤ → ℂ)
    (hrel : ∀ Q, Good R A.μ0 Q → ∀ d, IsLab (Yc D 0) Q d → star (c Q (dualLab d)) = c Q d) :
    Module.finrank ℂ (Wcc R SF i c ⊓ (R.Wat i (sg0 D A) (levPOf R.eG (sg0 D A) P ψ⁻¹)).comap (R.HW i _).e : Submodule ℂ _) =
      Module.finrank ℂ (EEc R SF c ⊓ (R.EEat (levPOf R.eG D.what₂.embLL P ψ)).comap R.HE.e : Submodule ℂ _) := by
  have hl : levPOf R.eG (sg0 D A) P ψ⁻¹ = levPOf R.eG D.what₂.embLL P ψ⁻¹ := by rw [sign_at_base_place_eq_embedding R]
  rw [hl]
  have hW : R.Wat i (sg0 D A) (levPOf R.eG D.what₂.embLL P ψ⁻¹) ≤ R.Wat i (sg0 D A) R.triv :=
    goodPart_le_flag (L := R.datWp i R.triv) R.θ _ rfl rfl _ _
  have hE : R.EEat (levPOf R.eG D.what₂.embLL P ψ) ≤ R.EEat R.triv := goodPart_le_flag (L := R.dat0 R.triv) R.θ _ rfl rfl _ _
  have eW : (Wcc R SF i c ⊓ (R.Wat i (sg0 D A) (levPOf R.eG D.what₂.embLL P ψ⁻¹)).comap (R.HW i _).e : Submodule ℂ _) =
      (R.Wat i (sg0 D A) (levPOf R.eG D.what₂.embLL P ψ⁻¹) ⊓
        partFull R.θ (R.MW i (sg0 D A)) (levS _ (R.βW i) (R.datWp i R.triv)) (levChi _ (R.βW i) (R.datWp i R.triv)) SF c).comap (R.HW i _).e := by
    ext x
    exact ⟨fun hx => ⟨hx.2, hx.1.2⟩, fun hx => ⟨⟨hW hx.1, hx.2⟩, hx.1⟩⟩
  have eE : (EEc R SF c ⊓ (R.EEat (levPOf R.eG D.what₂.embLL P ψ)).comap R.HE.e : Submodule ℂ _) =
      (R.EEat (levPOf R.eG D.what₂.embLL P ψ) ⊓
        partFull R.θ (R.MY 0) (levS _ (R.βY 0) (R.dat0 R.triv)) (levChi _ (R.βY 0) (R.dat0 R.triv)) SF
          (fun Q d => c Q (dualLab d))).comap R.HE.e := by
    ext x
    exact ⟨fun hx => ⟨hx.2, hx.1⟩, fun hx => ⟨hx.2, hx.1⟩⟩
  rw [eW, eE]
  obtain ⟨M₀, cc, hcc⟩ := exists_conjModel (S' := parA (Ptw D) 0)
    (fun τ => by rw [Nat.zero_min]; exact (dualPar_dualPar _).symm) (R.MY 0)
  have hχ0 : ∀ k ∈ levS _ (R.βY 0) (R.dat0 R.triv), levChi _ (R.βY 0) (R.dat0 R.triv) k = star (levChi _ (R.βY 0) (R.dat0 R.triv) k) := by
    intro k hk
    have h1 : levChi _ (R.βY 0) (R.dat0 R.triv) k = 1 := (mem_levi_flag_of_mem_parabolic (L := R.dat0 R.triv) rfl rfl R.triv hk).2.2
    rw [h1, star_one]
  have hr := GlobalTheory.ConjFull.conj_rank_full R.θ (R.MY 0) M₀ cc hcc (levS _ (R.βY 0) (R.dat0 (levPOf R.eG D.what₂.embLL P ψ)))
    (levS _ (R.βY 0) (R.dat0 R.triv)) (levChi _ (R.βY 0) (R.dat0 (levPOf R.eG D.what₂.embLL P ψ)))
    (levChi _ (R.βY 0) (R.dat0 (levPOf R.eG D.what₂.embLL P ψ⁻¹))) (levChi _ (R.βY 0) (R.dat0 R.triv)) R.e0 R.e0 SF
    (fun Q d => c Q (dualLab d)) (fun k hk => star_levChi' P ψ hk) hχ0
    (gaL_star (L := R.dat0 R.triv) R.eG _ rfl rfl (GlobalTheory.T.star_idemOf_coeff_eq_self D.what₂.embLL A.X hs.irr hX))
  have hU : partFull R.θ M₀ (levS _ (R.βY 0) (R.dat0 R.triv)) (levChi _ (R.βY 0) (R.dat0 R.triv)) SF
        (fun Q d => star (c Q (dualLab d))) =
      partFull R.θ M₀ (levS _ (R.βY 0) (R.dat0 R.triv)) (levChi _ (R.βY 0) (R.dat0 R.triv)) SF c := by
    have key : ∀ Q d B, Hecke₂ (Yc D 0) (levS _ (R.βY 0) (R.dat0 R.triv)) (levChi _ (R.βY 0) (R.dat0 R.triv)) SF Q d B →
        star (c Q (dualLab d)) = c Q d := fun Q d B hB =>
      hrel Q (good_of_hecke hC hSF hB) d ⟨B, (hecke_Y hC hSF (good_of_hecke hC hSF hB) d B).1 hB⟩
    ext U
    rw [GlobalTheory.CuspMult.CutFull.mem_partFull_iff, GlobalTheory.CuspMult.CutFull.mem_partFull_iff]
    refine and_congr_right fun _ => ⟨fun hh Q d B hB v x => ?_, fun hh Q d B hB v x => ?_⟩
    · rw [← key Q d B hB]
      exact hh Q d B hB v x
    · rw [key Q d B hB]
      exact hh Q d B hB v x
  rw [hU] at hr
  have hr' : Module.rank ℂ (R.EEat (levPOf R.eG D.what₂.embLL P ψ) ⊓
        partFull R.θ (R.MY 0) (levS _ (R.βY 0) (R.dat0 R.triv)) (levChi _ (R.βY 0) (R.dat0 R.triv)) SF
          (fun Q d => c Q (dualLab d)) : Submodule ℂ (MMap (R.MY 0))) =
      Module.rank ℂ (goodPart R.θ M₀ (levS _ (R.βY 0) (R.dat0 (levPOf R.eG D.what₂.embLL P ψ⁻¹)))
        (levChi _ (R.βY 0) (R.dat0 (levPOf R.eG D.what₂.embLL P ψ⁻¹))) R.e0 ⊓
        partFull R.θ M₀ (levS _ (R.βY 0) (R.dat0 R.triv)) (levChi _ (R.βY 0) (R.dat0 R.triv)) SF c : Submodule ℂ (MMap M₀)) := hr
  have fE := (finrank_comap hC.models.HE (U := R.EEat (levPOf R.eG D.what₂.embLL P ψ) ⊓
    partFull R.θ (R.MY 0) (levS _ (R.βY 0) (R.dat0 R.triv)) (levChi _ (R.βY 0) (R.dat0 R.triv)) SF
      (fun Q d => c Q (dualLab d))) (inf_le_left.trans hE))
  have fW := (finrank_comap (hC.models.HW i (sg0 D A)) (U := R.Wat i (sg0 D A) (levPOf R.eG D.what₂.embLL P ψ⁻¹) ⊓
    partFull R.θ (R.MW i (sg0 D A)) (levS _ (R.βW i) (R.datWp i R.triv)) (levChi _ (R.βW i) (R.datWp i R.triv)) SF c)
    (inf_le_left.trans (hW.trans inf_le_left)))
  rw [fW.1, fE.1]
  have f1 := Module.rank_lt_aleph0_iff.1 (lt_of_eq_of_lt hr'.symm (Module.rank_lt_aleph0_iff.2 fE.2))
  rw [← count hC hD hM i M₀ _ hSF c f1 fW.2]
  exact congrArg Cardinal.toNat hr'.symm
end GlobalTheory.DimFull
