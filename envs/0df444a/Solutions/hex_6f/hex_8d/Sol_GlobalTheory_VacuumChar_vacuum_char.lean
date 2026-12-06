-- Prove2me | solution 1 for GlobalTheory.VacuumChar.vacuum_char
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:15:06.643394+00:00
-- url     : https://prove2.me/submissions/5c2ecc8b-1af0-429f-bec3-fcab71d6c2ab

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ApplyAddInfRat
import Definitions.hex_6c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MapFinNeg
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_b4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_75.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddNsmulResidueAssoc
import Definitions.hex_4d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsNormaliseMeanSquareOfCocompact
import Definitions.hex_40.hex_28.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_DifferentiableOfChar
import Definitions.hex_5a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EventuallyFinEqOne
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_fe.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeFinitelyGeneratedStatement
import Definitions.hex_c8.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeMultipleMemOpenLevelStatement
import Definitions.hex_d0.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanHeisenbergTranslatesOfVacuumStatement
import Definitions.hex_53.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisAdaptedToCartanInvolutionStatement
import Definitions.hex_49.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryPQContinuousCharacterEqDetPowProdStatement
import Definitions.hex_37.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactActsOnRealVacuaByDetPowers
import Theorems.hex_9e.hex_36.Thm_GlobalTheory_PlaceModel_isSelfDualC_latFrame
import Theorems.hex_cc.hex_66.Thm_GlobalTheory_SplitScalar_heisO_smul
import Theorems.hex_0f.hex_9d.Thm_GlobalTheory_SplitScalar_latO_fin
import Theorems.hex_0c.hex_dd.Thm_GlobalTheory_VacUnique_vacUniqueO
import Theorems.hex_73.hex_55.Thm_GlobalTheory_VacuumChar_actO_fin
import Theorems.hex_8c.hex_51.Thm_GlobalTheory_VacuumChar_inK_one
import Theorems.hex_b3.hex_50.Thm_GlobalTheory_VacuumChar_mem_span
import Theorems.hex_49.hex_a9.Thm_GlobalTheory_VacuumChar_real_char
import Theorems.hex_27.hex_3b.Thm_GlobalTheory_VacuumChar_vac_ne_zero
import Theorems.hex_8e.hex_8c.Thm_GlobalTheory_VacuumO_vacExists
import Theorems.hex_71.hex_1b.Thm_GlobalTheory_WeilVacMove_isVacO_om
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.VacuumChar
variable {D : D7}
variable {S T : HSp D}
variable {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
variable {sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ} {sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ}
  {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
theorem solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle) (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)), IsWeilDatumO ψ S T χS χT om → IsInfFam θ → S.SigOK → T.SigOK → ∀ (sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) (sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ), (∀ τ, IsCartanInv (gramAt D S τ) (sS τ)) → (∀ τ, IsCartanInv (gramAt D T τ) (sT τ)) → ∃ x₁ x₂ y₁ y₂ : D.what₂.Tau → ℤ, (∀ f, IsThetaFunO ψ S T f → (∀ τ, IsFockVacAt (heisO ψ S T) θ τ (cplxO (sS τ) (sT τ)) f) → ∀ g ∈ GinfC S, ∀ h ∈ GinfC T, (∀ τ, sS τ * compAt θ τ (mt S g) = compAt θ τ (mt S g) * sS τ) → (∀ τ, sT τ * compAt θ τ (mt T h) = compAt θ τ (mt T h) * sT τ) → om (g, h) f = (∏ τ, ((1 / 2 : ℂ) • (1 + sT τ) * compAt θ τ (mt T h) + (1 / 2 : ℂ) • (1 - sT τ)).det ^ x₁ τ * ((1 / 2 : ℂ) • (1 - sT τ) * compAt θ τ (mt T h) + (1 / 2 : ℂ) • (1 + sT τ)).det ^ x₂ τ * ((1 / 2 : ℂ) • (1 + sS τ) * compAt θ τ (mt S g) + (1 / 2 : ℂ) • (1 - sS τ)).det ^ y₁ τ * ((1 / 2 : ℂ) • (1 - sS τ) * compAt θ τ (mt S g) + (1 / 2 : ℂ) • (1 + sS τ)).det ^ y₂ τ) • f) := by
  intro D ψ θ S T χS χT om hW hθ kS kT sS sT hS hT
  have dS := GlobalTheory.PlaceModel.isSelfDualC_latFrame S
  have dT := GlobalTheory.PlaceModel.isSelfDualC_latFrame T
  obtain ⟨f₀, h₀⟩ := GlobalTheory.VacuumO.vacExists D ψ θ hW.std hθ S T sS sT kS kT hS hT _ _ dS dT
  obtain ⟨w, hw⟩ : ∃ w, f₀ w ≠ 0 := Function.ne_iff.1 (vac_ne_zero h₀)
  let c : GA D S × GA D T → ℂ := fun p => om p f₀ w / f₀ w
  have cc : Continuous c := (hW.om_cont f₀ h₀.2.theta w).div_const _
  have hc : ∀ g h, InK θ S sS g → InK θ T sT h → ‖c (g, h)‖ = 1 ∧ om (g, h) f₀ = c (g, h) • f₀ := by
    intro g h hg hh
    have h1 := GlobalTheory.WeilVacMove.isVacO_om D ψ θ S T χS χT om hW hθ sS sS sT sT _ _ _ _ g h hg.2 hh.2
      (fun u => ⟨fun hu => ⟨u, hu, (actO_fin hg.1 hh.1 (GlobalTheory.SplitScalar.latO_fin hu)).symm⟩,
        fun ⟨u₀, hu, e⟩ => by rwa [e, actO_fin hg.1 hh.1 (GlobalTheory.SplitScalar.latO_fin hu)]⟩) f₀ h₀
    obtain ⟨u, hu, e⟩ := GlobalTheory.VacUnique.vacUniqueO D ψ θ hW.std hθ S T sS sT kS kT hS hT _ _ dS dT f₀ _ h₀ h1
    have : c (g, h) = u := by
      show om (g, h) f₀ w / f₀ w = u
      rw [e, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hw]
    rw [this]
    exact ⟨hu, e⟩
  have hm : ∀ g h g' h', InK θ S sS g → InK θ T sT h → InK θ S sS g' → InK θ T sT h' →
      c (g * g', h * h') = c (g, h) * c (g', h') := by
    intro g h g' h' a b a' b'
    have e : om (g * g', h * h') f₀ = (c (g, h) * c (g', h')) • f₀ := by
      rw [← Prod.mk_mul_mk, map_mul, Module.End.mul_apply, (hc _ _ a' b').2, map_smul, (hc _ _ a b).2, smul_smul,
        mul_comm]
    show om (g * g', h * h') f₀ w / f₀ w = _
    rw [e, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hw]
  have oS := inK_one θ S sS
  have oT := inK_one θ T sT
  obtain ⟨x₁, x₂, hx⟩ := real_char hθ T sT hT (fun h => c (1, h))
    (fun h h' a a' => by rw [← hm 1 h 1 h' oS a oS a', mul_one]) (fun h a => (hc 1 h oS a).1)
    (cc.comp (Continuous.prodMk_right 1)).continuousOn
  obtain ⟨y₁, y₂, hy⟩ := real_char hθ S sS hS (fun g => c (g, 1))
    (fun g g' a a' => by rw [← hm g 1 g' 1 a oT a' oT, mul_one]) (fun g a => (hc g 1 a oT).1)
    (cc.comp (Continuous.prodMk_left 1)).continuousOn
  refine ⟨x₁, x₂, y₁, y₂, fun f hf hv g hg h hh cS cT => ?_⟩
  have e1 : om (g, h) f = c (g, h) • f := by
    have hs := mem_span kS kT hS hT dS dT h₀ (f := f) ⟨hf, hv⟩
    clear hf hv
    induction hs using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨x, rfl⟩ := hx
      show om (g, h) (heisO ψ S T x f₀) = c (g, h) • heisO ψ S T x f₀
      rw [hW.om_heis g h _ _ h₀.2.theta, actO_fin hg hh x.2, (hc g h ⟨hg, cS⟩ ⟨hh, cT⟩).2,
        GlobalTheory.SplitScalar.heisO_smul]
    | zero => rw [map_zero, smul_zero]
    | add a b _ _ ha hb => rw [map_add, ha, hb, smul_add]
    | smul r a _ ha => rw [map_smul, ha, smul_comm]
  have e2 := hm 1 h g 1 oS ⟨hh, cT⟩ ⟨hg, cS⟩ oT
  rw [one_mul, mul_one] at e2
  rw [e1, e2, hx h ⟨hh, cT⟩, hy g ⟨hg, cS⟩, ← Finset.prod_mul_distrib]
  simp only [mul_assoc]
