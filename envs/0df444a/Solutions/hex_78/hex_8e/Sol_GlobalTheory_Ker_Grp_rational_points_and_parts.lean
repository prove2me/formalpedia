-- Prove2me | solution 1 for GlobalTheory.Ker.Grp.rational_points_and_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:02:15.686331+00:00
-- url     : https://prove2.me/submissions/68aae6c1-5e08-4980-b4b5-4a23be37f9ed

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_c5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_OneSubSmulPeirceCut
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalUnitaryGroupStructure
import Theorems.hex_cc.hex_26.Thm_GlobalTheory_Ker_Grp_mt_mul
import Theorems.hex_10.hex_f9.Thm_GlobalTheory_Ker_Grp_mt_inj
import Theorems.hex_94.hex_31.Thm_GlobalTheory_Ker_Grp_cM_mul
import Theorems.hex_a4.hex_86.Thm_GlobalTheory_Ker_Grp_map_incA_inj
import Theorems.hex_ec.hex_88.Thm_GlobalTheory_Ker_Grp_rat_spec
import Theorems.hex_ba.hex_39.Thm_GlobalTheory_Ker_Grp_exists_equiv
import Theorems.hex_c9.hex_c2.Thm_GlobalTheory_Ker_Grp_isUn_iff
import Theorems.hex_20.hex_d0.Thm_GlobalTheory_Ker_Grp_exists_equiv_std
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_Ker_Grp_countable_GQ
import Theorems.hex_95.hex_a2.Thm_GlobalTheory_Ker_Grp_fmtC_eq
import Theorems.hex_58.hex_9c.Thm_GlobalTheory_Ker_Grp_exists_at_off
import Theorems.hex_4c.hex_bf.Thm_Formalism_L2_Pj_FJ_cM_mul
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_5a.hex_a6.Thm_GlobalTheory_UnitarySplit_real_finite_split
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.Grp
variable {D : D7}
namespace GlobalTheory.Ker.Grp
theorem _root_.solution : ∀ (D : D7) (S T : HSp D) (C : Ctx S T), (∃ e : {ga : GL (Fin T.rank) D.host.E // IsUn C.X ga} ≃ GQ T, ∀ ga, IsRatOf T ga.1 (e ga).1) ∧ (∀ (γ γ' : GA D T) ga ga', IsRatOf T ga γ → IsRatOf T ga' γ' → IsRatOf T (ga * ga') (γ * γ') ∧ IsRatOf T ga⁻¹ γ⁻¹ ∧ γ ∈ GQ T ∧ IsUn C.X ga ∧ (γ = γ' ↔ ga = ga')) ∧ (∃ e : {h : Matrix (Fin S.rank) (Fin S.rank) D.host.E // ccT h * h = 1} ≃ GQ S, ∀ h, cM (mt S (e h).1) = h.1.map (incA D)) ∧ ∀ V : HSp D, Countable (GQ V) ∧ (∀ g g' : GA D V, mt V (g * g') = mt V g * mt V g' ∧ fmt V (g * g') = fmt V g * fmt V g' ∧ fmtC V (g * g') = fmtC V g * fmtC V g' ∧ (mt V g = mt V g' → g = g')) ∧ (∀ g : GA D V, ∃ a ∈ GinfC V, ∃ f ∈ GfC V, g = a * f) ∧ (∀ a ∈ GinfC V, fmt V a = 1 ∧ fmtC V a = 1 ∧ ∀ f ∈ GfC V, a * f = f * a) ∧ ∀ (I : Ideal (𝓞 D.host.F)), I ≠ ⊥ → ∀ f ∈ GfC V, ∃ f₁ ∈ GfC V, ∃ f₂ ∈ GfC V, f = f₁ * f₂ ∧ f₁ * f₂ = f₂ * f₁ ∧ TrivAt V I f₁ ∧ TrivOff V I f₂ := by
  intro D S T C
  refine ⟨?_, fun γ γ' ga ga' h h' => ⟨?_, ?_, (rat_spec T h).2, (isUn_iff C ga).2 (rat_spec T h).1, ?_⟩,
    exists_equiv_std S C.m.gS, fun V => ⟨countable_GQ V, fun g g' => ⟨rfl, ?_, ?_, mt_inj V⟩,
      (GlobalTheory.UnitarySplit.real_finite_split D V).1, fun a ha => ?_, fun I _ f hf => exists_at_off V I f hf⟩⟩
  · obtain ⟨e, he⟩ := exists_equiv T
    exact ⟨(Equiv.subtypeEquivRight (isUn_iff C)).trans e, fun ga => he ⟨ga.1, (isUn_iff C _).1 ga.2⟩⟩
  · unfold IsRatOf at *
    rw [mt_mul, h, h', Units.val_mul, Matrix.map_mul]
  · have h1 : matHom T γ = Formalism.UG.bc (incA D) ga := Units.ext h
    have h2 : matHom T γ⁻¹ = Formalism.UG.bc (incA D) ga⁻¹ := by rw [map_inv, map_inv, h1]
    exact congrArg Units.val h2
  · unfold IsRatOf at *
    constructor
    · rintro rfl
      exact Units.ext (map_incA_inj (h.symm.trans h'))
    · rintro rfl
      exact mt_inj T (h.trans h'.symm)
  · unfold fmt
    rw [mt_mul, Matrix.map_mul]
  · unfold fmtC
    rw [mt_mul, cM_mul, Matrix.map_mul]
  · have h1 : fmt V a = 1 := congrArg Units.val ha
    refine ⟨h1, ?_, (GlobalTheory.UnitarySplit.real_finite_split D V).2.1 a ha⟩
    rw [fmtC_eq, h1, Matrix.map_one _ (map_zero _) (map_one _)]
end GlobalTheory.Ker.Grp
