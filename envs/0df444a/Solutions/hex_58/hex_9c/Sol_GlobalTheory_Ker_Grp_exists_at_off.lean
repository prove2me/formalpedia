-- Prove2me | solution 1 for GlobalTheory.Ker.Grp.exists_at_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:23:07.593865+00:00
-- url     : https://prove2.me/submissions/3f3912f8-963d-425c-b726-5a8e90593a87

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_c5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_OneSubSmulPeirceCut
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalUnitaryGroupStructure
import Theorems.hex_d0.hex_7f.Thm_GlobalTheory_Ker_Grp_cutM_mul
import Theorems.hex_38.hex_07.Thm_GlobalTheory_Ker_Grp_cutM_kill
import Theorems.hex_cc.hex_26.Thm_GlobalTheory_Ker_Grp_mt_mul
import Theorems.hex_10.hex_f9.Thm_GlobalTheory_Ker_Grp_mt_inj
import Theorems.hex_9e.hex_11.Thm_GlobalTheory_Ker_Grp_exists_cut
import Theorems.hex_de.hex_4a.Thm_GlobalTheory_Ker_Grp_af_ext
import Theorems.hex_17.hex_86.Thm_GlobalTheory_Ker_Grp_exists_indicator
import Theorems.hex_76.hex_1f.Thm_GlobalTheory_Ker_Grp_pair_mul
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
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
theorem _root_.solution (V : HSp D) (I : Ideal (𝓞 D.host.F)) (f : GA D V) (hf : f ∈ GfC V) :
    ∃ f₁ ∈ GfC V, ∃ f₂ ∈ GfC V, f = f₁ * f₂ ∧ f₁ * f₂ = f₂ * f₁ ∧ TrivAt V I f₁ ∧ TrivOff V I f₂ := by
  obtain ⟨α, h1, h0⟩ := exists_indicator (F := D.host.F) fun v => I ≤ v.asIdeal
  have hα : α * α = α := af_ext fun v => by
    rw [map_mul]
    by_cases hv : I ≤ v.asIdeal
    · rw [h1 v hv, mul_one]
    · rw [h0 v hv, mul_zero]
  set ε := pairA D.host.F 0 α with hεd
  have hε : ε * ε = ε := by rw [hεd, pair_mul, hα]
  have hε' : (1 - ε) * (1 - ε) = 1 - ε := by linear_combination hε
  obtain ⟨he₁, f₁, hf₁, m₁⟩ := exists_cut V _ hε' f hf
  obtain ⟨he₂, f₂, hf₂, m₂⟩ := exists_cut V _ hε f hf
  have e1 : f = f₁ * f₂ := mt_inj V (by
    rw [mt_mul, m₁, m₂, cutM_mul _ _ _ _ (by rw [← RingHom.map_add, sub_add_cancel, RingHom.map_one])])
  have e2 : f = f₂ * f₁ := mt_inj V (by
    rw [mt_mul, m₁, m₂, cutM_mul _ _ _ _ (by rw [← RingHom.map_add, add_sub_cancel, RingHom.map_one])])
  refine ⟨f₁, hf₁, f₂, hf₂, e1, e1.symm.trans e2, ?_, ?_⟩
  · rintro v hv δ ⟨β, rfl, b1, b0⟩ i j
    have : β * α = β := af_ext fun w => by
      rw [map_mul]
      by_cases hw : w = v
      · subst hw; rw [h1 w hv, mul_one]
      · rw [b0 w hw, zero_mul]
    rw [m₁]
    exact cutM_kill _ _ _ he₁ (by rw [mul_sub, hεd, pair_mul, this, mul_one, sub_self]) _ i j
  · rintro v hv δ ⟨β, rfl, b1, b0⟩ i j
    have : β * α = 0 := af_ext fun w => by
      rw [map_mul, map_zero]
      by_cases hw : w = v
      · subst hw; rw [h0 w hv, mul_zero]
      · rw [b0 w hw, zero_mul]
    rw [m₂]
    exact cutM_kill _ _ _ he₂ (by rw [hεd, pair_mul, this]; rfl) _ i j
end GlobalTheory.Ker.Grp
