-- Prove2me | solution 1 for GlobalTheory.PowGerm.UnivJets.exists_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:24:10.392204+00:00
-- url     : https://prove2.me/submissions/ea652cb8-ce0a-4fbd-a305-a29976942aca

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_28.hex_20.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SaturationChartsHolds
import Definitions.hex_27.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SurjectiveOfKerLeMapSupSq
import Definitions.hex_eb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UniversalStatement
import Theorems.hex_ae.hex_49.Thm_GlobalTheory_PowGerm_UnivJets_ker_aug_le
import Theorems.hex_7e.hex_04.Thm_ReciprocityTheory_ChartRestriction_G_Chart_jetAug_zR
import Theorems.hex_6f.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_Chart_jetLift_zR
import Theorems.hex_7e.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_Chart_jet_ext
import Theorems.hex_ea.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_Chart_ker_jetAug_pow
import Theorems.hex_c2.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_Chart_zR_mem_ker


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PowGerm.UnivJets
variable {V : Type} [CommRing V]
open Chart (JetR zR jetAug_zR jet_ext jetLift jetLift_zR ker_jetAug_pow zR_mem_ker)
namespace GlobalTheory.PowGerm.UnivJets
theorem _root_.solution {κ : Type} [Fintype κ] (w : JetR V κ 1) (hw : Chart.jetAug V κ 1 w = 0) :
    ∃ c : κ → V, w = ∑ k, c k • zR 1 k := by
  have h1 : w ∈ Ideal.span (Set.range (zR (R := V) (κ := κ) 1)) :=
    ker_aug_le (fun j => Ideal.subset_span (Set.mem_range_self j)) (RingHom.mem_ker.2 hw)
  obtain ⟨q, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 h1
  refine ⟨fun k => Chart.jetAug V κ 1 (q k), Finset.sum_congr rfl fun k _ => ?_⟩
  have hq : q k - algebraMap V _ (Chart.jetAug V κ 1 (q k)) ∈ RingHom.ker (Chart.jetAug V κ 1) := by
    rw [RingHom.mem_ker, map_sub, AlgHom.commutes]
    simp
  have := Ideal.mul_mem_mul hq (zR_mem_ker (R := V) 1 k)
  rw [← pow_two, show (2 : ℕ) = 1 + 1 from rfl, ker_jetAug_pow, Ideal.mem_bot, sub_mul, sub_eq_zero] at this
  rw [this, Algebra.smul_def]
end GlobalTheory.PowGerm.UnivJets
