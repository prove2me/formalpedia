-- Prove2me | solution 1 for GlobalTheory.ChartBaseChange.ker_aug_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:31:49.526426+00:00
-- url     : https://prove2.me/submissions/614afabf-b1d7-4a42-b91c-8cb2975d1a73

import Mathlib
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_5c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniversalJetCoordinatesPullbackStatement
import Definitions.hex_eb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UniversalStatement
import Definitions.hex_b1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartFormalBiext
import Definitions.hex_9c.hex_b3.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_JetTruncNotInjective
import Definitions.hex_0f.hex_30.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBMapPf
import Definitions.hex_a0.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFormalGroupJetsChart
import Theorems.hex_6f.hex_96.Thm_GlobalTheory_JetTest_jetAug_mk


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
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open GlobalTheory.CharDepth TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ChartBaseChange
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
variable {V V' : Type} [CommRing V] [CommRing V']
namespace GlobalTheory.ChartBaseChange
theorem _root_.solution (κ : Type) (m : ℕ) : RingHom.ker (jetAug : Jet V κ m →ₐ[V] V) ^ (m + 1) = ⊥ := by
  have hle : RingHom.ker (jetAug : Jet V κ m →ₐ[V] V) ≤
      (orig V κ).map (Ideal.Quotient.mk (orig V κ ^ (m + 1))) := by
    intro w hw
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective w
    rw [RingHom.mem_ker, GlobalTheory.JetTest.jetAug_mk] at hw
    have h := sub_const_mem_orig p
    rw [hw, map_zero, sub_zero] at h
    exact Ideal.mem_map_of_mem _ h
  apply le_bot_iff.1
  refine (Ideal.pow_right_mono hle _).trans ?_
  rw [← Ideal.map_pow, Ideal.map_quotient_self]
end GlobalTheory.ChartBaseChange
