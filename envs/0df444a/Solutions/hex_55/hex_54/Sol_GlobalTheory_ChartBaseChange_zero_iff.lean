-- Prove2me | solution 1 for GlobalTheory.ChartBaseChange.zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:53:21.949206+00:00
-- url     : https://prove2.me/submissions/bbbf448f-a252-4c97-b5cf-dca1ff4870d2

import Mathlib
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_5c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniversalJetCoordinatesPullbackStatement
import Definitions.hex_eb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UniversalStatement
import Definitions.hex_b1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartFormalBiext
import Definitions.hex_9c.hex_b3.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_JetTruncNotInjective
import Definitions.hex_0f.hex_30.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBMapPf
import Definitions.hex_a0.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFormalGroupJetsChart
import Theorems.hex_c5.hex_3e.Thm_GlobalTheory_ChartBaseChange_jet_algHom_ext
import Theorems.hex_ca.hex_26.Thm_GlobalTheory_ChartBaseChange_aug_X
import Theorems.hex_11.hex_d4.Thm_GlobalTheory_ChartBaseChange_jetZero_eq
import Theorems.hex_b6.hex_74.Thm_GlobalTheory_ChartBaseChange_aug_jetZero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
theorem _root_.solution {κ κ' : Type} {m : ℕ} (ψ : Jet V κ m →ₐ[V] Jet V κ' m) :
    (∀ j, jetZeroR V κ' m (ψ (zR m j)) = 0) ↔ (jetAug : Jet V κ' m →ₐ[V] V).comp ψ = jetAug := by
  constructor
  · intro h
    apply jet_algHom_ext
    intro i
    rw [aug_X, AlgHom.comp_apply, ← aug_jetZero, AlgHom.comp_apply]
    exact (congrArg (jetAug : Jet V κ' 0 →ₐ[V] V) (h i)).trans (map_zero _)
  · intro h j
    have h1 := AlgHom.congr_fun h (Ideal.Quotient.mk _ (MvPolynomial.X j))
    rw [aug_X, AlgHom.comp_apply] at h1
    have h2 := AlgHom.congr_fun (jetZero_eq (V := V) κ' m) (ψ (Ideal.Quotient.mk _ (MvPolynomial.X j)))
    rw [AlgHom.comp_apply, h1, map_zero] at h2
    exact h2
end GlobalTheory.ChartBaseChange
