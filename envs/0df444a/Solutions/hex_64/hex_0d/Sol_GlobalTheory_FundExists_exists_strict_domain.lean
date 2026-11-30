-- Prove2me | solution 1 for GlobalTheory.FundExists.exists_strict_domain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:51:55.053369+00:00
-- url     : https://prove2.me/submissions/db4048ed-4c24-4df3-98e5-7cb711be723f

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_9d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitaryPointsDiscreteFundamentalDomain
import Definitions.hex_64.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMeasurableFundamentalDomain
import Definitions.hex_ac.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutomorphicInstanceExistsFundamentalDomain
import Theorems.hex_b5.hex_fc.Thm_GlobalTheory_MeasurableFundamentalDomain_exists_measurable_fundamental_domain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S
open scoped InnerProductSpace
open Topology Filter
open GlobalTheory GlobalTheory.FundExists
namespace GlobalTheory.FundExists
theorem _root_.solution {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    [OpensMeasurableSpace G] (Γ : Subgroup G) [Countable Γ]
    (hfin : ∀ C : Set G, IsCompact C → (C ∩ Γ).Finite) :
    ∃ D : Set G, MeasurableSet D ∧ (∀ y, ∃ γ ∈ Γ, γ * y ∈ D) ∧
      ∀ γ ∈ Γ, ∀ y ∈ D, γ * y ∈ D → γ = 1 := by
  first
  | exact @_root_.GlobalTheory.MeasurableFundamentalDomain.exists_measurable_fundamental_domain
  | exact _root_.GlobalTheory.MeasurableFundamentalDomain.exists_measurable_fundamental_domain
  | (apply _root_.GlobalTheory.MeasurableFundamentalDomain.exists_measurable_fundamental_domain <;> assumption)
  | (intros; apply _root_.GlobalTheory.MeasurableFundamentalDomain.exists_measurable_fundamental_domain <;> assumption)
  | (intros; apply @_root_.GlobalTheory.MeasurableFundamentalDomain.exists_measurable_fundamental_domain <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.MeasurableFundamentalDomain.exists_measurable_fundamental_domain ..)
end GlobalTheory.FundExists
