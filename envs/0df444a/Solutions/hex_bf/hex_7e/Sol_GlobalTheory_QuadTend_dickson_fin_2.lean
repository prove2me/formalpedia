-- Prove2me | solution 2 for GlobalTheory.QuadTend.dickson_fin
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T11:22:03.456347+00:00
-- url     : https://prove2.me/submissions/9cf947d9-4eb6-4e37-9823-af9d818de73b

import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_e7.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSublevelOfIntQuadraticGeOneStatement
import Definitions.hex_64.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeightOneValuationsControlSubgroupStatement
import Definitions.hex_3a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEvenCubicalValuesNotMemMaximalIdealPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.QuadTend
theorem _root_.solution {J : Type*} (n : ℕ) (f : J → Fin n → ℕ) :
    ∃ F : Finset J, ∀ i, ∃ j ∈ F, f j ≤ f i := by
  classical
  have hfin : {x | Minimal (· ∈ Set.range f) x}.Finite :=
    WellQuasiOrderedLE.finite_of_isAntichain (setOfPred_minimal_antichain _)
  have hpre : ∀ x : {x // x ∈ hfin.toFinset}, ∃ j, f j = x.1 := fun x =>
    ((hfin.mem_toFinset.1 x.2) : Minimal (· ∈ Set.range f) x.1).prop
  refine ⟨hfin.toFinset.attach.image (fun x => (hpre x).choose), fun i => ?_⟩
  obtain ⟨b, hb, hmin⟩ := (Set.isPWO_of_wellQuasiOrderedLE (Set.range f)).exists_le_minimal
    (Set.mem_range_self i)
  have hbm : b ∈ hfin.toFinset := hfin.mem_toFinset.2 hmin
  refine ⟨(hpre ⟨b, hbm⟩).choose, Finset.mem_image.2 ⟨⟨b, hbm⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
  rw [(hpre ⟨b, hbm⟩).choose_spec]; exact hb
