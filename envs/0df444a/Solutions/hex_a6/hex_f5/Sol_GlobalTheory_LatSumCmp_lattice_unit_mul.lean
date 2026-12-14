-- Prove2me | solution 1 for GlobalTheory.LatSumCmp.lattice_unit_mul
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T08:36:16.767766+00:00
-- url     : https://prove2.me/submissions/a8314522-fdf5-4c9b-b42f-b9b8116c760f

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_0f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolydiscCmUniformization
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
  IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (IsClassZetaVals)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (IsDefSum polydisc defCoord cWt)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LatSumCmp
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]

theorem solution (c : Ideal (OF E)) (y : (Af E)ˣ) (u : (OF E)ˣ) (x : E) (hx : x ∈ lattice c y) :
    algebraMap (OF E) E (u : OF E) * x ∈ lattice c y := by
  have hx' : algebraMap E (GlobalTheory.CMVal.Af E) x * (↑y⁻¹ : GlobalTheory.CMVal.Af E) ∈
      GlobalTheory.CMVal.hatO c := hx
  have h1 : algebraMap E (GlobalTheory.CMVal.Af E)
      (algebraMap (GlobalTheory.CMVal.OF E) E (u : GlobalTheory.CMVal.OF E)) ∈ GlobalTheory.CMVal.hatO c :=
    Subring.le_topologicalClosure _ (Subring.mem_map.2 ⟨_, Subring.subset_closure (Or.inl ⟨_, rfl⟩), rfl⟩)
  have h2 := (GlobalTheory.CMVal.hatO c).mul_mem h1 hx'
  show algebraMap E (GlobalTheory.CMVal.Af E)
      (algebraMap (GlobalTheory.CMVal.OF E) E (u : GlobalTheory.CMVal.OF E) * x) *
      (↑y⁻¹ : GlobalTheory.CMVal.Af E) ∈ GlobalTheory.CMVal.hatO c
  rw [map_mul]
  convert h2 using 1
  ring
