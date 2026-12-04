-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.pull_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:10:05.846677+00:00
-- url     : https://prove2.me/submissions/92034f15-b516-4275-880d-46bb05c07898

import Mathlib
import Definitions.hex_75.hex_18.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_MemDualCrdLat
import Definitions.hex_92.hex_93.Def_Formalism_LocalToGlobal_Columns_BrpStarLatLattice
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Definitions.hex_87.hex_03.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PZBasis
import Definitions.hex_2d.hex_11.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ColumnLatticeExactSlope
import Theorems.hex_f6.hex_ac.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_pull_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.MainNotions.flipTwoThree Formalism.L2.Herm Formalism.L2.Geo.Def.G1
variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] [IsTotallyComplex E]
  [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (Q : HLat K) (hQ : Q.Good) {n : ℕ} (f : (Fin n → K) →ₗ[K] Q.V) (hinj : Function.Injective f)
    (hsurj : Function.Surjective f) :
    ∃ XK : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ, (∀ v, IsUnit (XK v).det) ∧
      (∀ v z, normAt (Pi.basisFun K (Fin n)) XK v z = normAt Q.b Q.X v (f z)) ∧
      (Q.L.comap (f.restrictScalars (𝓞 K))).FG ∧
      Q.mu = muDef (Pi.basisFun K (Fin n)) XK (Q.L.comap (f.restrictScalars (𝓞 K))) := by
  obtain ⟨hP1, -, hP3, hP4, -⟩ := Formalism.L2.GlobalTheoryTheory.HLatOps.pull_spec K Q (Fin n → K) (Fin n)
    (Pi.basisFun K (Fin n)) f hQ.1 hinj
  obtain ⟨hfg, -, hmu, -, -⟩ := hP4 hQ.2.1
  have hrange : Q.L ⊓ (LinearMap.range f).restrictScalars (𝓞 K) = Q.L := by
    rw [LinearMap.range_eq_top.2 hsurj]
    exact inf_eq_left.2 fun _ _ => trivial
  rw [hrange] at hmu
  exact ⟨_, hP1, hP3, hfg, hmu.symm⟩
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
