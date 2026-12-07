-- Prove2me | solution 1 for GlobalTheory.CrysGalValue.toW_bas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:17:13.470383+00:00
-- url     : https://prove2.me/submissions/13f7c36f-6952-4100-a0f9-a6032f1c3061

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_aa.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinModuleBasisOfFCrystal
import Definitions.hex_57.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisMatrixEqCrystalChangeOfBasisValue
import Theorems.hex_40.hex_94.Thm_GlobalTheory_BKReal_toW_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.CrysGalValue
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a] {e : ℕ} [NeZero e]
  {O K : Type} [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  {t : Wq l a →ₐ[ℤ_[l]] O} {ϖ : PiSys l e} {ι : Type} [Fintype ι] [DecidableEq ι]
  {G : Type} [Group G] [TopologicalSpace G] {P : PhiMod O K l e a ι} {T : LocLat G ℚ_[l] K O}
namespace GlobalTheory.CrysGalValue
theorem _root_.solution (j : ι) (hm : (bas j : Vec K a ι) ∈ ME P) : toW t ϖ P ⟨bas j, hm⟩ = Pi.single j 1 := by
  funext i
  rw [toW_apply]
  by_cases h : i = j
  · subst h
    rw [Pi.single_eq_same, ← map_one (ϖ.iW t K)]
    exact congrArg _ (funext fun τ => Subtype.ext (Pi.single_eq_same (M := fun _ : ι => K⟦X⟧) i 1))
  · rw [Pi.single_eq_of_ne h, ← map_zero (ϖ.iW t K)]
    exact congrArg _ (funext fun τ => Subtype.ext (Pi.single_eq_of_ne (M := fun _ : ι => K⟦X⟧) h 1))
end GlobalTheory.CrysGalValue
