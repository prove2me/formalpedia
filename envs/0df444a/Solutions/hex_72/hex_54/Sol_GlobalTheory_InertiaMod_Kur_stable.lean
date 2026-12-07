-- Prove2me | solution 1 for GlobalTheory.InertiaMod.Kur_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:29:34.072963+00:00
-- url     : https://prove2.me/submissions/74e65442-f45a-4021-b1cf-4c22dadd72bc

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_85.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_ProdOneSubPrimitiveRoots
import Definitions.hex_7b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemUnramifiedFieldOfMemMaxUnramifiedSupRootStatement
import Definitions.hex_65.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixingKunrMemInertiaModFieldInf
import Theorems.hex_d0.hex_c9.Thm_GlobalTheory_InertiaMod_ofGQ_apply
import Theorems.hex_4e.hex_5d.Thm_Formalism_MainNotions_N_PreambleDegrees_Loc_Kur_eq
import Theorems.hex_65.hex_de.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Kur_eq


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
open GlobalTheory GlobalTheory.InertiaMod
open scoped Pointwise
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.InertiaMod
theorem _root_.solution (g : GQ l) {x : Om l} (hx : x ∈ MaximalUnramifiedExtension l) : g x ∈ MaximalUnramifiedExtension l := by
  rw [← Formalism.MainNotions.N.PreambleDegrees.Loc.Kur_eq] at hx ⊢
  have h := ReciprocityTheory.DiscreteGroups.LocalClassField.Kur_stable (p := l) (K := Formalism.MainNotions.N.PreambleDegrees.Loc.Q0 l) (Formalism.MainNotions.N.PreambleDegrees.Loc.ofGQ g) x hx
  rw [ofGQ_apply] at h
  exact h
end GlobalTheory.InertiaMod
