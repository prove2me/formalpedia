-- Prove2me | solution 1 for GlobalTheory.TameIner.exists_inertia
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:33:36.942166+00:00
-- url     : https://prove2.me/submissions/a709d363-6887-4fd3-acc3-da68f8b101dc

import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_53.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCyclic
import Definitions.hex_85.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_ProdOneSubPrimitiveRoots
import Definitions.hex_0f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemInertiaQlIffResidueTrivialStatement
import Definitions.hex_4b.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalRootOfUnityMulKummerRootMinpolyStatement
import Definitions.hex_7e.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisFixingMaxUnramifiedMapConjStatement
import Definitions.hex_5e.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCharOpenKerTrivialFixingNormalStatement
import Definitions.hex_94.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimePowFixingNormalOfNearStatement
import Definitions.hex_ef.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaFixingKummerRootMovesLessStatement
import Definitions.hex_a1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaCharactersPowersOfOmega
import Theorems.hex_51.hex_7f.Thm_GlobalTheory_TameIner_minpoly_root
import Theorems.hex_a5.hex_6e.Thm_GlobalTheory_TameIner_exists_lift
import Theorems.hex_93.hex_87.Thm_GlobalTheory_TameIner_mem_IK_of_fix_Kur
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_00.hex_47.Thm_GlobalTheory_MemLoc_CrisMap_exists_lift
import Theorems.hex_84.hex_7b.Thm_GlobalTheory_MemLoc_SecEx_exists_lift
import Theorems.hex_f2.hex_9c.Thm_GlobalTheory_UnramIdem_exists_lift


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
open GlobalTheory GlobalTheory.TameIner
variable {l : ℕ} [hl : Fact l.Prime]
namespace GlobalTheory.TameIner
theorem _root_.solution {M : ℕ} (hM : 0 < M) (ρ ζ : Om l) (hρ : ρ ^ M = -(l : Om l)) (hζ : ζ ^ M = 1) :
    ∃ g : Gl l, g ∈ IK (Formalism.MainNotions.ElementDenominator.qlExt l) ∧ (g : GQ l) ρ = ζ * ρ := by
  obtain ⟨g, hgK, hgρ⟩ := exists_lift l ρ (ζ * ρ) (minpoly_root l M hM ρ ζ hρ hζ)
  have hmem : g ∈ GK (Formalism.MainNotions.ElementDenominator.qlExt l) := by
    rw [GK, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    change x ∈ (⊥ : IntermediateField ℚ_[l] (Om l)) at hx
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 hx
    exact g.commutes c
  exact ⟨⟨g, hmem⟩, mem_IK_of_fix_Kur _ hgK, hgρ⟩
end GlobalTheory.TameIner
