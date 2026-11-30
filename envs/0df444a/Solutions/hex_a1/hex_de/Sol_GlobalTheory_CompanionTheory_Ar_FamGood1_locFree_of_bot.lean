-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FamGood1.locFree_of_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:53:06.183244+00:00
-- url     : https://prove2.me/submissions/fd52bbd8-74a5-45c4-97d7-3cc6ff470c3a

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_07.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XFlattenMany
import Definitions.hex_38.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandOfQuot
import Definitions.hex_49.hex_fd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XChartNoethFrac
import Definitions.hex_d7.hex_87.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyModelFacts
import Theorems.hex_f4.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_FamGood1_span_self
import Theorems.hex_75.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeBC_locFree_baseChange
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FamGood1
open GlobalTheory.CompanionTheory.Ar.Num.LocFreeBC
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω)
  {E E' : Type} [AddCommGroup E] [Module Ω E] [AddCommGroup E'] [Module Ω E']
namespace GlobalTheory.CompanionTheory.Ar.FamGood1
theorem _root_.solution {r : ℕ} {L : AddSubgroup E} (hL : ∀ a ∈ R, ∀ v ∈ L, a • v ∈ L)
    (h : LocFree R r (L.map (⊥ : Submodule Ω E).mkQ.toAddMonoidHom)) : LocFree R r L := by
  let e := Submodule.quotEquivOfEqBot (⊥ : Submodule Ω E) rfl
  have := locFree_baseChange R R (fun a ha => ha) e.toLinearMap (IsBaseChange.ofEquiv e) r _ h
  have h2 : (e.toLinearMap '' (L.map (⊥ : Submodule Ω E).mkQ.toAddMonoidHom : Set _)) = (L : Set E) := by
    ext v
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      simpa [e] using hw
    · intro hv
      exact ⟨_, ⟨v, hv, rfl⟩, by simp [e]⟩
  rwa [h2, span_self R hL] at this
end GlobalTheory.CompanionTheory.Ar.FamGood1
