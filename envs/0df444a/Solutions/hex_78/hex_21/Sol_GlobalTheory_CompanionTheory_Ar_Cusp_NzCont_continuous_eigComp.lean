-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.NzCont.continuous_eigComp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:56:52.256821+00:00
-- url     : https://prove2.me/submissions/54d910a2-6c72-4219-8702-c66d93cde09b

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_37.hex_33.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ContinuousCuspNormFamily
import Theorems.hex_e9.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_NzCont_extEmb_comp
import Theorems.hex_fa.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_NzCont_exists_coeff
import Theorems.hex_0a.hex_88.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_NzCont_eigComp_eq
import Theorems.hex_db.hex_28.Thm_LevelTowerAlt_eigComp_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.NzCont
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
variable {X : Type} [TopologicalSpace X]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.NzCont
theorem _root_.solution (R : X → RiemLat E g Λ) (hP : ∀ v, Continuous fun x => (R x).P v)
    (s : 𝓞 E →+* ℂ) (u : Λ) : Continuous fun x => eigComp (R x).B s ((R x).P u) := by
  classical
  obtain ⟨c, hc⟩ := exists_coeff (extEmb s)
  have h : ∀ x, eigComp (R x).B s ((R x).P u) = ∑ a ∈ c.support, c a • (R x).P (a • u) := by
    intro x
    have h1 := eigComp_eq (R x) (extEmb s) c hc u
    rwa [extEmb_comp] at h1
  simp_rw [h]
  exact continuous_finset_sum _ fun a _ => (hP (a • u)).const_smul (c a)
end GlobalTheory.CompanionTheory.Ar.Cusp.NzCont
