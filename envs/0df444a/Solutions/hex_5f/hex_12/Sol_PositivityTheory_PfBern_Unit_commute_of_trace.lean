-- Prove2me | solution 1 for PositivityTheory.PfBern.Unit.commute_of_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:57:51.778284+00:00
-- url     : https://prove2.me/submissions/d0620aea-04f7-400f-b3e6-b369efbcb324

import Mathlib
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_cf.hex_95.Def_GroundTheory_AutomorphicForms_LocallyConstantCompact
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_d5.hex_91.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipApplyCastSuccLast
import Definitions.hex_ed.hex_39.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_UnitaryKirillovModel_KirillovEndUnitaryOfTheoremA
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.Automorphic
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.Unit
variable {G : Type} [Group G] [TopologicalSpace G]
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace PositivityTheory.PfBern.Unit
theorem _root_.solution (P : Subgroup G) (ρ : Representation ℂ G V) (hA : PInvIsGInv G P)
    (hD : HasTraceDistr ρ) (T : Module.End ℂ V) (hT : ∀ p ∈ P, T * ρ p = ρ p * T) (g : G) :
    T * ρ g = ρ g * T := by
  obtain ⟨D, hequiv, hfaith⟩ := hD
  have hP : ∀ p ∈ P, ∀ f ∈ testFn G, D T (conjFn p f) = D T f := by
    intro p hp f hf
    have e : ρ p⁻¹ * T * ρ p = T := by
      rw [mul_assoc, hT p hp, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    rw [← hequiv p T f hf, e]
  have hG := hA (D T) hP
  have h0 : ρ g⁻¹ * T * ρ g - T = 0 := hfaith _ fun f hf => by
    rw [map_sub, LinearMap.sub_apply, hequiv g T f hf, hG g f hf, sub_self]
  have h1 : ρ g⁻¹ * T * ρ g = T := sub_eq_zero.1 h0
  calc T * ρ g = ρ g * (ρ g⁻¹ * T * ρ g) := by
        rw [← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
    _ = ρ g * T := by rw [h1]
end PositivityTheory.PfBern.Unit
