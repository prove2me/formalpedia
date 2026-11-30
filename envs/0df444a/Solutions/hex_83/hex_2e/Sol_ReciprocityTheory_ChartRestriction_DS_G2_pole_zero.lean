-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.G2.pole_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T17:27:25.059426+00:00
-- url     : https://prove2.me/submissions/6fb0cd57-83af-4a19-b426-34711e83b801

import Definitions.hex_c4.hex_11.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_PoleMatchA
import Definitions.hex_8b.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_StdGap
import Definitions.hex_c5.hex_03.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_AnyDec
import Definitions.hex_9f.hex_ff.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_DataGenSubIrred
import Definitions.hex_5c.hex_86.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_HasGelfandCharSigLam
import Definitions.hex_5c.hex_d2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_PoleMatch
import Theorems.hex_eb.hex_54.Thm_PI_WeylForKWork_DimensionInduction_Good_inner
import Theorems.hex_1e.hex_01.Thm_ReciprocityTheory_ChartRestriction_DS_G2_pm_core
import Theorems.hex_ac.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_G2_pm_filter_pole
import Theorems.hex_8a.hex_2c.Thm_ReciprocityTheory_ChartRestriction_DS_G2_pm_single_mem
import Theorems.hex_19.hex_bd.Thm_ReciprocityTheory_ChartRestriction_DS_G2_pm_sum_single
import Theorems.hex_dc.hex_83.Thm_ReciprocityTheory_ChartRestriction_DS_ptr_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.G2
variable {n : ℕ}
open MeasureTheory
namespace ReciprocityTheory.ChartRestriction.DS.G2
theorem _root_.solution (dual : Bool) {lam : Fin n → ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {ε : Fin n → Bool}
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}
    (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E) (hsm : ∀ v : D, IsSmoothVecU ε σ v)
    {V : Submodule ℂ D} (hgap : StdGap ε lam) (hV : IsKIrrHW ε E (lowK ε lam) V)
    (hc : ∀ v ∈ V, casimir E v = (casVal lam : ℂ) • v)
    (hVK : ∀ k ∈ Kset ε, ∀ v ∈ V, ∃ w ∈ V, (w : H) = σ k v) (hW : ∀ v ∈ genSub E V, ∀ w ∈ genSub E V, MemLp (fun g : Formalism.REAL.UJ ε =>
      ((Real.sqrt (S7.hs (Formalism.MainNotions.S.umat g)) : ℝ) : ℂ) * inner ℂ ((w : D) : H) (σ (Formalism.MainNotions.S.umat g) ((v : D) : H)))
      2 (Formalism.REAL.muG ε)) (hG : HasGelfandChar E lam (genSub E V)) (s : Fin n) :
    ratioF dual lam s = 0 ↔ ∀ f ∈ tensSub (genSub E V), eeF dual E f = poleF dual lam s • f → f = 0 := by
  obtain ⟨B, c, P, hev, hPM, hPz, hP1, hcb, hc0, -, hfib, x₀, hx₀, hx₀0⟩ :=
    pm_core dual hσ hD hsm hgap hV hc hVK hW hG
  have h1 := hfib (poleF dual lam s)
  rw [pm_filter_pole dual hgap.1 s, Finset.sum_singleton] at h1
  constructor
  · intro h0 f hf hz
    by_contra hf0
    obtain ⟨b, hb, hzb⟩ := hev _ f hf hf0 hz
    have hcne : c b ≠ 0 := fun h => hf0 (by rw [← hP1 b f hf (hzb ▸ hz)]; exact hc0 b h f hf)
    rw [hzb, pm_sum_single hb, h0, Complex.ofReal_zero] at h1
    exact hcne h1
  · intro hno
    have hsum : (∑ b ∈ B, if ((b : ℝ) : ℂ) = poleF dual lam s then c b else 0) = 0 := by
      refine sum_eq_zero fun b _ => ?_
      split_ifs with h
      · have hz : ∀ f ∈ tensSub (genSub E V), P b f = 0 := fun f hf =>
          hno _ (hPM b f hf) (by rw [hPz b f hf, h])
        have h2 : c b • x₀ = 0 := by
          rw [← hcb b x₀ hx₀, ptr_apply]
          exact sum_eq_zero fun i _ => by rw [hz _ (pm_single_mem _ hx₀ _)]; rfl
        exact (smul_eq_zero.1 h2).resolve_right hx₀0
      · rfl
    rw [hsum] at h1
    exact_mod_cast h1.symm
end ReciprocityTheory.ChartRestriction.DS.G2
