-- Prove2me | solution 1 for Formalism.L2.KerInert.SharpPolyP.Det.sp_gDet_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:12:08.200818+00:00
-- url     : https://prove2.me/submissions/703f0920-211f-445c-b424-2093f5c8a214

import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_a6.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SharpPoly
import Theorems.hex_b2.hex_1d.Thm_Formalism_L2_KerInert_SharpPolyP_Det_sp_gDet_deg_other
import Theorems.hex_ad.hex_b1.Thm_Formalism_L2_KerInert_SharpPolyP_Det_sp_gDet_deg
import Theorems.hex_98.hex_1c.Thm_Formalism_L2_KerInert_SharpPolyP_Det_sp_gDet_ne_zero
import Theorems.hex_65.hex_17.Thm_Formalism_L2_KerInert_SharpPolyP_Det_sp_merge_row
import Theorems.hex_13.hex_1e.Thm_Formalism_L2_KerInert_SharpPolyP_Det_sp_merge_col
import Theorems.hex_3d.hex_c9.Thm_Formalism_L2_KerInert_SharpPolyP_Det_sp_cross
import Theorems.hex_f7.hex_7b.Thm_Formalism_L2_KerInert_SharpPolyP_Det_sp_isUnit_of_deg_zero
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SharpPolyP Formalism.L2.KerInert.SharpPolyP.Det
variable {K : Type*} [Field K] {σ : Type*}
variable {n : ℕ} (e : Fin n × Fin n → σ)
variable {e}
namespace Formalism.L2.KerInert.SharpPolyP.Det
theorem _root_.solution (he : Function.Injective e) (hn : 0 < n) : Irreducible (gDet (K := K) e) := by
  classical
  have hD0 := sp_gDet_ne_zero (K := K) he hn
  have hsum : ∀ {g h : MvPolynomial σ K}, gDet e = g * h → ∀ u, degreeOf u g + degreeOf u h = degreeOf u (gDet (K := K) e) := by
    intro g h hgh u
    have hg : g ≠ 0 := by rintro rfl; rw [zero_mul] at hgh; exact hD0 hgh
    have hh : h ≠ 0 := by rintro rfl; rw [mul_zero] at hgh; exact hD0 hgh
    rw [hgh, degreeOf_mul_eq hg hh]

  have clos : ∀ {g h : MvPolynomial σ K}, gDet e = g * h → ∀ α0 s0, degreeOf (e (α0, s0)) g = 1 → IsUnit h := by
    intro g h hgh α0 s0 hg1
    have hs := hsum hgh
    have hh0 : h ≠ 0 := by rintro rfl; rw [mul_zero] at hgh; exact hD0 hgh

    have hrow : ∀ α s s', degreeOf (e (α, s)) g = 1 → degreeOf (e (α, s')) g = 1 := by
      intro α s s' h1
      by_contra h2
      have hs1 := hs (e (α, s)); have hs2 := hs (e (α, s'))
      rw [sp_gDet_deg he] at hs1 hs2
      have hss : s ≠ s' := by rintro rfl; exact h2 h1
      have hvw : e (α, s) ≠ e (α, s') := fun h => hss (congrArg Prod.snd (he h))
      exact sp_cross hgh hvw h1 (by omega) (by omega) (by omega) (sp_merge_row he α s s')
    have hcol : ∀ α α' s, degreeOf (e (α, s)) g = 1 → degreeOf (e (α', s)) g = 1 := by
      intro α α' s h1
      by_contra h2
      have hs1 := hs (e (α, s)); have hs2 := hs (e (α', s))
      rw [sp_gDet_deg he] at hs1 hs2
      have hss : α ≠ α' := by rintro rfl; exact h2 h1
      have hvw : e (α, s) ≠ e (α', s) := fun h => hss (congrArg Prod.fst (he h))
      exact sp_cross hgh hvw h1 (by omega) (by omega) (by omega) (sp_merge_col he α α' s)
    apply sp_isUnit_of_deg_zero hh0
    intro u
    by_cases hu : ∃ p, e p = u
    · obtain ⟨⟨α, s⟩, rfl⟩ := hu
      have := hs (e (α, s))
      rw [sp_gDet_deg he, hcol α0 α s (hrow α0 s0 s hg1)] at this
      omega
    · push Not at hu
      have := hs u
      rw [sp_gDet_deg_other u hu] at this
      omega
  refine ⟨?_, ?_⟩
  · intro hu
    obtain ⟨q, hq⟩ := hu.exists_right_inv
    have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact zero_ne_one hq
    have := congrArg (degreeOf (e (⟨0, hn⟩, ⟨0, hn⟩))) hq
    rw [degreeOf_mul_eq hD0 hq0, sp_gDet_deg he, ← C_1, degreeOf_C] at this
    omega
  · intro g h hgh
    have hs := hsum hgh (e (⟨0, hn⟩, ⟨0, hn⟩))
    rw [sp_gDet_deg he] at hs
    by_cases hg1 : degreeOf (e (⟨0, hn⟩, ⟨0, hn⟩)) g = 1
    · exact Or.inr (clos hgh _ _ hg1)
    · have hh1 : degreeOf (e (⟨0, hn⟩, ⟨0, hn⟩)) h = 1 := by omega
      exact Or.inl (clos (g := h) (h := g) (by rw [hgh, mul_comm]) _ _ hh1)
end Formalism.L2.KerInert.SharpPolyP.Det
