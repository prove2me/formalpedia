-- Prove2me | solution 1 for CompanionTheory.D.LK.cyclic_vectors_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:15:53.944946+00:00
-- url     : https://prove2.me/submissions/49597148-d134-452e-98f7-ddc2496d34c5

import Definitions.hex_9e.hex_96.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKMultOnePOf
import Definitions.hex_a3.hex_eb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Closure
import Definitions.hex_50.hex_a6.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_CycDense
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_57.hex_68.Thm_CompanionTheory_D_LK_cyc_stab
import Theorems.hex_31.hex_92.Thm_CompanionTheory_D_LK_mem_cyc
import Theorems.hex_c8.hex_6b.Thm_Formalism_REAL_casCentral
import Theorems.hex_f5.hex_79.Thm_ReciprocityTheory_ChartRestriction_DS_closure_genSub_stable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.D.DSIC.lift_apply



set_option autoImplicit false
open Finset
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.LK
open Formalism.REAL (Cas)
open ReciprocityTheory.ChartRestriction.DS
namespace CompanionTheory.D.LK
theorem _root_.solution : CycDense := by
  intro n ε H _ _ _ σ D E hU hI hK v c hv hc
  have hD : IsDerivedOn ε σ D E :=
    ⟨hK.gl, fun k hk x hx => by
      obtain ⟨S, h1, h2, h3⟩ := (hK.mem x).1 hx
      exact (hK.mem _).2 ⟨S, h1, h3 k hk x h2, h3⟩,
    fun X hX x => by simpa [actM, LinearMap.sum_apply] using hK.real X hX x⟩
  have hre : c = (c.re : ℂ) := by
    have h1 : ⟪Cas E v, v⟫_ℂ = ⟪v, Cas E v⟫_ℂ := by
      simp only [Cas, LinearMap.sum_apply, Module.End.mul_apply, sum_inner, inner_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hK.unit a b, hK.unit b a, ← mul_assoc]
      simp only [Formalism.REAL.sgn, eq_comm (a := ε b)]
      split_ifs <;> simp
    rw [hc, inner_smul_left, inner_smul_right] at h1
    exact (Complex.conj_eq_iff_re.1 (mul_right_cancel₀ (inner_self_ne_zero.2 hv) h1)).symm
  obtain ⟨S, hS, hSt, hvS⟩ := hK.locFin v
  let V : Submodule ℂ D := S ⊓ Cyc E v ⊓ LinearMap.ker (Cas E - c • 1)
  have hVf : FiniteDimensional ℂ V := Submodule.finiteDimensional_of_le (inf_le_left.trans inf_le_left : V ≤ S)
  have hst := closure_genSub_stable (V := V) (c := c.re) hU hD hVf
    (fun a b h x hx => ⟨⟨hSt a b h x hx.1.1, cyc_stab a b hx.1.2⟩, by
      have h1 : Cas E x - c • x = 0 := hx.2
      have h2 := LinearMap.congr_fun ((Formalism.REAL.casCentral _ n ε E hK.gl).1 a b) x
      simp only [Module.End.mul_apply] at h2
      show Cas E (E a b x) - c • E a b x = 0
      rw [h2, ← map_smul, ← map_sub, h1, map_zero]⟩)
    (fun x hx => by
      have h1 : Cas E x - c • x = 0 := hx.2
      rw [← hre]
      exact sub_eq_zero.1 h1)
  have hvV : v ∈ genSub E V := (le_sInf fun _ hT => hT.1 : V ≤ genSub E V)
    ⟨⟨hvS, mem_cyc.2 ⟨1, by simp⟩⟩, sub_eq_zero.2 hc⟩
  have htop := (hI _ (Submodule.isClosed_topologicalClosure _) hst).resolve_left fun hb => hv (by
    have : (v : H) ∈ ((genSub E V).map D.subtype).topologicalClosure :=
      Submodule.le_topologicalClosure _ ⟨v, hvV, rfl⟩
    rw [hb] at this
    exact Subtype.ext this)
  have hle : genSub E V ≤ Cyc E v := sInf_le ⟨inf_le_left.trans inf_le_right, fun a b x hx => cyc_stab a b hx⟩
  exact top_le_iff.1 (htop ▸ Submodule.topologicalClosure_mono (Submodule.map_mono hle))
end CompanionTheory.D.LK
