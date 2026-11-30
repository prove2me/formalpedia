-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DSUniq.exists_closed_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:04:14.66414+00:00
-- url     : https://prove2.me/submissions/d2559f32-6346-4ec4-a2b2-ecf91418fb48

import Mathlib
import Definitions.hex_9e.hex_96.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKMultOnePOf
import Definitions.hex_a3.hex_eb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Closure
import Definitions.hex_15.hex_3e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_SopNegComm
import Definitions.hex_01.hex_10.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IsDerivedOnOfIsKMod
import Theorems.hex_f4.hex_fb.Thm_GlobalTheory_CompanionTheory_DSUniq_self_mem_cyc
import Theorems.hex_d4.hex_5d.Thm_GlobalTheory_CompanionTheory_DSUniq_cas_comm
import Theorems.hex_8c.hex_66.Thm_GlobalTheory_CompanionTheory_DSUniq_cas_symm
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_57.hex_68.Thm_CompanionTheory_D_LK_cyc_stab
import Theorems.hex_31.hex_92.Thm_CompanionTheory_D_LK_mem_cyc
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
open Matrix Finset WithLp
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DSUniq
open Formalism.REAL (GlRel IsUnitary KHighest IsWeight Cas)
open PI.UpqRep (lowK IsURepOn IsIrredOn UJset IsDS)
open CompanionTheory.D.DSIC (KUnit KStab)
open CompanionTheory.D.LK (Cyc LocFin IsMin IsKMod MultAlg KModExists OrthCyc mem_cyc cyc_stab ev)
open ReciprocityTheory.ChartRestriction.DS (genSub IsDerivedOn)
open ReciprocityTheory.ChartRestriction.DS.USum (sD sE sσ ofP toP lift)
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.DSUniq
theorem _root_.solution {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}
    (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E) (hU : IsUnitary ε E) (hF : LocFin ε E) {v : D} {c : ℂ}
    (hv0 : v ≠ 0) (hc : Cas E v = c • v) :
    ∃ Y : Submodule ℂ H, IsClosed (Y : Set H) ∧ (∀ g ∈ UJset ε, ∀ y ∈ Y, σ g y ∈ Y) ∧ (v : H) ∈ Y ∧
      Y ≤ ((Cyc E v).map D.subtype).topologicalClosure := by
  have hcreal : c = ((c.re : ℝ) : ℂ) := by
    have h1 : ⟪Cas E v, v⟫_ℂ = ⟪v, Cas E v⟫_ℂ := cas_symm hU v v
    rw [hc, inner_smul_left, inner_smul_right] at h1
    have hv : ⟪v, v⟫_ℂ ≠ 0 := inner_self_ne_zero.2 hv0
    have h2 := mul_right_cancel₀ hv h1
    exact (Complex.conj_eq_iff_re.1 h2).symm
  obtain ⟨S, hSf, hSK, hvS⟩ := hF v
  let V : Submodule ℂ D := (S ⊓ LinearMap.ker (Cas E - c • 1)) ⊓ Cyc E v
  have hVf : FiniteDimensional ℂ V := Submodule.finiteDimensional_of_le (inf_le_left.trans inf_le_left)
  have hVK : ReciprocityTheory.ChartRestriction.DS.IsKStableSub ε E V := by
    intro a b hab w hw
    obtain ⟨⟨hwS, hwK⟩, hwC⟩ := hw
    refine ⟨⟨hSK a b hab w hwS, ?_⟩, cyc_stab a b hwC⟩
    have hwK' : (Cas E - c • 1) w = 0 := hwK
    show (Cas E - c • 1) (E a b w) = 0
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply] at hwK' ⊢
    rw [← cas_comm ε hD.glRep, ← map_smul, ← map_sub, hwK', map_zero]
  have hVc : ∀ w ∈ V, ReciprocityTheory.ChartRestriction.DS.casimir E w = ((c.re : ℝ) : ℂ) • w := by
    intro w hw
    have h3 : (Cas E - c • 1) w = 0 := hw.1.2
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply] at h3
    show Cas E w = _
    rw [← hcreal]
    exact sub_eq_zero.1 h3
  have hvV : v ∈ V := by
    refine ⟨⟨hvS, ?_⟩, self_mem_cyc v⟩
    show (Cas E - c • 1) v = 0
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, hc, sub_self]
  have hsub : ReciprocityTheory.ChartRestriction.DS.genSub E V ≤ Cyc E v :=
    sInf_le ⟨(inf_le_right : V ≤ Cyc E v), fun a b w hw => cyc_stab a b hw⟩
  have hvGen : v ∈ ReciprocityTheory.ChartRestriction.DS.genSub E V := Submodule.mem_sInf.2 (fun T hT => hT.1 hvV)
  refine ⟨(Submodule.map D.subtype (ReciprocityTheory.ChartRestriction.DS.genSub E V)).topologicalClosure,
    Submodule.isClosed_topologicalClosure _, ?_, ?_, ?_⟩
  · intro g hg y hy
    exact ReciprocityTheory.ChartRestriction.DS.closure_genSub_stable hσ hD hVf hVK hVc g hg y hy
  · exact Submodule.le_topologicalClosure _ (Submodule.mem_map_of_mem hvGen)
  · exact Submodule.topologicalClosure_mono (Submodule.map_mono hsub)
end GlobalTheory.CompanionTheory.DSUniq
