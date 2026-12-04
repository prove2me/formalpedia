-- Prove2me | solution 1 for Formalism.IndefR.CxPass.LevelOperators.Hyp.ratLev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:10:20.372365+00:00
-- url     : https://prove2.me/submissions/9f2d7073-eda6-4492-a2cc-3a83b3226a92

import Mathlib
import Definitions.hex_dc.hex_da.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPartOfDefinite
import Definitions.hex_5d.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPass
import Definitions.hex_f5.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_MemRangeAdjointOfKerStable
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
import Definitions.hex_89.hex_5d.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfRangeAdjoint
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_21.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRange
import Theorems.hex_d6.hex_33.Thm_Formalism_IndefR_CxPass_LevelOperators_j_opF
import Theorems.hex_4d.hex_fe.Thm_Formalism_IndefR_CxPass_LevelOperators_Hyp_mem_R
import Theorems.hex_dc.hex_46.Thm_Formalism_IndefR_CxPass_LevelOperators_Hyp_fix_of_idem
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
open Formalism.IndefR.CxPass.LevelOperators
variable {K : Type} [Field K] {G : Type} [Group G] [Fintype G] {F : Type} [AddCommGroup F] [Module K F]
  {σ : K →+* ℂ}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {j : F →ₛₗ[σ] V} {r : Representation K G F} {ρ : G → V →ₗ[ℂ] V} {gE : Representation ℂ G E}
  {Θ : V →ₗ[ℂ] E}
open Formalism.IndefR.CxPass.LevelOperators.Hyp
variable (H : Hyp σ j r ρ gE Θ)
include H
namespace Formalism.IndefR.CxPass.LevelOperators.Hyp
theorem _root_.solution (hRZ : Submodule.span ℂ (j '' ((LinearMap.range (LinearMap.adjoint Θ)).comap j : Set F)) =
      LinearMap.range (LinearMap.adjoint Θ))
    (e : MonoidAlgebra K G) (he : opF r e ∘ₗ opF r e = opF r e) :
    Submodule.span ℂ (j '' ((((LinearMap.range (LinearMap.adjoint Θ)).comap j) ⊓ LinearMap.range (opF r e) :
        Submodule K F) : Set F)) = LinearMap.range (LinearMap.adjoint Θ) ⊓ LinearMap.range (opV σ ρ e) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, ⟨hxR, hxe⟩, rfl⟩
    refine ⟨hxR, ?_⟩
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hxe
    exact LinearMap.mem_range.mpr ⟨j y, (j_opF H.jr e y).symm⟩
  · rintro v ⟨hvR, hve⟩
    have hfix := H.fix_of_idem e he hve
    rw [← hfix]
    have hv' : v ∈ Submodule.span ℂ (j '' ((LinearMap.range (LinearMap.adjoint Θ)).comap j : Set F)) := by
      rw [hRZ]; exact hvR
    have hmap := Submodule.mem_map_of_mem (f := opV σ ρ e) hv'
    rw [Submodule.map_span] at hmap
    refine Submodule.span_mono ?_ hmap
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨opF r e z, ⟨?_, LinearMap.mem_range_self _ z⟩, j_opF H.jr e z⟩
    show j (opF r e z) ∈ LinearMap.range (LinearMap.adjoint Θ)
    rw [j_opF H.jr e z]
    exact H.mem_R e (u := j z) hz
end Formalism.IndefR.CxPass.LevelOperators.Hyp
