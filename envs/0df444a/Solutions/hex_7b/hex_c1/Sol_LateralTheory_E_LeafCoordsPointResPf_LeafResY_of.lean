-- Prove2me | solution 1 for LateralTheory.E.LeafCoordsPointResPf.LeafResY_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:10:49.49848+00:00
-- url     : https://prove2.me/submissions/a37e3646-26c5-4c0e-9372-3b88d5aec27d

import Definitions.hex_35.hex_d9.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPfNu
import Definitions.hex_f7.hex_81.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPfY
import Theorems.hex_8a.hex_4e.Thm_LateralTheory_E_LeafCoordsPointResPf_span_one_tmul_of
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_d0.hex_7d.Thm_LateralTheory_E_LeafCoordsPointResPf_delta_tmul
import Theorems.hex_15.hex_e4.Thm_LateralTheory_E_LeafCoordsPointResPf_nu_surjective
import Theorems.hex_8c.hex_0b.Thm_LateralTheory_E_LeafCoordsPointResPf_pick
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LeafCoordsPointResPf
open LateralTheory.E.LeafCoordsPf LateralTheory.E.LeafCoordsPointPf
open scoped TensorProduct
namespace LateralTheory.E.LeafCoordsPointResPf
theorem _root_.solution (hK : LeafResKer) (hQ : LeafResDimQe) : LeafResY := by
  intro d e A B _ _ _ I hB hBI P _ hIP t ht
  set K := P.ResidueField
  have := hB.isStandardSmooth
  have : Module.Finite B Ω[B⁄A] := inferInstance
  have hsurj := nu_surjective (A := A) I P
  have : FiniteDimensional K (K ⊗[B] Ω[(B ⧸ I)⁄A]) := Module.Finite.of_surjective _ hsurj

  have hD : ∀ x : I, (1 : K) ⊗ₜ[B] KaehlerDifferential.D A B (x : B) ∈
      Submodule.span K (Set.range fun j => (1 : K) ⊗ₜ[B] KaehlerDifferential.D A B (t j : B)) := by
    intro x
    have h1 : (1 : K) ⊗ₜ[B] x ∈ Submodule.span K (Set.range fun j => (1 : K) ⊗ₜ[B] t j) := ht ▸ trivial
    have := Submodule.mem_map_of_mem (f := delta (A := A) I P hIP) h1
    rw [Submodule.map_span, ← Set.range_comp] at this
    have e1 : ∀ z : I, delta (A := A) I P hIP ((1 : K) ⊗ₜ[B] z) = (1 : K) ⊗ₜ[B] KaehlerDifferential.D A B (z : B) :=
      fun z => by rw [delta_tmul, one_smul]
    simp only [Function.comp_def, e1] at this
    exact this
  have hker : LinearMap.ker (nu (A := A) I P) ≤
      Submodule.span K (Set.range fun j => (1 : K) ⊗ₜ[B] KaehlerDifferential.D A B (t j : B)) :=
    (hK d e A B I hB hBI P hIP).trans (Submodule.span_le.mpr (by rintro _ ⟨x, rfl⟩; exact hD x))

  have hV : Submodule.span K ((fun m => (1 : K) ⊗ₜ[B] m) '' Set.range (KaehlerDifferential.D A B)) = ⊤ :=
    span_one_tmul_of P _ (KaehlerDifferential.span_range_derivation A B)
  let g : B → K ⊗[B] Ω[(B ⧸ I)⁄A] := fun b => nu (A := A) I P ((1 : K) ⊗ₜ[B] KaehlerDifferential.D A B b)
  have hg : Submodule.span K (Set.range g) = ⊤ := by
    have := congrArg (Submodule.map (nu (A := A) I P)) hV
    rw [Submodule.map_span, Submodule.map_top, LinearMap.range_eq_top.mpr hsurj, ← Set.image_comp,
      ← Set.range_comp] at this
    exact this
  obtain ⟨y, hy⟩ := pick e g 0 hg (hQ d e A B I hB hBI P hIP).le
  refine ⟨y, eq_top_iff.mpr fun ω _ => ?_⟩
  set S := Submodule.span K (Set.range fun i => (1 : K) ⊗ₜ[B] dyt (A := A) y (fun j => (t j : B)) i)
  have hY : Submodule.span K (Set.range fun i => (1 : K) ⊗ₜ[B] KaehlerDifferential.D A B (y i)) ≤ S :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨Sum.inl i, rfl⟩)
  have hT : Submodule.span K (Set.range fun j => (1 : K) ⊗ₜ[B] KaehlerDifferential.D A B (t j : B)) ≤ S :=
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨Sum.inr j, rfl⟩)
  have hω : nu (A := A) I P ω ∈ Submodule.map (nu (A := A) I P)
      (Submodule.span K (Set.range fun i => (1 : K) ⊗ₜ[B] KaehlerDifferential.D A B (y i))) := by
    rw [Submodule.map_span, ← Set.range_comp]
    have : Set.range (g ∘ y) = Set.range (⇑(nu (A := A) I P) ∘
        fun i => (1 : K) ⊗ₜ[B] KaehlerDifferential.D A B (y i)) := rfl
    rw [← this, hy]; trivial
  obtain ⟨w, hw, hwν⟩ := hω
  have hk : ω - w ∈ LinearMap.ker (nu (A := A) I P) := by simp [hwν]
  have : ω = w + (ω - w) := by abel
  rw [this]
  exact add_mem (hY hw) (hT (hker hk))
end LateralTheory.E.LeafCoordsPointResPf
