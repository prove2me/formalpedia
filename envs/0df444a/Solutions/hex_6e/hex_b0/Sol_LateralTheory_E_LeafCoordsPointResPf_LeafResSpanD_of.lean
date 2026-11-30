-- Prove2me | solution 1 for LateralTheory.E.LeafCoordsPointResPf.LeafResSpanD_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:10:24.251785+00:00
-- url     : https://prove2.me/submissions/90957242-4587-4920-9f2b-959d14b5aeeb

import Definitions.hex_f6.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPfDelta
import Definitions.hex_35.hex_d9.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPfNu
import Theorems.hex_15.hex_e4.Thm_LateralTheory_E_LeafCoordsPointResPf_nu_surjective
import Theorems.hex_79.hex_4f.Thm_LateralTheory_E_LeafCoordsPointResPf_nu_D
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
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
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (I : Ideal B) (P : Ideal B) [P.IsPrime]
namespace LateralTheory.E.LeafCoordsPointResPf
theorem _root_.solution (hQ : LeafResDimQ) : LeafResSpanD := by
  intro d e A B _ _ _ I hB hBI P _ hIP
  have : Nontrivial B := ⟨0, 1, fun h => Ideal.IsPrime.ne_top ‹P.IsPrime› (Ideal.eq_top_of_isUnit_mem P (zero_mem P)
    (by rw [h]; exact isUnit_one))⟩
  have := hB.isStandardSmooth
  have : Module.Free B Ω[B⁄A] := inferInstance
  have hr := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := A) (S := B) (e + d)
  have hf : Module.finrank B Ω[B⁄A] = e + d := Module.finrank_eq_of_rank_eq hr
  have : Module.Finite B Ω[B⁄A] := inferInstance
  have hV : Module.finrank P.ResidueField (P.ResidueField ⊗[B] Ω[B⁄A]) = e + d := by
    rw [Module.finrank_baseChange, hf]
  have hrn := LinearMap.finrank_range_add_finrank_ker (nu (A := A) I P)
  rw [LinearMap.range_eq_top.mpr (nu_surjective (A := A) I P), finrank_top, hV] at hrn
  have hq := hQ d e A B I hB hBI P hIP
  have hS : Submodule.span P.ResidueField (Set.range fun x : I =>
      (1 : P.ResidueField) ⊗ₜ[B] KaehlerDifferential.D A B (x : B)) ≤ LinearMap.ker (nu (A := A) I P) := by
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    simp [nu_D, Ideal.Quotient.eq_zero_iff_mem.mpr x.2]
  exact ⟨inferInstance, (Submodule.finrank_mono hS).trans (by omega)⟩
end LateralTheory.E.LeafCoordsPointResPf
