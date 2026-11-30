-- Prove2me | solution 1 for LateralTheory.E.KernelLocalization.range_of_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:38:29.253526+00:00
-- url     : https://prove2.me/submissions/cdae890e-b9e9-472f-aee7-899d5fe9c265

import Definitions.hex_85.hex_30.Def_Development_EtaleCohomology_EtaleSheaves_LeafGhostCut
import Definitions.hex_51.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_KernelLocalization_RangeOfBd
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC CochainComplex CochainComplex.HomComplex LateralTheory.E.LeafGhostCut
open LateralTheory LateralTheory.E LateralTheory.E.KernelLocalization
variable (R : Type) [CommRing R] (F : Shv R)
namespace LateralTheory.E.KernelLocalization
theorem _root_.solution {U E : Spc} (f : U ⟶ E) (m n : ℤ) (h : 1 + m = n) (y : H R U F m) (hy : bd R F f m n h y = 0) :
    ∃ w, pull R f F m w = y := by
  obtain ⟨y, rfl⟩ := y.mk_surjective
  change CohomologyClass.mk (zcomp _ y h) = 0 at hy
  rw [CohomologyClass.mk_eq_zero_iff, mem_coboundaries_iff _ m (by omega)] at hy
  obtain ⟨β, hβ⟩ := hy
  change δ m n β = (mappingCone.fst ((chains R).map f)).1.comp y.1 h at hβ
  have hw : δ m n (-(m.negOnePow • (Cochain.ofHom (mappingCone.inr ((chains R).map f))).comp β (zero_add m))) = 0 := by
    rw [δ_neg, δ_units_smul, δ_ofHom_comp, hβ]; simp
  refine ⟨CohomologyClass.mk (Cocycle.mk _ n (by omega) hw), ?_⟩
  change CohomologyClass.mk (zcomp (Cocycle.ofHom ((chains R).map f)) _ (zero_add m)) = _
  rw [eq_comm, ← sub_eq_zero, ← CohomologyClass.mk_sub, CohomologyClass.mk_eq_zero_iff]
  refine ⟨m - 1, by omega, (mappingCone.inl ((chains R).map f)).comp β (by omega), ?_⟩
  rw [δ_comp _ _ _ 0 n m (by omega) (by omega) (by omega), mappingCone.δ_inl, hβ]
  change _ = y.1 - (Cochain.ofHom ((chains R).map f)).comp _ (zero_add m)
  simp [Cochain.ofHom_comp]
end LateralTheory.E.KernelLocalization
