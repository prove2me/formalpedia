-- Prove2me | solution 1 for LateralTheory.E.KernelLocalization.exists_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:38:27.237911+00:00
-- url     : https://prove2.me/submissions/264c4969-2c9c-4580-bc41-f1e1098effb2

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
theorem _root_.solution {U E : Spc} (f : U ⟶ E) (m n : ℤ) (h : 1 + m = n) (z : Hrel R f F n) (hz : fgt R f F n z = 0) :
    ∃ y, bd R F f m n h y = z := by
  obtain ⟨c, rfl⟩ := z.mk_surjective
  change CohomologyClass.mk (zcomp (Cocycle.ofHom (mappingCone.inr ((chains R).map f))) c (zero_add n)) = 0 at hz
  rw [CohomologyClass.mk_eq_zero_iff, mem_coboundaries_iff _ m (by omega)] at hz
  obtain ⟨γ, hγ⟩ := hz
  change δ m n γ = (Cochain.ofHom (mappingCone.inr ((chains R).map f))).comp c.1 (zero_add n) at hγ
  let a : Cochain ((chains R).obj U) (res R F) m :=
    (mappingCone.inl ((chains R).map f)).comp c.1 (show -1 + n = m by omega) +
      m.negOnePow • (Cochain.ofHom ((chains R).map f)).comp γ (zero_add m)
  have key : (mappingCone.fst ((chains R).map f)).1.comp a h =
      c.1 - δ m n ((mappingCone.snd ((chains R).map f)).comp γ (zero_add m)) := by
    rw [δ_comp _ _ _ 1 n n (by omega) (by omega) (by omega), mappingCone.δ_snd, hγ,
      mappingCone.ext_cochain_from_iff _ m n (by omega)]
    constructor
    · simp [a]
    · simp [a]
  have ha : δ m n a = 0 := by
    have h1 := congrArg (δ n (n + 1)) key
    rw [δ_sub, δ_δ, Cocycle.δ_eq_zero, δ_comp _ _ _ 2 n (n + 1) (by omega) (by omega) (by omega),
      Cocycle.δ_eq_zero] at h1
    have h2 := congrArg (fun z => (mappingCone.inl ((chains R).map f)).comp z (show -1 + (n + 1) = n by omega)) h1
    simpa using h2
  refine ⟨CohomologyClass.mk (Cocycle.mk a n (by omega) ha), ?_⟩
  change CohomologyClass.mk (zcomp _ _ h) = _
  rw [eq_comm, ← sub_eq_zero, ← CohomologyClass.mk_sub, CohomologyClass.mk_eq_zero_iff]
  refine ⟨m, by omega, (mappingCone.snd ((chains R).map f)).comp γ (zero_add m), ?_⟩
  change _ = c.1 - (mappingCone.fst ((chains R).map f)).1.comp a h
  rw [key]; abel
end LateralTheory.E.KernelLocalization
