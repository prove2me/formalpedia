-- Prove2me | solution 1 for LateralTheory.E.KernelLocalization.bd_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:38:23.221624+00:00
-- url     : https://prove2.me/submissions/5e1cdc6f-aacd-4ff0-8531-f2e288912f16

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
theorem _root_.solution {U E : Spc} (f : U ⟶ E) (m n : ℤ) (h : 1 + m = n) (w : H R E F m) :
    bd R F f m n h (pull R f F m w) = 0 := by
  obtain ⟨w, rfl⟩ := w.mk_surjective
  change CohomologyClass.mk (zcomp _ (zcomp (Cocycle.ofHom ((chains R).map f)) w (zero_add m)) h) = 0
  rw [CohomologyClass.mk_eq_zero_iff]
  refine ⟨m, by omega, n.negOnePow • (mappingCone.snd ((chains R).map f)).comp w.1 (zero_add m), ?_⟩
  rw [δ_units_smul, δ_comp _ _ _ 1 n n (by omega) (by omega) (by omega), mappingCone.δ_snd]
  change _ = (mappingCone.fst ((chains R).map f)).1.comp ((Cochain.ofHom ((chains R).map f)).comp w.1 (zero_add m)) h
  have hn : n.negOnePow = - m.negOnePow := by rw [← h, add_comm, Int.negOnePow_succ]
  simp [hn, smul_smul]
end LateralTheory.E.KernelLocalization
