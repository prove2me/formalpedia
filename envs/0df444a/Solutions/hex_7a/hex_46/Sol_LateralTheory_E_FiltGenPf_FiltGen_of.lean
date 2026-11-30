-- Prove2me | solution 1 for LateralTheory.E.FiltGenPf.FiltGen_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:14:52.201881+00:00
-- url     : https://prove2.me/submissions/23ed5638-656a-4891-a72f-876b5048bdef

import Definitions.hex_25.hex_55.Def_Development_EtaleCohomology_EtaleSheaves_CechFiltPf
import Definitions.hex_5f.hex_3c.Def_Development_EtaleCohomology_EtaleSheaves_FiltGenPf
import Theorems.hex_15.hex_af.Thm_LateralTheory_E_FiltGenPf_step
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
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.FiltGenPf
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]
namespace LateralTheory.E.FiltGenPf
theorem _root_.solution : LateralTheory.E.CechFiltPf.FiltGen.{u, v} := by
  intro C _ _ K L I φ n hK hL hI hlev
  have claim : ∀ m : ℕ, ∀ z : Cochain (mappingCone φ) I n, δ n (n + 1) z = 0 →
      ∃ c : Cochain (mappingCone φ) I (n - 1), V φ (-(m : ℤ)) n (z - δ (n - 1) n c) := by
    intro m
    induction m with
    | zero =>
      intro z hz
      refine ⟨0, ?_, ?_⟩
      · intro p q hpq hp
        exact (hK p (by omega)).eq_of_src _ _
      · intro p q hpq hp
        exact (hL p (by omega)).eq_of_src _ _
    | succ m ih =>
      intro z hz
      obtain ⟨c, hc⟩ := ih z hz
      obtain ⟨c', hc'⟩ := step φ (-(m : ℤ)) n (hlev _ (by omega)) (z - δ (n - 1) n c)
        (by rw [δ_sub, δ_δ, sub_zero]; exact hz) hc
      refine ⟨c + c', ?_⟩
      have e : (-((m + 1 : ℕ) : ℤ)) = -(m : ℤ) - 1 := by push_cast; ring
      rw [e, δ_add, ← sub_sub]
      exact hc'
  constructor
  intro x y
  suffices h : ∀ x : CohomologyClass (mappingCone φ) I n, x = 0 by rw [h x, h y]
  intro x
  obtain ⟨z, rfl⟩ := CohomologyClass.mk_surjective x
  obtain ⟨c, hc1, hc2⟩ := claim (n.toNat + 1) z (Cocycle.δ_eq_zero z (n + 1))
  rw [CohomologyClass.mk_eq_zero_iff, mem_coboundaries_iff _ (n - 1) (by omega)]
  refine ⟨c, ?_⟩
  have h0 : (z : Cochain (mappingCone φ) I n) - δ (n - 1) n c = 0 := by
    rw [mappingCone.ext_cochain_from_iff φ (n - 1) n (by omega)]
    constructor
    · ext p q hpq
      simp only [Cochain.comp_zero, Cochain.zero_v]
      rcases lt_or_ge (-((n.toNat + 1 : ℕ) : ℤ)) p with hp | hp
      · exact hc1 p q hpq hp
      · exact (hI q (by omega)).eq_of_tgt _ _
    · ext p q hpq
      simp only [Cochain.comp_zero, Cochain.zero_v]
      rcases lt_or_ge (-((n.toNat + 1 : ℕ) : ℤ)) p with hp | hp
      · exact hc2 p q hpq hp
      · exact (hI q (by omega)).eq_of_tgt _ _
  rw [sub_eq_zero] at h0
  exact h0.symm
end LateralTheory.E.FiltGenPf
