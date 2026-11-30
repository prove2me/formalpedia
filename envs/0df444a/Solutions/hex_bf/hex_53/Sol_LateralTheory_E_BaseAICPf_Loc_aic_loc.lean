-- Prove2me | solution 1 for LateralTheory.E.BaseAICPf.Loc.aic_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:50:05.607696+00:00
-- url     : https://prove2.me/submissions/7b15a5d9-51f2-4758-962c-2efe73001c5b

import Mathlib
import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Definitions.hex_dd.hex_c5.Def_Development_EtaleCohomology_EtaleSheaves_AlgebraicIntegralClosure_AicLoc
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
open Polynomial GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.BaseAICPf LateralTheory.E.BaseAICPf.Loc
namespace LateralTheory.E.BaseAICPf.Loc
theorem _root_.solution {A L : Type} [CommRing A] [CommRing L] [Algebra A L] (M : Submonoid A) [IsLocalization M L]
    (hA : AIC A) : AIC L := by
  classical
  intro p hm hd
  set n := p.natDegree
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset M ((Finset.range (n + 1)).image p.coeff)
  set u := algebraMap A L b
  have hlift : p.scaleRoots u ∈ lifts (algebraMap A L) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_scaleRoots]
    rcases lt_trichotomy i n with h | h | h
    · obtain ⟨a, ha⟩ := hb (p.coeff i) (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩)
      obtain ⟨k, hk⟩ : ∃ k, n - i = k + 1 := ⟨n - i - 1, by omega⟩
      refine ⟨a * (b : A) ^ k, ?_⟩
      rw [hk, map_mul, map_pow, ha, Algebra.smul_def, pow_succ]
      simp only [u]; ring
    · subst h; rw [tsub_self, pow_zero, mul_one]; exact ⟨1, by rw [map_one]; exact hm.symm⟩
    · rw [coeff_eq_zero_of_natDegree_lt h, zero_mul]; exact ⟨0, map_zero _⟩
  obtain ⟨q, hq, hqd, hqm⟩ := lifts_and_natDegree_eq_and_monic hlift ((monic_scaleRoots_iff u).2 hm)
  obtain ⟨a, ha⟩ := hA q hqm (by rw [hqd, natDegree_scaleRoots]; exact hd)
  have hu : IsUnit u := IsLocalization.map_units L b
  obtain ⟨v, hv⟩ := id hu
  refine ⟨(↑v⁻¹ : L) * algebraMap A L a, ?_⟩
  have h1 : (p.scaleRoots u).eval (algebraMap A L a) = 0 := by
    rw [← hq, eval_map, eval₂_at_apply, ha, map_zero]
  have h2 : (p.scaleRoots u).eval (u * ((↑v⁻¹ : L) * algebraMap A L a)) = u ^ n * p.eval ((↑v⁻¹ : L) * algebraMap A L a) :=
    scaleRoots_eval₂_mul (RingHom.id L) _ u
  have hur : u * ((↑v⁻¹ : L) * algebraMap A L a) = algebraMap A L a := by
    rw [← hv, ← mul_assoc, Units.mul_inv, one_mul]
  rw [hur, h1] at h2
  have hun : IsUnit (u ^ n) := hu.pow n
  exact (hun.mul_right_eq_zero).1 h2.symm
end LateralTheory.E.BaseAICPf.Loc
