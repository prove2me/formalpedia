-- Prove2me | solution 1 for LateralTheory.E.FiniteChartSurjPf.P_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:32:53.667459+00:00
-- url     : https://prove2.me/submissions/3576f459-6193-4c83-8a97-13b79a0e48e3

import Definitions.hex_02.hex_e7.Def_Development_EtaleCohomology_EtaleSheaves_SurjectiveCharts_EtaleSurjectiveChartOfFiniteChartSurj
import Definitions.hex_bf.hex_82.Def_Development_EtaleCohomology_EtaleSheaves_FiniteChartSurjPf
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
open LateralTheory LateralTheory.E LateralTheory.E.FiniteChartSurjPf
open LateralTheory.E.LSurjChartPf
namespace LateralTheory.E.FiniteChartSurjPf
theorem _root_.solution {A A' : Type} [CommRing A] [CommRing A'] [Algebra A A'] (I : Ideal A) (φ : A' →ₐ[A] A ⧸ I)
    (S : Subalgebra A A') (r : S) (hr : IsUnit (φ r.1)) (hb : ∀ x : A', ∃ m : ℕ, r.1 ^ m * x ∈ S)
    (hK : RingHom.ker φ ≤ RingHom.ker φ ^ 2 ⊔ I.map (algebraMap A A')) :
    RingHom.ker (φ.comp S.val) ≤ RingHom.ker (φ.comp S.val) ^ 2 ⊔ I.map (algebraMap A S) := by
  set P := RingHom.ker (φ.comp S.val) with hPdef
  set L := P ^ 2 ⊔ I.map (algebraMap A S) with hLdef
  let W : Ideal A' :=
    { carrier := {y | ∃ m : ℕ, ∃ s ∈ L, (s : A') = r.1 ^ m * y}
      add_mem' := by
        rintro y1 y2 ⟨m1, s1, hs1, e1⟩ ⟨m2, s2, hs2, e2⟩
        refine ⟨m1 + m2, r ^ m2 * s1 + r ^ m1 * s2, L.add_mem (L.mul_mem_left _ hs1) (L.mul_mem_left _ hs2), ?_⟩
        push_cast; rw [e1, e2]; ring
      zero_mem' := ⟨0, 0, L.zero_mem, by simp⟩
      smul_mem' := by
        rintro c y ⟨m, s, hs, e⟩
        obtain ⟨m', hm'⟩ := hb c
        refine ⟨m + m', ⟨_, hm'⟩ * s, L.mul_mem_left _ hs, ?_⟩
        push_cast; rw [e, smul_eq_mul]; ring }
  have hmemP : ∀ (k : A') (m : ℕ) (h : r.1 ^ m * k ∈ S), k ∈ RingHom.ker φ → (⟨_, h⟩ : S) ∈ P := by
    intro k m h hk
    rw [RingHom.mem_ker] at hk ⊢
    show φ (r.1 ^ m * k) = 0
    rw [map_mul, hk, mul_zero]
  have hW : RingHom.ker φ ^ 2 ⊔ I.map (algebraMap A A') ≤ W := by
    refine sup_le ?_ ?_
    · rw [pow_two]
      refine Ideal.mul_le.mpr fun k hk k' hk' => ?_
      obtain ⟨m1, h1⟩ := hb k
      obtain ⟨m2, h2⟩ := hb k'
      refine ⟨m1 + m2, ⟨_, h1⟩ * ⟨_, h2⟩, Ideal.mem_sup_left ?_, ?_⟩
      · rw [pow_two]; exact Ideal.mul_mem_mul (hmemP k m1 h1 hk) (hmemP k' m2 h2 hk')
      · push_cast; ring
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      exact ⟨0, algebraMap A S a, Ideal.mem_sup_right (Ideal.mem_map_of_mem _ ha), by simp⟩
  intro x hx
  obtain ⟨m, s, hs, e⟩ := hW (hK hx)
  obtain ⟨b, hb'⟩ : ∃ b : A, Ideal.Quotient.mk I b * φ r.1 ^ m = 1 := by
    obtain ⟨v, hv⟩ := (hr.pow m).exists_left_inv
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
    exact ⟨b, hv⟩
  have hsx : s = r ^ m * x := Subtype.ext (by push_cast; exact e)
  have h1 : 1 - algebraMap A S b * r ^ m ∈ P := by
    rw [RingHom.mem_ker, map_sub, map_one, map_mul, map_pow, AlgHom.commutes, Ideal.Quotient.algebraMap_eq]
    change 1 - Ideal.Quotient.mk I b * φ r.1 ^ m = 0
    rw [hb', sub_self]
  have hx' : x = algebraMap A S b * s + (1 - algebraMap A S b * r ^ m) * x := by rw [hsx]; ring
  rw [hx']
  refine L.add_mem (L.mul_mem_left _ hs) (Ideal.mem_sup_left ?_)
  rw [pow_two]; exact Ideal.mul_mem_mul h1 hx
end LateralTheory.E.FiniteChartSurjPf
