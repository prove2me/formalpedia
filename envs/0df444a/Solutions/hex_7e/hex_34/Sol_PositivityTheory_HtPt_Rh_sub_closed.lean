-- Prove2me | solution 1 for PositivityTheory.HtPt.Rh.sub_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:02:20.11272+00:00
-- url     : https://prove2.me/submissions/14b9c60d-eed1-42a5-a48d-df0b1cd11523

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_57.hex_6a.Def_ReciprocityTheory_DualLattices_MemDualLat
import Definitions.hex_5a.hex_4a.Def_ReciprocityTheory_DualLattices_MemSupOfRestrictToSubgroupMemSq
import Definitions.hex_59.hex_f9.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_EqOfProdEq
import Definitions.hex_1b.hex_2d.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TensorSpanLe
import Theorems.hex_c7.hex_8e.Thm_PositivityTheory_HtPt_Rh_pull_eq
import Theorems.hex_60.hex_b7.Thm_ReciprocityTheory_PGsh_L2_exists_coset_basis
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_9e.hex_80.Thm_ReciprocityTheory_PGsh_L2_mem_map_comap_pullbackQuotient


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rh
open scoped TensorProduct Kronecker
namespace PositivityTheory.HtPt.Rh
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R → v (p : C) < 1 → ∀ (N : Type) [AddCommGroup N] [Fintype N] [DecidableEq N], ∀ AA : HopfOrder (C := C) R N, ∀ (N' : Type) [AddCommGroup N'] [Fintype N'] [DecidableEq N'], ∀ (A' : HopfOrder (C := C) R N') (j : N →+ N'), (∀ g ∈ A'.carrier, (fun x => g (j x)) ∈ AA.carrier) → (∀ g ∈ AA.carrier, (∀ k ∈ j.ker, g k = 0) → g ∈ (augIdeal A'.carrier).map (LinearMap.funLeft R C (j : N → N')) * AA.carrier) → A'.carrier.map (LinearMap.funLeft R C (j : N → N')) = invFun AA.carrier j.ker := by
  intro p _ C _ _ _ v R _ _ hv _ N _ _ _ AA N' _ _ _ A' j h1 hker
  classical
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    refine ⟨h1 g hg, fun x k hk => ?_⟩
    change g (j (x + k)) = g (j x)
    rw [map_add, AddMonoidHom.mem_ker.1 hk, add_zero]
  have : Fintype (N ⧸ j.ker) := Fintype.ofFinite _
  obtain ⟨-, ⟨AQ, hAQ⟩, -⟩ := h2 C R v hv N j.ker AA
  obtain ⟨f, hf, hfree⟩ := exists_coset_basis hv AA j.ker
  rw [← hAQ] at hfree
  let J := (augIdeal A'.carrier).map
    (LinearMap.funLeft R C (QuotientAddGroup.kerLift j : N ⧸ j.ker → N')) * AQ.carrier
  have hi1 : ∀ g ∈ A'.carrier, (fun x => g (QuotientAddGroup.kerLift j x)) ∈ AQ.carrier := by
    intro g hg
    rw [hAQ]
    exact h1 g hg
  have hJ : J ≤ AQ.carrier := by
    refine Submodule.mul_le.2 ?_
    rintro _ ⟨g, hg, rfl⟩ c hc
    exact AQ.mul_mem _ _ (hi1 g hg.1) hc
  have hco : ∀ g ∈ (augIdeal A'.carrier).map (LinearMap.funLeft R C (j : N → N')) * AA.carrier,
      ∃ b : j.ker → (N ⧸ j.ker → C), (∀ k, b k ∈ J) ∧
        g = ∑ k, pullQ (R := R) j.ker (b k) * f k := by
    intro g hg
    refine Submodule.mul_induction_on hg ?_ ?_
    · rintro _ ⟨g, hg, rfl⟩ c hc
      obtain ⟨b, ⟨hb, rfl⟩, -⟩ := hfree c hc
      choose b' hb' e using hb
      refine ⟨fun k => _ * b' k, fun k => Submodule.mul_mem_mul ⟨g, hg, rfl⟩ (hb' k), ?_⟩
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← e k, ← mul_assoc]
      rfl
    · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      refine ⟨a + b, fun k => J.add_mem (ha k) (hb k), ?_⟩
      simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  have hmain := pull_eq hv.hom_inj AQ A' (QuotientAddGroup.kerLift j) hi1 (by
    intro g hg hg0
    have hg' : pullQ (R := R) j.ker g ∈ AA.carrier := by rw [hAQ] at hg; exact hg
    have hm := AA.mul_mem _ _ hg' (hf 0)
    obtain ⟨b, hb, e⟩ := hco _ (hker _ hm fun k hk => by
      change g (k : N ⧸ j.ker) * _ = 0
      rw [(QuotientAddGroup.eq_zero_iff _).2 hk, hg0, zero_mul])
    have hu := (hfree _ hm).unique
      (y₁ := fun k => pullQ (R := R) j.ker (b k))
      (y₂ := fun k => if k = 0 then pullQ (R := R) j.ker g else 0)
      ⟨fun k => ⟨_, hJ (hb k), rfl⟩, e⟩
      ⟨fun k => by
        by_cases hk : k = 0
        · rw [if_pos hk]; exact ⟨g, hg, rfl⟩
        · rw [if_neg hk]; exact Submodule.zero_mem _, by simp⟩
    have h0 := congrFun hu 0
    rw [if_pos rfl] at h0
    have : b 0 = g := by
      funext q
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      exact congrFun h0 x
    exact this ▸ hb 0)
  intro g hg
  obtain ⟨g', hg', rfl⟩ := mem_map_comap_pullbackQuotient AA j.ker hg.1 fun x k => hg.2 x k k.2
  rw [← hAQ] at hg'
  obtain ⟨a, ha, rfl⟩ := hmain hg'
  exact ⟨a, ha, rfl⟩
end PositivityTheory.HtPt.Rh
