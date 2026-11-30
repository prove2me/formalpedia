-- Prove2me | solution 1 for Erdos274.exists_prime_of_minimal_normal_section
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:24:48.302546+00:00
-- url     : https://prove2.me/submissions/5efa5821-8ea5-45ed-ad50-28432682d31f

module
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Order.Preorder.Finite
public import Definitions.hex_0a.hex_b9.Def_Erdos274_FiniteGroup_MinimalNormal
public import Theorems.hex_c2.hex_41.Thm_Erdos274_minimal_normal_is_elementary_abelian

set_option autoImplicit true
@[expose] public section
public section
open scoped IsMulCommutative
open Erdos274
namespace Erdos274
theorem _root_.solution {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] {N V : Subgroup G} [N.Normal] (hVn : V.Normal) (hNV : N < V)
    (hmin : ∀ V' : Subgroup G, V'.Normal → N < V' → V' ≤ V → V' = V) :
    ∃ q, q.Prime ∧ (∀ v ∈ V, v ^ q ∈ N) ∧
      ∀ v ∈ V, ∀ w ∈ V, (v : G ⧸ N) * w = w * v := by
  -- `V/N` is minimal normal in `G/N`
  set A₀ := V.map (QuotientGroup.mk' N) with hA₀
  have hA₀n : A₀.Normal := Subgroup.Normal.map hVn _ (QuotientGroup.mk'_surjective N)
  have hA₀ne : A₀ ≠ ⊥ := by
    rw [hA₀, Ne, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    exact fun h ↦ hNV.not_ge h
  have hA₀min : ∀ N' : Subgroup (G ⧸ N), N'.Normal → N' ≠ ⊥ → N' ≤ A₀ → N' = A₀ := by
    intro N' hN'n hN'ne hN'le
    set V' := N'.comap (QuotientGroup.mk' N) with hV'
    have hV'n : V'.Normal := Subgroup.Normal.comap hN'n _
    have hNV' : N ≤ V' := by
      intro n hn
      rw [hV', Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff n).mpr hn]
      exact N'.one_mem
    have hV'V : V' ≤ V := by
      calc V' ≤ A₀.comap (QuotientGroup.mk' N) := Subgroup.comap_mono hN'le
        _ = V ⊔ N := by rw [hA₀, Subgroup.comap_map_eq, QuotientGroup.ker_mk']
        _ = V := sup_eq_left.mpr hNV.le
    have hNV'ne : N ≠ V' := by
      intro h
      apply hN'ne
      rw [← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) N',
        ← hV', ← h, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    have hVV' : V' = V := hmin V' hV'n (lt_of_le_of_ne hNV' hNV'ne) hV'V
    rw [hA₀, ← hVV', hV',
      Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N)]
  obtain ⟨q, a, hq, -, -, hcomm, hexp⟩ := minimal_normal_is_elementary_abelian hA₀n hA₀ne hA₀min
  have hmkV : ∀ v ∈ V, ((v : G ⧸ N)) ∈ A₀ := fun v hv ↦ Subgroup.mem_map_of_mem _ hv
  refine ⟨q, hq, fun v hv ↦ ?_, fun v hv w hw ↦ ?_⟩
  · have h := congrArg Subtype.val (hexp ⟨_, hmkV v hv⟩)
    simp only [SubgroupClass.coe_pow, OneMemClass.coe_one] at h
    rw [← QuotientGroup.mk_pow] at h
    exact (QuotientGroup.eq_one_iff _).mp h
  · exact congrArg Subtype.val (hcomm.is_comm.comm ⟨_, hmkV v hv⟩ ⟨_, hmkV w hw⟩)
end Erdos274
