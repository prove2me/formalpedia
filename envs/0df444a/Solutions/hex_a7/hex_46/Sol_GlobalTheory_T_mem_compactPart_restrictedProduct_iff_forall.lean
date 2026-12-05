-- Prove2me | solution 1 for GlobalTheory.T.mem_compactPart_restrictedProduct_iff_forall
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:13:35.218635+00:00
-- url     : https://prove2.me/submissions/0e005cae-0cdb-4fa2-bb56-d87568480dd3

import Mathlib
import Definitions.hex_91.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompactPartRestrictedProductIffForall
import Definitions.hex_1c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceFiniteAdeleRing
import Definitions.hex_da.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwOrbEqFinsumTwTerm
import Definitions.hex_ab.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompactPartRestrictedProductIffForallStatement
import Theorems.hex_b7.hex_3f.Thm_GlobalTheory_CptPartRestr_isClosed_setOf_forall_mem
import Theorems.hex_3b.hex_1a.Thm_GlobalTheory_CptPartRestr_mem_cptPart_iff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.CptPartRestr
open Set
open scoped Pointwise
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
section Restr
variable {X V : Type} {Y : V → Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X]
  [∀ v, Group (Y v)] [∀ v, TopologicalSpace (Y v)] [∀ v, IsTopologicalGroup (Y v)] [∀ v, T2Space (Y v)]
  {pf : ∀ v, X →* Y v} {K : ∀ v, Subgroup (Y v)}
theorem isCompact_setOf_forall_mem (hX : GlobalTheory.RestrMeas.IsRestrGroup (GlobalTheory.RestrMeas.noArch X) pf K)
    (S : Finset V) : ∀ C : ∀ v, Set (Y v), (∀ v, IsCompact (C v)) → (∀ v ∉ S, C v ⊆ K v) →
      IsCompact {z : X | ∀ v, pf v z ∈ C v} := by
  induction S using Finset.induction_on with
  | empty =>
    intro C hC hCK
    have hKg := hX.isCompact_level (fun e => e.elim) (fun e => e.elim)
    exact hKg.of_isClosed_subset (isClosed_setOf_forall_mem hX C hC)
      fun z hz => ⟨fun e => e.elim, fun v => hCK v (Finset.notMem_empty v) (hz v)⟩
  | @insert v₀ S hv₀ ih =>
    intro C hC hCK
    obtain ⟨t, hcov⟩ := (hC v₀).elim_finite_subcover (fun c : C v₀ => (c : Y v₀) • (K v₀ : Set (Y v₀)))
      (fun c => (hX.isOpen_K v₀).smul _)
      (fun y hy => Set.mem_iUnion.2 ⟨⟨y, hy⟩, ⟨1, (K v₀).one_mem, by simp⟩⟩)
    set C' : ∀ v, Set (Y v) := Function.update C v₀ (K v₀ : Set (Y v₀)) with hC'def
    have hC' : ∀ v, IsCompact (C' v) := by
      intro v
      by_cases h : v = v₀
      · subst h; simp only [hC'def, Function.update_self]; exact hX.isCompact_K v
      · simp only [hC'def, Function.update_of_ne h]; exact hC v
    have hC'K : ∀ v ∉ S, C' v ⊆ K v := by
      intro v hv
      by_cases h : v = v₀
      · subst h; simp only [hC'def, Function.update_self]; exact subset_rfl
      · simp only [hC'def, Function.update_of_ne h]
        exact hCK v (by simp [h, hv])
    have hM' := ih C' hC' hC'K
    have hl : ∀ c : Y v₀, ∃ x : X, ∀ v, pf v x = Pi.mulSingle v₀ c v := by
      intro c
      have hev : ∀ᶠ v in cofinite, (Pi.mulSingle v₀ c : ∀ v, Y v) v ∈ K v := by
        rw [Filter.eventually_cofinite]
        refine (Set.finite_singleton v₀).subset fun v hv => ?_
        by_contra h
        exact hv (by rw [Pi.mulSingle_eq_of_ne h]; exact (K v).one_mem)
      obtain ⟨x, -, hx⟩ := hX.exists_eq (fun e => e.elim) _ hev
      exact ⟨x, hx⟩
    choose xc hxc using hl
    have hU : IsCompact (⋃ i ∈ t, xc (i : Y v₀) • {z : X | ∀ v, pf v z ∈ C' v}) :=
      t.isCompact_biUnion fun i _ => hM'.smul _
    refine hU.of_isClosed_subset (isClosed_setOf_forall_mem hX C hC) fun z hz => ?_
    obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.1 (hcov (hz v₀))
    obtain ⟨k, hk, hik⟩ := Set.mem_smul_set.1 hzi
    refine Set.mem_iUnion₂.2 ⟨i, hi, Set.mem_smul_set_iff_inv_smul_mem.2 fun v => ?_⟩
    rw [smul_eq_mul, map_mul, map_inv, hxc]
    by_cases h : v = v₀
    · subst h
      simp only [Pi.mulSingle_eq_same, hC'def, Function.update_self]
      rw [← hik, smul_eq_mul, inv_mul_cancel_left]
      exact hk
    · simp only [Pi.mulSingle_eq_of_ne h, inv_one, one_mul, hC'def, Function.update_of_ne h]
      exact hz v
end Restr
end GlobalTheory.CptPartRestr
end
end
section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.CptPartRestr
open Set
open scoped Pointwise
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
section Restr
variable {X V : Type} {Y : V → Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X]
  [∀ v, Group (Y v)] [∀ v, TopologicalSpace (Y v)] [∀ v, IsTopologicalGroup (Y v)] [∀ v, T2Space (Y v)]
  {pf : ∀ v, X →* Y v} {K : ∀ v, Subgroup (Y v)}
theorem isCompact_closure_zpowers_iff (hX : GlobalTheory.RestrMeas.IsRestrGroup (GlobalTheory.RestrMeas.noArch X) pf K) (x : X) :
    IsCompact (closure (Subgroup.zpowers x : Set X)) ↔
      ∀ v, IsCompact (closure (Subgroup.zpowers (pf v x) : Set (Y v))) := by
  constructor
  · intro h v
    have hi := h.image (hX.continuous_pf v)
    refine hi.of_isClosed_subset isClosed_closure (closure_minimal ?_ hi.isClosed)
    rintro _ ⟨n, rfl⟩
    exact ⟨x ^ n, subset_closure (Subgroup.zpow_mem_zpowers x n), map_zpow _ _ _⟩
  · intro h
    have hfin := Filter.eventually_cofinite.1 (hX.eventually_mem x)
    have hCK : ∀ v ∉ hfin.toFinset, closure (Subgroup.zpowers (pf v x) : Set (Y v)) ⊆ K v := by
      intro v hv
      rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at hv
      exact closure_minimal (fun y hy => Subgroup.zpowers_le.2 hv hy) (hX.isCompact_K v).isClosed
    have hM := isCompact_setOf_forall_mem hX hfin.toFinset _ h hCK
    refine hM.of_isClosed_subset isClosed_closure
      (closure_minimal ?_ (isClosed_setOf_forall_mem hX _ h))
    rintro _ ⟨n, rfl⟩ v
    rw [map_zpow]
    exact subset_closure (Subgroup.zpow_mem_zpowers _ n)
end Restr
end GlobalTheory.CptPartRestr
end
end
section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.CptPartRestr
open Set
open scoped Pointwise
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
theorem mem_cptPart_iff_forall : ∀ {X V : Type} {Y : V → Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X] [∀ v, Group (Y v)] [∀ v, TopologicalSpace (Y v)] [∀ v, IsTopologicalGroup (Y v)] [∀ v, T2Space (Y v)] (pf : ∀ v, X →* Y v) (K : ∀ v, Subgroup (Y v)), GlobalTheory.RestrMeas.IsRestrGroup (GlobalTheory.RestrMeas.noArch X) pf K → ∀ (T : Subgroup X) (Tv : ∀ v, Subgroup (Y v)), (∀ x, x ∈ T ↔ ∀ v, pf v x ∈ Tv v) → (∀ v, ∀ a ∈ Tv v, ∀ b ∈ Tv v, a * b = b * a) → ∀ x, x ∈ cptPart T ↔ ∀ v, pf v x ∈ cptPart (Tv v) := by
  intro X V Y _ _ _ _ _ _ _ _ pf K hX T Tv hT hTv x
  have hTc : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a := fun a ha b hb =>
    hX.ext _ _ (fun e => e.elim) fun v => by
      rw [map_mul, map_mul]; exact hTv v _ ((hT a).1 ha v) _ ((hT b).1 hb v)
  rw [mem_cptPart_iff T hTc, hT, isCompact_closure_zpowers_iff hX]
  simp only [mem_cptPart_iff _ (hTv _)]
  exact ⟨fun h v => ⟨h.1 v, h.2 v⟩, fun h => ⟨fun v => (h v).1, fun v => (h v).2⟩⟩
end GlobalTheory.CptPartRestr
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000
theorem solution : ∀ {X V : Type} {Y : V → Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X] [∀ v, Group (Y v)] [∀ v, TopologicalSpace (Y v)] [∀ v, IsTopologicalGroup (Y v)] [∀ v, T2Space (Y v)] (pf : ∀ v, X →* Y v) (K : ∀ v, Subgroup (Y v)), GlobalTheory.RestrMeas.IsRestrGroup (GlobalTheory.RestrMeas.noArch X) pf K → ∀ (T : Subgroup X) (Tv : ∀ v, Subgroup (Y v)), (∀ x, x ∈ T ↔ ∀ v, pf v x ∈ Tv v) → (∀ v, ∀ a ∈ Tv v, ∀ b ∈ Tv v, a * b = b * a) → ∀ x, x ∈ cptPart T ↔ ∀ v, pf v x ∈ cptPart (Tv v) := by
  first | exact @GlobalTheory.CptPartRestr.mem_cptPart_iff_forall | exact GlobalTheory.CptPartRestr.mem_cptPart_iff_forall | (intros; apply GlobalTheory.CptPartRestr.mem_cptPart_iff_forall <;> assumption)
