-- Prove2me | solution 1 for PaperI.Split.ofEquiv.nu3star_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:01:59.924689+00:00
-- url     : https://prove2.me/submissions/5396260a-885f-4078-94f4-8d06023614ab

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Theorems.hex_7e.hex_a1.Thm_PaperI_isFracTrianglePacking_zero
public import Theorems.hex_4d.hex_5a.Thm_PaperI_le_fracPackingNumber
public import Theorems.hex_c0.hex_21.Thm_PaperI_Split_ofEquiv_edgeMap_mem
public import Theorems.hex_ce.hex_d0.Thm_PaperI_Split_ofEquiv_edgeMap_surj
public import Theorems.hex_e7.hex_43.Thm_PaperI_Split_ofEquiv_triMap_mem
public import Theorems.hex_4f.hex_a3.Thm_PaperI_Split_ofEquiv_triMap_injective
public import Theorems.hex_23.hex_03.Thm_PaperI_Split_ofEquiv_triMap_surj
public import Theorems.hex_89.hex_ac.Thm_PaperI_Split_ofEquiv_edgeMap_mem_edgesIn_iff
public import Theorems.hex_fc.hex_db.Thm_ErdosPaperI_FiniteLP_toE_apply
public import Theorems.hex_d5.hex_db.Thm_PaperI_Split_nu3star_ge_of_feasible
public import Theorems.hex_39.hex_f9.Thm_PaperI_Split_packingValues_nonempty
attribute [local simp] ErdosPaperI.FiniteLP.toE_apply



set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {p m : ℕ} (E : Fin p ⊕ Fin m ≃ V)
variable {G E}
variable (hcl : ∀ i j : Fin p, i ≠ j → G.Adj (E (Sum.inl i)) (E (Sum.inl j)))
variable (hind : ∀ a b : Fin m, ¬ G.Adj (E (Sum.inr a)) (E (Sum.inr b)))
open PaperI.Split PaperI.Split.ofEquiv
include hcl hind
namespace PaperI.Split.ofEquiv
theorem _root_.solution : (Split.ofEquiv G E).nu3star = fracPackingNumber G := by
  apply le_antisymm
  · refine csSup_le (Split.packingValues_nonempty _) ?_
    rintro _ ⟨w, hw, rfl⟩
    set w' : Finset V → ℝ :=
      fun t => ∑ T ∈ univ.filter (fun T => triMap G E T = t), w T with hw'
    have hval : ∑ t ∈ G.cliqueFinset 3, w' t = ∑ T, w T :=
      Finset.sum_fiberwise_of_maps_to (fun T _ => triMap_mem hcl T) w
    have hpack : IsFracTrianglePacking G w' := by
      refine ⟨fun t => sum_nonneg fun T _ => hw.1 T, fun e he => ?_⟩
      obtain ⟨e₀, rfl⟩ := edgeMap_surj hind he
      have hsum : ∑ t ∈ G.cliqueFinset 3 with edgeMap G E e₀ ∈ edgesIn G t, w' t
          = ∑ T ∈ univ.filter (fun T => edgeMap G E e₀ ∈ edgesIn G (triMap G E T)), w T := by
        have hfib : ∀ t, (if edgeMap G E e₀ ∈ edgesIn G t then w' t else 0) =
            ∑ T ∈ univ with triMap G E T = t,
              (if edgeMap G E e₀ ∈ edgesIn G (triMap G E T) then w T else 0) := by
          intro t
          split_ifs with hP
          · exact sum_congr rfl fun T hT => by rw [(mem_filter.mp hT).2, if_pos hP]
          · exact (sum_eq_zero fun T hT => by rw [(mem_filter.mp hT).2, if_neg hP]).symm
        rw [sum_filter, sum_congr rfl fun t _ => hfib t,
          Finset.sum_fiberwise_of_maps_to (fun T _ => triMap_mem hcl T), ← sum_filter]
      rw [hsum]
      refine le_trans (le_of_eq ?_) (hw.2 e₀)
      refine sum_congr ?_ fun _ _ => rfl
      ext T
      simp only [mem_filter, mem_univ, true_and, edgeMap_mem_edgesIn_iff hcl]
    rw [← hval]
    exact le_fracPackingNumber G hpack
  · refine csSup_le ⟨0, fun _ => 0, isFracTrianglePacking_zero G, by simp⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    have himg : G.cliqueFinset 3 = univ.image (triMap G E) := by
      ext t
      constructor
      · intro ht
        obtain ⟨T, rfl⟩ := triMap_surj hind ht
        exact mem_image_of_mem _ (mem_univ _)
      · intro ht
        obtain ⟨T, -, rfl⟩ := mem_image.mp ht
        exact triMap_mem hcl T
    have hval : ∑ T, w (triMap G E T) = ∑ t ∈ G.cliqueFinset 3, w t := by
      rw [himg, sum_image fun T _ T' _ h => triMap_injective h]
    rw [← hval]
    refine Split.nu3star_ge_of_feasible _ ⟨fun T => hw.1 _, fun e₀ => ?_⟩
    calc ∑ T ∈ univ.filter (fun T => (Split.ofEquiv G E).edgeMem e₀ T), w (triMap G E T)
        = ∑ t ∈ (univ.filter (fun T => (Split.ofEquiv G E).edgeMem e₀ T)).image (triMap G E),
            w t := (sum_image fun T _ T' _ h => triMap_injective h).symm
      _ ≤ ∑ t ∈ G.cliqueFinset 3 with edgeMap G E e₀ ∈ edgesIn G t, w t := by
          refine sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun t _ _ => hw.1 t
          obtain ⟨T, hT, rfl⟩ := mem_image.mp ht
          exact mem_filter.mpr ⟨triMap_mem hcl T,
            (edgeMap_mem_edgesIn_iff hcl e₀ T).mpr (mem_filter.mp hT).2⟩
      _ ≤ 1 := hw.2 _ (edgeMap_mem hcl e₀)
end PaperI.Split.ofEquiv
