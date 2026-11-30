-- Prove2me | solution 1 for PaperI.Split.crossEdge_load_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:52:32.570588+00:00
-- url     : https://prove2.me/submissions/3e2fba21-f53a-44bc-ae62-cc163de29f3b

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Theorems.hex_4c.hex_23.Thm_PaperI_Split_lambdaE_le_one
public import Theorems.hex_fc.hex_db.Thm_ErdosPaperI_FiniteLP_toE_apply
attribute [local simp] ErdosPaperI.FiniteLP.toE_apply



set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
open PaperI.Split
variable (G : Split)
namespace PaperI.Split
theorem _root_.solution (e : {e : G.ι × Fin G.p // e.2 ∈ G.N e.1}) :
    (∑ T ∈ Finset.univ.filter (fun T => edgeMem G (Sum.inr e) T), w1 G T) ≤ 1 := by
  set_option backward.isDefEq.respectTransparency false in
  rcases e with ⟨ ⟨ v, x ⟩, hx ⟩;
  -- Set `d := (G.N v).card`.
  set d := (G.N v).card;
  -- Termwise bound: each such term is `≤ if (v = w ∧ (x = y ∨ x = z)) then 1/((d:ℝ)-1) else 0`.
  have h_term_bound : ∀ T, edgeMem G (Sum.inr ⟨(v, x), hx⟩) T → w1 G T ≤ if edgeMem G (Sum.inr ⟨(v, x), hx⟩) T then 1 / (d - 1 : ℝ) else 0 := by
    intro T hT;
    rcases T with ( ⟨ ⟨ i, j, k ⟩, hij, hjk ⟩ | ⟨ ⟨ w, y, z ⟩, hyz, hy, hz ⟩ ) <;> simp_all +decide [ Split.w1 ];
    · exact Finset.card_pos.mpr ⟨ x, hx ⟩;
    · rcases hT with ⟨ rfl, rfl | rfl ⟩ <;> simp_all +decide;
      · exact mul_le_of_le_one_left ( inv_nonneg.mpr ( sub_nonneg.mpr ( Nat.one_le_cast.mpr ( Finset.card_pos.mpr ⟨ x, hy ⟩ ) ) ) ) ( Split.lambdaE_le_one _ _ );
      · exact mul_le_of_le_one_left ( inv_nonneg.mpr ( sub_nonneg.mpr ( Nat.one_le_cast.mpr ( Finset.card_pos.mpr ⟨ y, hy ⟩ ) ) ) ) ( Split.lambdaE_le_one G ⟨ ( y, x ), hyz ⟩ );
  -- So the mixed part `≤ ∑ t ∈ S, 1/((d:ℝ)-1)` where `S := Finset.univ.filter (fun t => v = t.val.1 ∧ (x = t.val.2.1 ∨ x = t.val.2.2))`.
  have h_sum_bound : (∑ T ∈ Finset.univ.filter (fun T => edgeMem G (Sum.inr ⟨(v, x), hx⟩) T), w1 G T) ≤ (Finset.univ.filter (fun t : {t : G.ι × Fin G.p × Fin G.p // t.2.1 < t.2.2 ∧ t.2.1 ∈ G.N t.1 ∧ t.2.2 ∈ G.N t.1} => v = t.val.1 ∧ (x = t.val.2.1 ∨ x = t.val.2.2))).card / (d - 1 : ℝ) := by
    refine' le_trans ( Finset.sum_le_sum fun T hT => h_term_bound T <| Finset.mem_filter.mp hT |>.2 ) _;
    simp +decide [ div_eq_mul_inv, Finset.sum_ite ];
    rw [ Finset.filter_true_of_mem ];
    · rw [ show ( Finset.univ.filter fun T : G.Triangle => G.edgeMem ( Sum.inr ⟨ ( v, x ), hx ⟩ ) T ) = Finset.image ( fun t : { t : G.ι × Fin G.p × Fin G.p // t.2.1 < t.2.2 ∧ t.2.1 ∈ G.N t.1 ∧ t.2.2 ∈ G.N t.1 } => Sum.inr t ) ( Finset.univ.filter fun t : { t : G.ι × Fin G.p × Fin G.p // t.2.1 < t.2.2 ∧ t.2.1 ∈ G.N t.1 ∧ t.2.2 ∈ G.N t.1 } => v = t.val.1 ∧ ( x = t.val.2.1 ∨ x = t.val.2.2 ) ) from ?_ ];
      · rw [ Finset.card_image_of_injective _ fun a b h => by aesop ];
      · ext T; cases T <;> simp +decide [ Split.edgeMem ] ;
    · aesop;
  refine le_trans h_sum_bound ?_;
  refine' div_le_one_of_le₀ _ _;
  · -- Define an injection from `S` into `(G.N v).erase x`.
    have h_inj : Finset.card (Finset.image (fun t : {t : G.ι × Fin G.p × Fin G.p // t.2.1 < t.2.2 ∧ t.2.1 ∈ G.N t.1 ∧ t.2.2 ∈ G.N t.1} => if x = t.val.2.1 then t.val.2.2 else t.val.2.1) (Finset.univ.filter (fun t : {t : G.ι × Fin G.p × Fin G.p // t.2.1 < t.2.2 ∧ t.2.1 ∈ G.N t.1 ∧ t.2.2 ∈ G.N t.1} => v = t.val.1 ∧ (x = t.val.2.1 ∨ x = t.val.2.2)))) ≤ d - 1 := by
      refine' le_trans ( Finset.card_le_card _ ) _;
      exact Finset.erase ( G.N v ) x;
      · grind;
      · rw [ Finset.card_erase_of_mem hx ];
    rw [ Finset.card_image_of_injOn ] at h_inj;
    · exact le_trans ( Nat.cast_le.mpr h_inj ) ( by rw [ Nat.cast_pred ( Finset.card_pos.mpr ⟨ x, hx ⟩ ) ] );
    · intro t ht t' ht' h_eq;
      grind;
  · exact sub_nonneg_of_le ( mod_cast Finset.card_pos.mpr ⟨ x, hx ⟩ )
end PaperI.Split
