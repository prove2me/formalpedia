-- Prove2me | solution 1 for PaperI.Split.profile_convex_combo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:52:49.731433+00:00
-- url     : https://prove2.me/submissions/98f53ae1-a438-411f-98bb-d621522ad722

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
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
theorem _root_.solution (hq : 0 < G.q) :
    (∑ S ∈ Profiles G, ((nS G S : ℝ) / (G.q : ℝ))) = 1 ∧
    (∀ e, kappa G e = ∑ S ∈ Profiles G, ((nS G S : ℝ) / (G.q : ℝ)) * kappaS G S e) := by
  constructor;
  · rw [ ← Finset.sum_div, div_eq_iff ] <;> norm_cast;
    · simp +decide [ Split.q, Split.nS ];
      rw [ ← Finset.card_biUnion ];
      · congr with v ; simp +decide [ Split.Profiles ];
      · exact fun x hx y hy hxy => Finset.disjoint_left.mpr fun v hvx hvy => hxy <| by aesop;
    · omega;
  · intro e;
    -- By definition of $kappa$, we can rewrite the left-hand side as a sum over active vertices.
    have h_kappa_sum : G.kappa e = ∑ v ∈ Finset.univ.filter (fun v => 2 ≤ (G.N v).card ∧ e.val.1 ∈ G.N v ∧ e.val.2 ∈ G.N v), (1 : ℝ) / ((G.N v).card - 1) := by
      unfold Split.kappa;
      congr 1 with v ; simp +decide [ Finset.mem_filter ];
      exact fun h1 h2 => Finset.one_lt_card.2 ⟨ _, h1, _, h2, e.2.ne ⟩;
    -- By definition of $nS$, we can rewrite the right-hand side as a sum over profiles.
    have h_nS_sum : ∑ v ∈ Finset.univ.filter (fun v => 2 ≤ (G.N v).card ∧ e.val.1 ∈ G.N v ∧ e.val.2 ∈ G.N v), (1 : ℝ) / ((G.N v).card - 1) = ∑ S ∈ G.Profiles, ∑ v ∈ Finset.univ.filter (fun v => 2 ≤ (G.N v).card ∧ G.N v = S ∧ e.val.1 ∈ S ∧ e.val.2 ∈ S), (1 : ℝ) / ((S.card : ℝ) - 1) := by
      rw [ Finset.sum_sigma' ];
      refine' Finset.sum_bij ( fun v hv => ⟨ G.N v, v ⟩ ) _ _ _ _ <;> simp_all +decide [ Finset.mem_filter, Finset.mem_powerset ];
      · exact fun v hv₁ hv₂ hv₃ => Finset.mem_filter.mpr ⟨ Finset.mem_powerset.mpr ( Finset.subset_univ _ ), hv₁ ⟩;
      · grind;
    convert h_nS_sum using 2;
    unfold Split.kappaS Split.aS Split.nS;
    split_ifs <;> simp_all +decide [ ← mul_assoc, ne_of_gt hq ]
end PaperI.Split
