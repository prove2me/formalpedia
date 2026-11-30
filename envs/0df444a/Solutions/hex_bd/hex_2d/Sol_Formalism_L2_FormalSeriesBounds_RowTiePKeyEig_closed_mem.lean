-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePKeyEig.closed_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:38:36.952128+00:00
-- url     : https://prove2.me/submissions/e2dc9f10-e2ef-4b45-8aea-91200fbcb145

import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
import Definitions.hex_34.hex_e7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGmExLem
import Definitions.hex_55.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEigA
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePKeyEig
open RowTiePE0 RowTiePKey RowTiePProj
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {n d : ℕ} (K : KeyData C V O n d)
namespace Formalism.L2.FormalSeriesBounds.RowTiePKeyEig
theorem _root_.solution {A : ℕ → Matrix (Fin n) (Fin n) C} {B : Matrix (Fin n) (Fin n) C} (hA : ∀ k, A k ∈ Acl K)
    (h : MT V A B) : B ∈ Acl K := by
  have hA' : ∀ k : ℕ, ∃ m : O, ∀ i j, V.Ge k (A k i j - (K.P * K.ρ m) i j) := by
    intro k
    obtain ⟨s, hs⟩ := hA k
    have hN : ∀ i j, ∃ n0 : ℕ, ∀ m ≥ n0, V.Ge k (A k i j - (K.P * K.ρ (s m)) i j) :=
      fun i j => hs i j k
    choose N hN using hN
    refine ⟨s (Finset.univ.sup fun p : Fin n × Fin n => N p.1 p.2), fun i j => hN i j _ ?_⟩
    exact Finset.le_sup (f := fun p : Fin n × Fin n => N p.1 p.2) (Finset.mem_univ (i, j))
  choose t ht using hA'
  refine ⟨t, fun i j w => ?_⟩
  obtain ⟨n0, hn0⟩ := h i j w
  refine ⟨max n0 ⌈w⌉₊, fun k hk => ?_⟩
  have h1 : V.Ge w (B i j - A k i j) := hn0 k (le_of_max_le_left hk)
  have h2 : V.Ge k (A k i j - (K.P * K.ρ (t k)) i j) := ht k i j
  have h2' : (w : WithTop ℝ) ≤ V.v (A k i j - (K.P * K.ρ (t k)) i j) :=
    le_trans (WithTop.coe_le_coe.mpr
      ((Nat.le_ceil w).trans (by exact_mod_cast le_of_max_le_right hk))) h2
  show (w : WithTop ℝ) ≤ V.v (B i j - (K.P * K.ρ (t k)) i j)
  have e : B i j - (K.P * K.ρ (t k)) i j =
      (B i j - A k i j) + (A k i j - (K.P * K.ρ (t k)) i j) := by ring
  rw [e]
  exact le_trans (le_min h1 h2') (V.v.map_add _ _)
end Formalism.L2.FormalSeriesBounds.RowTiePKeyEig
