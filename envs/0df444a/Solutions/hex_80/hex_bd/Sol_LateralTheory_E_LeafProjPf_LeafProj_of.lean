-- Prove2me | solution 1 for LateralTheory.E.LeafProjPf.LeafProj_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:36:54.877915+00:00
-- url     : https://prove2.me/submissions/237fd8c5-4264-4093-ac81-d2aa9950d29d

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_b3.hex_eb.Def_Development_EtaleCohomology_EtaleSheaves_LeafProjPf
import Theorems.hex_df.hex_9c.Thm_LateralTheory_E_LeafProjPf_pull_cast
import Theorems.hex_8e.hex_12.Thm_LateralTheory_E_LeafProjPf_cast_zero
import Theorems.hex_a8.hex_fb.Thm_LateralTheory_E_LeafProjPf_pull_cpow
import Theorems.hex_4a.hex_e8.Thm_LateralTheory_E_LeafProjPf_inv_pb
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafProjPf
namespace LateralTheory.E.LeafProjPf
theorem _root_.solution (hNat : LateralTheory.E.t_E6Cut.LeafNat) : LateralTheory.E.t_E6Cut.LeafProj := by
  intro a1 a5 a7 a9 a10 d1 q _ i E N V V' hE s hs1 hs2
  have hN : DivisorNaturality := hNat a1 a5 a7 a9 a10
  have hP' : Inv q (pullback V' (PGL.pr (N + 1))) := inv_pb q (pullback.fst _ _) hE
  have term : ∀ {m k m' k' : ℤ} (x : Ht q E m k) (j : ℕ) (hn : m + 2 * (j : ℤ) = m') (hi : k + (j : ℤ) = k'),
      pull _ s _ _ (Ht.cast hn hi (cup q (pull _ (pullback.fst V' (PGL.pr (N + 1))) _ _ x)
        (cpow q (c1 q (pullback.snd V' (PGL.pr (N + 1)) ≫ PGL.line (N + 1))) j))) =
      Ht.cast hn hi (cup q (pull _ (pullback.fst V (PGL.pr N)) _ _ x)
        (cpow q (c1 q (pullback.snd V (PGL.pr N) ≫ PGL.line N)) j)) := by
    intro m k m' k' x j hn hi
    rw [pull_cast, (hN q).1, ← pull_comp, hs1, pull_cpow hN q s hP', (hN q).2.2.1 s _ hP', hs2]
  have key : ∀ n : ℤ, n < 2 * N → Function.Bijective (pull _ s (tw q i) n) := by
    intro n hn
    have hsub : Subsingleton (Ht q E (n - 2 * ((Fin.last N : Fin (N + 1)) : ℕ)) (i - ((Fin.last N : Fin (N + 1)) : ℕ))) :=
      (a9 (ZMod q) (tw q _)).1 E _ (by simp only [Fin.val_last]; omega)
    have h' : Function.Bijective (Phi q V' n i) := d1 q V' hE n i
    have h : Function.Bijective (Phi q V n i) := d1 q V hE n i
    have hcomp : ∀ a, pull _ s _ _ (Phi q V' n i a) = Phi q V n i (fun j => a j.castSucc) := by
      intro a
      simp only [Phi, map_sum]
      rw [Fin.sum_univ_castSucc]
      have hl : a (Fin.last N) = 0 := Subsingleton.elim _ _
      rw [hl, map_zero, map_zero, AddMonoidHom.zero_apply, cast_zero, map_zero, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact term _ _ _ _
    have hres : ∀ a b : (∀ j : Fin (N + 1), Ht q E (n - 2 * (j : ℕ)) (i - (j : ℕ))),
        (fun j : Fin N => a j.castSucc) = (fun j : Fin N => b j.castSucc) → a = b := by
      intro a b hab
      funext j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · exact Subsingleton.elim _ _
      · exact congrFun hab j
    constructor
    · intro x y hxy
      obtain ⟨a, rfl⟩ := h'.2 x
      obtain ⟨b, rfl⟩ := h'.2 y
      rw [hcomp, hcomp] at hxy
      rw [hres a b (h.1 hxy)]
    · intro y
      obtain ⟨b, rfl⟩ := h.2 y
      refine ⟨Phi q V' n i (Fin.lastCases (motive := fun j : Fin (N + 1) => Ht q E (n - 2 * (j : ℕ)) (i - (j : ℕ))) 0
        (fun j => b j)), ?_⟩
      rw [hcomp]
      congr 1
      funext j
      exact Fin.lastCases_castSucc _
  intro n
  exact ⟨fun hn => key n (by omega), fun hn => (key n hn).1⟩
end LateralTheory.E.LeafProjPf
