-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NatCoh.exact_hi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:58:29.188682+00:00
-- url     : https://prove2.me/submissions/0f6cd3ef-7d68-4788-86ee-3c008bd8f0b1

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_71.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainDegreeZeroSubsingleton
import Theorems.hex_d4.hex_f7.Thm_GlobalTheory_CompanionTheory_NatCoh_ini_E
import Theorems.hex_0a.hex_93.Thm_GlobalTheory_CompanionTheory_NatCoh_len_E
import Theorems.hex_45.hex_d8.Thm_GlobalTheory_CompanionTheory_NatCoh_E_surj
import Theorems.hex_bd.hex_61.Thm_GlobalTheory_CompanionTheory_NatCoh_gp_zero
import Theorems.hex_0d.hex_ab.Thm_GlobalTheory_CompanionTheory_NatCoh_gp_add
import Theorems.hex_2a.hex_fb.Thm_GlobalTheory_CompanionTheory_NatCoh_dp_add
import Theorems.hex_79.hex_b0.Thm_GlobalTheory_CompanionTheory_NatCoh_dp_zsmul
import Theorems.hex_0c.hex_4b.Thm_GlobalTheory_CompanionTheory_NatCoh_dp_map
import Theorems.hex_47.hex_bc.Thm_GlobalTheory_CompanionTheory_NatCoh_dp_EE
import Theorems.hex_a5.hex_10.Thm_GlobalTheory_CompanionTheory_NatCoh_d_EE
import Theorems.hex_00.hex_25.Thm_GlobalTheory_CompanionTheory_NatCoh_rel
import Theorems.hex_f4.hex_59.Thm_GlobalTheory_CompanionTheory_NatCoh_cocycle_zero
import Theorems.hex_f3.hex_16.Thm_GlobalTheory_CatH_DSq_d_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' v u v' u' v'' u''
open GlobalTheory.CatH (face toLast)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NatCoh
variable {R : Type} [CommRing R] (N : Mn ⥤ ModuleCat.{w} R)
namespace GlobalTheory.CompanionTheory.NatCoh
theorem _root_.solution {p : ℕ} (f : Ch (p + 2) → Vv N) (hf : d N (p + 2) (f : Cn N (p + 2)) = 0) :
    ∃ z : Ch (p + 1) → Vv N, ∀ t : Ch (p + 2), (d N (p + 1) (z : Cn N (p + 1)) t : Vv N) = f t := by
  set w : Ch p → Vv N := fun m => f (E 0 (E 0 m)) with hw
  set u : Ch (p + 1) → Vv N := fun x => f (E 1 x) with hu
  set v : Ch (p + 1) → Vv N := fun x => f (E 0 x) with hv
  let z : Ch (p + 1) → Vv N := fun s =>
    (-1 : ℤ) ^ (p + 1) • Pp N (fun i => u (E i (face (Fin.last (p + 1)) s))) (len s) +
      (-1 : ℤ) ^ p • gp N (len s) (w (face (Fin.last (p + 1)) s))
  have hz : ∀ a m, z (E a m) = (-1 : ℤ) ^ (p + 1) • Pp N (fun i => u (E i m)) a + (-1 : ℤ) ^ p • gp N a (w m) := by
    intro a m
    simp only [z, len_E, ini_E]
  have hz0 : (fun x => z (E 0 x)) = fun x => (-1 : ℤ) ^ p • w x := by
    funext x
    rw [hz]
    simp [Pp, gp_zero]
  have hz1 : (fun x => z (E 1 x)) = fun x => (-1 : ℤ) ^ (p + 1) • u (E 0 x) + (-1 : ℤ) ^ p • gp N 1 (w x) := by
    funext x
    rw [hz]
    simp [Pp]
  have hR0 : ∀ a m, dp N w (E a m) + (-1 : ℤ) ^ (p + 1) • f (E 0 (E a m)) = 0 := by
    intro a m
    have h := rel N f hf 0 0 (E a m)
    have h2 := dp_EE N v a 0 m
    simp only [Nat.add_zero, gp_zero] at h h2
    rw [pow_succ (-1 : ℤ) (p + 2), mul_neg_one, neg_smul, add_neg_cancel_right] at h
    exact h2.symm.trans h
  have hs0 : ∀ a m, (d N (p + 1) (z : Cn N (p + 1)) (E 0 (E a m)) : Vv N) = v (E a m) := by
    intro a m
    have h := hR0 a m
    change dp N w (E a m) + (-1 : ℤ) ^ (p + 1) • v (E a m) = 0 at h
    rw [d_EE, hz0, dp_zsmul]
    simp only [Nat.add_zero, gp_zero]
    rcases neg_one_pow_eq_or ℤ p with hp | hp <;> simp only [pow_succ, hp] at h ⊢
    · linear_combination (norm := module) h
    · linear_combination (norm := module) (-1 : ℤ) • h
  have hs1 : ∀ a m, (d N (p + 1) (z : Cn N (p + 1)) (E 1 (E a m)) : Vv N) = u (E a m) := by
    intro a m
    have hd : dp N (fun x => z (E 1 x)) (E a m) = (-1 : ℤ) ^ (p + 1) • dp N (fun x => u (E 0 x)) (E a m) +
        (-1 : ℤ) ^ p • gp N 1 (dp N w (E a m)) := by
      rw [hz1, dp_add, dp_zsmul, dp_zsmul, dp_map]
    have h0 : dp N w (E a m) + (-1 : ℤ) ^ (p + 1) • v (E a m) = 0 := hR0 a m
    have hG : gp N 1 (dp N w (E a m)) + (-1 : ℤ) ^ (p + 1) • gp N 1 (v (E a m)) = 0 := by
      have := congrArg (gp N 1) h0
      simpa only [map_add, map_zsmul, map_zero] using this
    have h1 : dp N u (E 0 (E a m)) + (-1 : ℤ) ^ (p + 2) • u (E a m) + (-1 : ℤ) ^ (p + 3) • gp N 1 (v (E a m)) = 0 :=
      rel N f hf 0 1 (E a m)
    have hB : dp N u (E 0 (E a m)) = dp N (fun x => u (E 0 x)) (E a m) + (-1 : ℤ) ^ (p + 1) • u (E a m) :=
      dp_EE N u a 0 m
    have hP : Pp N (fun i => u (E i m)) (a + 1) = gp N 1 (Pp N (fun i => u (E i m)) a) + u (E a m) := rfl
    rw [d_EE, hd, hz (a + 1) m, hz a m, hP, gp_add N a 1 (w m)]
    simp only [map_add, map_zsmul]
    rcases neg_one_pow_eq_or ℤ p with hp | hp <;> simp only [pow_succ, hp] at hG h1 hB ⊢
    · linear_combination (norm := module) hB - h1 + hG
    · linear_combination (norm := module) h1 - hB - hG
  refine ⟨z, fun t => ?_⟩
  let Dz : Ch (p + 2) → Vv N := d N (p + 1) (z : Cn N (p + 1))
  let e : Ch (p + 2) → Vv N := fun t => f t - Dz t
  have he : d N (p + 2) (e : Cn N (p + 2)) = 0 := by
    let fC : Cn N (p + 2) := f
    have : (e : Cn N (p + 2)) = fC - d N (p + 1) (z : Cn N (p + 1)) := rfl
    rw [this, map_sub]
    have hf' : d N (p + 2) fC = 0 := hf
    rw [hf', d_d, sub_zero]
  have h0 : ∀ k, e (E 0 k) = 0 := by
    intro k
    rw [← E_surj k]
    have : Dz (E 0 (E (len k) (face (Fin.last (p + 1)) k))) = f (E 0 (E (len k) (face (Fin.last (p + 1)) k))) := hs0 _ _
    exact sub_eq_zero.2 this.symm
  have h1 : ∀ k, e (E 1 k) = 0 := by
    intro k
    rw [← E_surj k]
    have : Dz (E 1 (E (len k) (face (Fin.last (p + 1)) k))) = f (E 1 (E (len k) (face (Fin.last (p + 1)) k))) := hs1 _ _
    exact sub_eq_zero.2 this.symm
  have h2 : f t - Dz t = 0 := cocycle_zero N e he h0 h1 t
  exact (sub_eq_zero.1 h2).symm
end GlobalTheory.CompanionTheory.NatCoh
