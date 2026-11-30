-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowerEnd.exists_primitive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:00:44.936901+00:00
-- url     : https://prove2.me/submissions/cbc2f482-4595-4f34-bea1-7a0da623b691

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_e9.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CohomologyVanishingAlongIdealFiltration
import Theorems.hex_e1.hex_43.Thm_GlobalTheory_CompanionTheory_TowerEnd_exists_seq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowerEnd
open GlobalTheory.CatH (face toLast)
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {A : C ⥤ CommAlgCat.{0} R}
namespace GlobalTheory.CompanionTheory.TowerEnd
theorem _root_.solution (a : ℕ → IdF A) (ha : ∀ k T, (a (k + 1)).S T ≤ (a k).S T) (he : ∀ T, ∃ k, (a k).S T = ⊥)
    {n : ℕ} (h : ∀ k, Subsingleton (CH.H (sq (a k) (a (k + 1))) (n + 1)))
    {z : Q A (n + 1)} (hz : Vals (a 0) z) (hd : dQ A (n + 1) z = 0) :
    ∃ Y : Q A n, Vals (a 0) Y ∧ z = dQ A n Y := by
  classical
  have hle : ∀ {k m : ℕ}, k ≤ m → ∀ T, (a m).S T ≤ (a k).S T := by
    intro k m hkm T
    induction m, hkm using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih => exact (ha m T).trans ih
  choose K hK using he
  have hbot : ∀ (T : C) {m : ℕ}, K T ≤ m → (a m).S T = ⊥ := fun T m hm =>
    le_bot_iff.1 ((hle hm T).trans (hK T).le)
  obtain ⟨y, hy, hz'⟩ := exists_seq a h hz hd
  let P : ℕ → Q A n := fun N => ∑ i ∈ Finset.range N, y i
  have hP : ∀ (s : ComposableArrows C n) {N : ℕ}, K (s.obj (Fin.last n)) ≤ N →
      val (P N) s = val (P (K (s.obj (Fin.last n)))) s := by
    intro s N hN
    induction N, hN using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      have h0 : val (y m) s = 0 := by
        have := hy m s
        rwa [hbot _ hm, Ideal.mem_bot] at this
      have e : val (P (m + 1)) s = val (P m) s + val (y m) s := by
        simp only [P, Finset.sum_range_succ]
        rfl
      rw [e, h0, add_zero, ih]
  let Y : Q A n := fun s => val (P (K (s.obj (Fin.last n)))) s
  have hP0 : ∀ N, Vals (a 0) (P N) := by
    intro N
    induction N with
    | zero => intro s; simp only [P, Finset.range_zero, Finset.sum_empty]; exact (a 0 |>.S _).zero_mem
    | succ m ih =>
      intro s
      have e : val (P (m + 1)) s = val (P m) s + val (y m) s := by
        simp only [P, Finset.sum_range_succ]
        rfl
      rw [e]
      exact (a 0 |>.S _).add_mem (ih s) (hle (Nat.zero_le m) _ (hy m s))
  refine ⟨Y, fun s => hP0 _ s, ?_⟩
  funext s
  let N : ℕ := max (K (s.obj (Fin.last (n + 1)))) (Finset.univ.sup fun i : Fin (n + 2) => K ((face i s).obj (Fin.last n)))
  have h1 : val (z - dQ A n (P N)) s = 0 := by
    have := hz' N s
    rwa [hbot _ (le_max_left _ _), Ideal.mem_bot] at this
  have h2 : val (dQ A n (P N)) s = val (dQ A n Y) s := by
    rw [dQ_apply, dQ_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hP (face i s) ((Finset.le_sup (f := fun i : Fin (n + 2) => K ((face i s).obj (Fin.last n))) (Finset.mem_univ i)).trans (le_max_right _ _))]
  have h3 : val z s = val (dQ A n (P N)) s := sub_eq_zero.1 h1
  exact h3.trans h2
end GlobalTheory.CompanionTheory.TowerEnd
