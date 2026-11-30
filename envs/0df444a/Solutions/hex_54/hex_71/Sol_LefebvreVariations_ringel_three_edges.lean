-- Prove2me | solution 1 for LefebvreVariations.ringel_three_edges
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T23:35:05.969798+00:00
-- url     : https://prove2.me/submissions/e77824f3-f009-4d78-b377-b012d22265f3

import Mathlib

namespace RingelW3

def len (g : List ℕ) : Sym2 (Fin 4) → ℕ :=
  Sym2.lift ⟨fun a b => min ((g.getD a 0 + 7 - g.getD b 0) % 7) ((g.getD b 0 + 7 - g.getD a 0) % 7),
    fun a b => by simp [min_comm]⟩

def cands : List (List ℕ) := [[0, 1, 2, 4], [0, 1, 4, 2], [0, 1, 2, 3], [0, 1, 3, 4]]

def goodG (S : Finset (Sym2 (Fin 4))) (g : List ℕ) : Bool :=
  decide ((S.image (len g)).card = 3)

def gS (S : Finset (Sym2 (Fin 4))) : List ℕ := ((cands.find? (goodG S)).getD [])

def fS (S : Finset (Sym2 (Fin 4))) (i : Fin 7) : Fin 4 → Fin 7 :=
  fun v => Fin.ofNat 7 ((gS S).getD v 0) + i

def D (S : Finset (Sym2 (Fin 4))) (i : Fin 7) : Finset (Sym2 (Fin 7)) := S.image (Sym2.map (fS S i))

def Good (S : Finset (Sym2 (Fin 4))) : Prop :=
  (∀ i, ∀ a b, fS S i a = fS S i b → a = b) ∧
  (∀ i, D S i ⊆ (⊤ : SimpleGraph (Fin 7)).edgeFinset) ∧
  (∀ e ∈ (⊤ : SimpleGraph (Fin 7)).edgeFinset, (Finset.univ.filter (fun i => e ∈ D S i)).card = 1)

instance (S) : Decidable (Good S) := by unfold Good; infer_instance

set_option maxRecDepth 100000 in
lemma all_good : ∀ S ∈ (⊤ : SimpleGraph (Fin 4)).edgeFinset.powersetCard 3, Good S := by decide +kernel

end RingelW3

open RingelW3 in
theorem solution (T : SimpleGraph (Fin (3 + 1))) [DecidableRel T.Adj]
    (hT : T.IsTree) :
    ∃ (decomp : Fin (2 * 3 + 1) → Finset (Sym2 (Fin (2 * 3 + 1)))),
      let KN : SimpleGraph (Fin (2 * 3 + 1)) := ⊤
      (∀ i, decomp i ⊆ KN.edgeFinset) ∧
      (∀ e ∈ KN.edgeFinset, ∃! i, e ∈ decomp i) ∧
      ∀ i, ∃ f : Fin (3 + 1) → Fin (2 * 3 + 1),
        Function.Injective f ∧
        ∀ e : Sym2 (Fin (3 + 1)), e ∈ T.edgeFinset →
          Sym2.map f e ∈ decomp i := by
  have hc := hT.card_edgeFinset
  simp only [Fintype.card_fin] at hc
  have hS : T.edgeFinset ∈ (⊤ : SimpleGraph (Fin 4)).edgeFinset.powersetCard 3 :=
    Finset.mem_powersetCard.mpr ⟨SimpleGraph.edgeFinset_mono le_top, by omega⟩
  obtain ⟨hinj, hsub, hcnt⟩ := all_good _ hS
  refine ⟨D T.edgeFinset, fun i => by convert hsub i, fun e he => ?_, fun i =>
    ⟨fS T.edgeFinset i, fun a b h => hinj i a b h, fun e he => Finset.mem_image_of_mem _ he⟩⟩
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hcnt e (by convert he))
  refine ⟨a, ?_, fun j hj => ?_⟩
  · have : a ∈ Finset.univ.filter (fun i => e ∈ D T.edgeFinset i) := by rw [ha]; simp
    simpa using this
  · have : j ∈ Finset.univ.filter (fun i => e ∈ D T.edgeFinset i) := by simpa using hj
    rw [ha] at this; simpa using this
