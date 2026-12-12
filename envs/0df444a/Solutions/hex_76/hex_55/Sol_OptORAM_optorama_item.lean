-- Prove2me | solution 1 for OptORAM.optorama_item
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-12T18:26:06.335172+00:00
-- url     : https://prove2.me/submissions/69b88801-bb06-4e04-a7d6-2f8b66fe8ae0

import Mathlib
import Definitions.hex_76.hex_60.Def_OblivRAM
import Definitions.hex_fb.hex_11.Def_OblivHT2
import Definitions.hex_fb.hex_27.Def_OblivCircuit
import Definitions.hex_50.hex_15.Def_OptCompact
import Definitions.hex_23.hex_dd.Def_GirvingAKS_Seiferas
import Definitions.hex_42.hex_01.Def_OptShuffle
import Definitions.hex_6e.hex_7f.Def_OblivHT
import Definitions.hex_e5.hex_1f.Def_OptORAMMachine
import Definitions.hex_da.hex_49.Def_OptORAMWorld
import Definitions.hex_50.hex_85.Def_OptORAMBridge
import Definitions.hex_7c.hex_f2.Def_OptORAMReb
set_option autoImplicit false
set_option autoImplicit false
section
set_option autoImplicit false
namespace Headline.Dict
open OblivRAM
variable {w : ℕ}
theorem arr_length (m : Mem w) (base len : ℕ) : (arr m base len).length = len := by
  simp [arr]
end Headline.Dict
end
section
set_option autoImplicit false
namespace Headline.DView
open OblivRAM OblivRAMLib OblivRAMLib.Machine OblivHT OblivHT2 CombX.Wrap CombX.CallGe Headline.Regmap Headline.GCall Headline.Dict Headline.CCall Headline.Seg Headline.Access Headline.DOp Headline.DOpP
variable {w : ℕ}
theorem mem_tgE {m : ℕ} (t : ℕ) (S : Fin m → Elem w) (e : Ent w) :
    e ∈ tgE t S ↔ ∃ p k v, S p = some (k, v) ∧ e = tagE t k v := by
  simp only [tgE, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨p, hp⟩
    cases h : S p with
    | none => rw [h] at hp; cases hp
    | some kv => rw [h] at hp; cases hp; exact ⟨p, kv.1, kv.2, h, rfl⟩
  · rintro ⟨p, k, v, h, rfl⟩; exact ⟨p, by rw [h]; rfl⟩
end Headline.DView
end
section
namespace OptCompactLib
open OblivCircuit
section Basic
variable {W : Type}
noncomputable def runD : Circuit W → (ℕ → W) → (ℕ → W)
  | [], mem => mem
  | g :: c, mem => runD c (g.apply mem ⟨0, g.m_pos⟩)
theorem run_eq_runD : ∀ (c : Circuit W), c.Deterministic → ∀ t mem,
    c.run t mem = runD c mem
  | [], _, _, _ => rfl
  | g :: c, h, t, mem => by
    have hg : g.m = 1 := h g (by simp)
    have ht : t.1 = ⟨0, g.m_pos⟩ := Fin.ext (by have := t.1.2; omega)
    show Circuit.run c t.2 (g.apply mem t.1) = runD c (g.apply mem ⟨0, g.m_pos⟩)
    rw [ht]
    exact run_eq_runD c (fun g' hg' => h g' (by simp [hg'])) t.2 _
theorem runD_append : ∀ (c₁ c₂ : Circuit W) mem, runD (c₁ ++ c₂) mem = runD c₂ (runD c₁ mem)
  | [], _, _ => rfl
  | g :: c, c₂, mem => runD_append c c₂ _
theorem cost_nil : Circuit.cost ([] : Circuit W) = 0 := rfl
theorem det_append {c₁ c₂ : Circuit W} (h₁ : Circuit.Deterministic c₁)
    (h₂ : Circuit.Deterministic c₂) : Circuit.Deterministic (c₁ ++ c₂) := by
  intro g hg; rcases List.mem_append.1 hg with h | h
  · exact h₁ g h
  · exact h₂ g h
theorem det_nil : Circuit.Deterministic ([] : Circuit W) := fun _ h => by simp at h
theorem arity_nil (K : ℕ) : Circuit.MaxArity ([] : Circuit W) K := fun _ h => by simp at h
theorem det_seqC (cs : List (Circuit W)) (h : ∀ c ∈ cs, Circuit.Deterministic c) :
    Circuit.Deterministic (seqC cs) := by
  intro g hg
  obtain ⟨c, hc, hgc⟩ := List.mem_flatten.1 hg
  exact h c hc g hgc
end Basic
section GateOf
variable {W : Type} [Inhabited W]
def restrictL (L : List ℕ) (mem : ℕ → W) : ℕ → W := fun a => if a ∈ L then mem a else default
theorem apply_gateOf (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) (mem : ℕ → W) ρ :
    (gateOf L hL G).apply mem ρ = fun x => if x ∈ L then G (restrictL L mem) x else mem x := by
  funext x
  unfold Gate.apply
  have hext : (fun a => if h : a ∈ L then (fun i => mem (L.get i))
      ⟨L.idxOf a, List.idxOf_lt_length_iff.2 h⟩ else default) = restrictL L mem := by
    funext a; unfold restrictL
    by_cases h : a ∈ L
    · simp only [h, dite_true, if_true, List.get_eq_getElem]
      rw [List.getElem_idxOf]
    · simp [h]
  by_cases hx : ∃ i, (gateOf L hL G).addr i = x
  · rw [dif_pos hx]
    have hspec := Classical.choose_spec hx
    have hxL : x ∈ L := by
      obtain ⟨i, hi⟩ := hx; rw [← hi]; exact List.get_mem L i
    rw [if_pos hxL]
    refine Eq.trans (congrArg (G _) hspec) ?_
    exact congrArg (fun F => G F x) hext
  · rw [dif_neg hx]
    have hxL : x ∉ L := by
      intro hxL; apply hx
      obtain ⟨i, hi⟩ := List.get_of_mem hxL
      exact ⟨i, hi⟩
    rw [if_neg hxL]
theorem runD_opC (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) (mem : ℕ → W) :
    runD (opC L hL G) mem = fun x => if x ∈ L then G (restrictL L mem) x else mem x := by
  simp only [opC, runD]; rw [apply_gateOf]
theorem det_opC (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) :
    Circuit.Deterministic (opC L hL G) := by
  intro g hg; simp [opC] at hg; subst hg; rfl
end GateOf
end OptCompactLib
end
section
namespace OptShuffleAux
open OblivCircuit Finset
instance tape_nonempty {W : Type} : (c : Circuit W) → Nonempty (Circuit.Tape c)
  | [] => ⟨PUnit.unit⟩
  | g :: c => by
      haveI := tape_nonempty c
      haveI : Nonempty (Fin g.m) := ⟨⟨0, g.m_pos⟩⟩
      exact inferInstanceAs (Nonempty (Fin g.m × Circuit.Tape c))
end OptShuffleAux
end
section
namespace OblivRAMLib.CExt
open OblivCircuit OptCompact OptCompactLib
section Pass
variable {W : Type} [Inhabited W]
theorem runD_cellC (g : CG W) (mem : ℕ → W) :
    runD (cellC g) mem = Function.update mem g.t (g.φ (mem g.t) (g.src.map mem)) := by
  unfold cellC; rw [runD_opC]; funext x
  have hr : ∀ a ∈ g.t :: g.src, restrictL (g.t :: g.src).dedup mem a = mem a := by
    intro a ha; unfold restrictL; rw [if_pos (List.mem_dedup.2 ha)]
  have hsrc : g.src.map (restrictL (g.t :: g.src).dedup mem) = g.src.map mem :=
    List.map_congr_left (fun a ha => hr a (List.mem_cons_of_mem _ ha))
  rw [Function.update_apply]
  by_cases hx : x = g.t
  · subst hx
    rw [if_pos (List.mem_dedup.2 (by simp)), if_pos rfl, if_pos rfl, hsrc, hr _ (by simp)]
  · rw [if_neg hx]
    split_ifs with h
    · exact hr x (List.mem_dedup.1 h)
    · rfl
theorem det_cellC (g : CG W) : Circuit.Deterministic (cellC g) := det_opC _ _ _
theorem runD_passC_cons (g : CG W) (gs : List (CG W)) (mem : ℕ → W) :
    runD (passC (g :: gs)) mem = runD (passC gs) (runD (cellC g) mem) := by
  simp only [passC, List.map_cons, seqC, List.flatten_cons]; rw [runD_append]
theorem passC_spec : ∀ (gs : List (CG W)), (gs.map CG.t).Nodup →
    (∀ g ∈ gs, ∀ h ∈ gs, g.t ∉ h.src) → ∀ mem : ℕ → W,
    (∀ a, a ∉ gs.map CG.t → runD (passC gs) mem a = mem a) ∧
    (∀ g ∈ gs, runD (passC gs) mem g.t = g.φ (mem g.t) (g.src.map mem))
  | [], _, _, _ => ⟨fun _ _ => rfl, fun _ h => by simp at h⟩
  | g :: gs, hT, hS, mem => by
    rw [List.map_cons, List.nodup_cons] at hT
    have ih := passC_spec gs hT.2 (fun a ha b hb => hS a (by simp [ha]) b (by simp [hb]))
      (Function.update mem g.t (g.φ (mem g.t) (g.src.map mem)))
    rw [runD_passC_cons, runD_cellC]
    constructor
    · intro a ha
      have ha1 : a ≠ g.t := fun e => ha (by simp [e])
      have ha2 : a ∉ gs.map CG.t := fun h => ha (List.mem_cons_of_mem _ h)
      rw [ih.1 a ha2, Function.update_apply, if_neg ha1]
    · intro h hh
      rcases List.mem_cons.1 hh with rfl | hh
      · rw [ih.1 h.t hT.1, Function.update_apply, if_pos rfl]
      · rw [ih.2 h hh]
        have hne : h.t ≠ g.t := fun e => hT.1 (e ▸ List.mem_map_of_mem hh)
        rw [Function.update_apply, if_neg hne]
        congr 1
        refine List.map_congr_left (fun a ha => ?_)
        rw [Function.update_apply, if_neg]
        intro e; subst e
        exact hS g (by simp) h (by simp [hh]) ha
theorem det_passC (gs : List (CG W)) : Circuit.Deterministic (passC gs) :=
  det_seqC _ (fun c hc => by
    obtain ⟨g, _, rfl⟩ := List.mem_map.1 hc; exact det_cellC g)
end Pass
end OblivRAMLib.CExt
end
section
namespace PerfORAM
open OblivCircuit Circ
theorem uniform_map_fst {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] :
    (PMF.uniformOfFintype (A × B)).map Prod.fst = PMF.uniformOfFintype A := by
  classical
  ext a
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_prod]
  rw [Finset.sum_eq_single a]
  · simp only [if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]
    rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
    rw [mul_comm, mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _), mul_one]
  · intro b _ hb; simp [Ne.symm hb]
  · simp
theorem map_uniform_equiv {A B C : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (e : A ≃ B) (F : B → C) :
    (PMF.uniformOfFintype A).map (F ∘ e) = (PMF.uniformOfFintype B).map F := by
  classical
  rw [← PMF.map_comp]
  congr 1
  ext b
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a _ ha
    have : b ≠ e a := fun h => ha (by rw [h]; simp)
    simp [this]
  · simp
end PerfORAM
end
section
set_option autoImplicit false
namespace OblivRAMLib.CkPos
open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt
def PosAr {W : Type} (c : Circuit W) : Prop := ∀ g ∈ c, 1 ≤ g.k
variable {W : Type}
theorem pos_nil : PosAr ([] : Circuit W) := fun g hg => by simp at hg
end OblivRAMLib.CkPos
end
section
set_option autoImplicit false
namespace Headline.CircC
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Dict Headline.DView Headline.Contr
open OblivCircuit OptCompactLib
theorem tapeNE {W : Type} : ∀ c : Circuit W, Nonempty (Circuit.Tape c)
  | [] => ⟨PUnit.unit⟩
  | g :: c => let ⟨t⟩ := tapeNE c; ⟨(⟨0, g.m_pos⟩, t)⟩
end Headline.CircC
end
section
set_option autoImplicit false
namespace Headline.CircA1
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Dict Headline.DView Headline.Contr Headline.CircC Headline.CircA
variable {w : ℕ}
theorem findKey_none' {m : ℕ} (S : Fin m → Elem w) (k : Word w) (h : ∀ i v, S i ≠ some (k, v)) :
    findKey S k = none := by
  unfold findKey; rw [dif_neg]; rintro ⟨i, v, hi⟩; exact h i v hi
theorem findKey_uniq {m : ℕ} (S : Fin m → Elem w) (k : Word w) (i : Fin m) (v : Word w)
    (hi : S i = some (k, v)) (hu : ∀ j v', S j = some (k, v') → j = i) : findKey S k = some v := by
  unfold findKey
  have hx : ∃ i v, S i = some (k, v) := ⟨i, v, hi⟩
  rw [dif_pos hx]
  have h2 := Classical.choose_spec (Classical.choose_spec hx)
  have e : S (Classical.choose hx) = S i := congrArg S (hu _ _ h2)
  have h3 : some (k, v) = some (k, Classical.choose (Classical.choose_spec hx)) := hi.symm.trans (e.symm.trans h2)
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h3
  rw [h3]
open OblivCircuit OptCompactLib
theorem decElem_encElem' (hw : 1 ≤ w) (e : Elem w) : decElem (encElem e) = e := by
  rcases e with _ | ⟨k, v⟩
  · unfold decElem encElem
    rw [if_neg]
    intro h
    have := congrArg Fin.val h
    simp only [OblivRAM.Word.zero, OblivRAM.Word.ofNat] at this
    have h2 : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
    omega
  · simp [decElem, encElem]
end Headline.CircA1
end
section
namespace PerfORAM
open OblivCircuit Circ
variable {w : ℕ}
theorem writeRecs_apply_in {s n : ℕ} (mem : ℕ → Word w) (S : ℕ) (y : Fin n → Rec w s) (i : Fin n) (j : Fin s) :
    writeRecs mem S y (S + s * i + j) = y i j := by
  have hj := j.2
  have hi := i.2
  have hlt : s * (i : ℕ) + j < s * n := by nlinarith
  unfold writeRecs
  rw [dif_pos (by omega)]
  have hs : 0 < s := by omega
  have e1 : (S + s * i + j - S) / s = i := by
    rw [show S + s * i + j - S = j + s * i by omega, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt hj]; simp
  have e2 : (S + s * i + j - S) % s = j := by
    rw [show S + s * i + j - S = j + s * i by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  have key : ∀ (p : Fin n) (q : Fin s), p = i → q = j → y p q = y i j := by
    rintro _ _ rfl rfl; rfl
  exact key _ _ (Fin.ext e1) (Fin.ext e2)
theorem writeRecs_apply_out {s n : ℕ} (mem : ℕ → Word w) (S : ℕ) (y : Fin n → Rec w s) (a : ℕ)
    (h : a < S ∨ S + s * n ≤ a) : writeRecs mem S y a = mem a := by
  unfold writeRecs; rw [dif_neg (by omega)]
theorem region_cases {s n : ℕ} (S a : ℕ) (h : S ≤ a ∧ a < S + s * n) :
    ∃ (i : Fin n) (j : Fin s), a = S + s * i + j := by
  have hs : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at h; omega)
  refine ⟨⟨(a - S) / s, (Nat.div_lt_iff_lt_mul hs).2 (by rw [Nat.mul_comm]; omega)⟩,
    ⟨(a - S) % s, Nat.mod_lt _ hs⟩, ?_⟩
  have := Nat.div_add_mod (a - S) s
  simp only; omega
noncomputable def RunD {W : Type} (c : Circuit W) (mem : ℕ → W) : PMF (ℕ → W) :=
  (PMF.uniformOfFintype c.Tape).map fun t => Circuit.run c t mem
theorem uniform_prod_bind {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] :
    PMF.uniformOfFintype (A × B) =
      (PMF.uniformOfFintype A).bind fun a => (PMF.uniformOfFintype B).map fun b => (a, b) := by
  classical
  ext ⟨a, b⟩
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single a]
  · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single b]
    · simp [Fintype.card_prod, ENNReal.mul_inv]
    · intro b' _ hb; simp [Ne.symm hb]
    · simp
  · intro a' _ ha
    rw [PMF.map_apply, tsum_fintype]
    simp [Ne.symm ha]
  · simp
theorem RunD_append {W : Type} (c₁ c₂ : Circuit W) (mem : ℕ → W) :
    RunD (c₁ ++ c₂) mem = (RunD c₁ mem).bind (RunD c₂) := by
  unfold RunD
  have : (fun t => Circuit.run (c₁ ++ c₂) t mem) =
      (fun p : c₁.Tape × c₂.Tape => Circuit.run c₂ p.2 (Circuit.run c₁ p.1 mem)) ∘ tapeAppend c₁ c₂ := by
    funext t; exact run_append c₁ c₂ t mem
  rw [this, map_uniform_equiv, uniform_prod_bind, PMF.map_bind, PMF.bind_map]
  congr 1; funext t₁
  rw [PMF.map_comp]; rfl
theorem RunD_det {W : Type} (c : Circuit W) (mem : ℕ → W) (m' : ℕ → W)
    (h : ∀ t, Circuit.run c t mem = m') : RunD c mem = PMF.pure m' := by
  unfold RunD
  have : (fun t => Circuit.run c t mem) = fun _ => m' := funext h
  rw [this]; exact PMF.map_const ..
end PerfORAM
end
section
set_option autoImplicit false
namespace PerfORAM
open OblivCircuit
variable {W : Type}
theorem apply_k0 (g : Gate W) (hg : g.k = 0) (mem : ℕ → W) (ρ : Fin g.m) : g.apply mem ρ = mem := by
  funext a
  unfold Gate.apply
  rw [dif_neg]
  rintro ⟨i, -⟩
  exact absurd i.2 (by omega)
theorem RunD_single (g : Gate W) (hg : g.k = 0) (mem : ℕ → W) : RunD [g] mem = PMF.pure mem :=
  RunD_det _ _ _ fun t => by simp [Circuit.run, apply_k0 g hg]
theorem RunD_prune : ∀ (c : Circuit W) (mem : ℕ → W), RunD (prune c) mem = RunD c mem := by
  intro c
  induction c with
  | nil => intro mem; rfl
  | cons g c ih =>
    intro mem
    by_cases hg : g.k = 0
    · have : prune (g :: c) = prune c := by simp [prune, hg]
      rw [this, ih, show g :: c = [g] ++ c from rfl, RunD_append, RunD_single g hg, PMF.pure_bind]
    · have : prune (g :: c) = [g] ++ prune c := by simp [prune, hg]
      rw [this, show g :: c = [g] ++ c from rfl, RunD_append, RunD_append]
      congr 1; funext m; exact ih m
theorem prune_cost : ∀ c : Circuit W, Circuit.cost (prune c) = Circuit.cost c := by
  intro c
  induction c with
  | nil => rfl
  | cons g c ih =>
    by_cases hg : g.k = 0
    · simp only [prune, List.filter_cons, hg, ne_eq, not_true_eq_false, decide_false] at ih ⊢
      simp [Circuit.cost, hg] at ih ⊢; exact ih
    · simp only [prune, List.filter_cons, hg, ne_eq, not_false_eq_true, decide_true] at ih ⊢
      simp [Circuit.cost] at ih ⊢; exact ih
theorem mem_prune {c : Circuit W} {g : Gate W} (h : g ∈ prune c) : g ∈ c := (List.mem_filter.mp h).1
end PerfORAM
end
section
set_option autoImplicit false
namespace Headline.CircB
open OblivRAM OblivRAMLib OblivHT OblivHT2 CombX.Call Headline.Dict Headline.DView Headline.Contr
variable {w : ℕ}
theorem pre_lt {α : Type} (Z : List (Option α)) (n : ℕ)
    (hpre : ∀ i j (hi : i < Z.length) (hj : j < Z.length), i ≤ j → (Z[j]).isSome → (Z[i]).isSome)
    (hc : Z.countP (fun o => o.isSome) ≤ n) (j : ℕ) (hj : j < Z.length) (hs : (Z[j]).isSome) : j < n := by
  have h1 : (Z.take (j + 1)).countP (fun o => o.isSome) = j + 1 := by
    rw [List.countP_eq_length.2]
    · simp; omega
    · intro o ho
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
      rw [List.getElem_take]
      simp only [List.length_take] at hi
      exact hpre i j (by omega) hj (by omega) hs
  have h2 := (List.take_sublist (j + 1) Z).countP_le (p := fun o => o.isSome)
  omega
theorem nd_pos {α β : Type} (g : α → Option β) {b : β} :
    ∀ (l : List α), (l.filterMap g).Nodup → ∀ i j (hi : i < l.length) (hj : j < l.length),
      g l[i] = some b → g l[j] = some b → i = j
  | [], _, i, _, hi, _, _, _ => absurd hi (by simp)
  | a :: t, hn, i, j, hi, hj, h1, h2 => by
    have hrest : (t.filterMap g).Nodup := by
      rw [List.filterMap_cons] at hn
      split at hn
      · exact hn
      · exact (List.nodup_cons.1 hn).2
    have hnot : g a = some b → b ∉ t.filterMap g := by
      intro ha
      rw [List.filterMap_cons, ha] at hn
      exact (List.nodup_cons.1 hn).1
    rcases i with _ | i <;> rcases j with _ | j
    · rfl
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2
      exact absurd (List.mem_filterMap.2 ⟨_, List.getElem_mem _, h2⟩) (hnot h1)
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2
      exact absurd (List.mem_filterMap.2 ⟨_, List.getElem_mem _, h1⟩) (hnot h2)
    · simp only [List.getElem_cons_succ] at h1 h2
      simp only [List.length_cons] at hi hj
      have := nd_pos g t hrest i j (by omega) (by omega) h1 h2
      omega
def kOf (e : Elem w) : Option (Word w) := e.map Prod.fst
theorem keys_nodup {n : ℕ} (S : Fin n → Elem w) (h : DistinctKeys S) :
    ((List.ofFn S).filterMap kOf).Nodup := by
  rw [List.ofFn_eq_map, List.filterMap_map]
  refine (List.nodup_finRange n).filterMap ?_
  intro i j k hi hj
  simp only [Function.comp_apply, kOf, Option.mem_def, Option.map_eq_some_iff] at hi hj
  obtain ⟨⟨k1, v1⟩, h1, rfl⟩ := hi
  obtain ⟨⟨k2, v2⟩, h2, e⟩ := hj
  simp only at e; subst e
  exact h i j _ _ _ h1 h2
theorem findKey_iff {n : ℕ} (S : Fin n → Elem w) (h : DistinctKeys S) (k v : Word w) :
    findKey S k = some v ↔ ∃ i, S i = some (k, v) := by
  constructor
  · intro hf
    unfold findKey at hf
    split_ifs at hf with hx
    · have h2 := Classical.choose_spec (Classical.choose_spec hx)
      simp only [Option.some.injEq] at hf
      rw [hf] at h2
      exact ⟨_, h2⟩
  · rintro ⟨i, hi⟩
    exact CircA1.findKey_uniq S k i v hi (fun j v' hj => h j i k v' v hj hi)
theorem findKey_none_iff {n : ℕ} (S : Fin n → Elem w) (k : Word w) :
    findKey S k = none ↔ ∀ i v, S i ≠ some (k, v) := by
  constructor
  · intro hf i v hi
    unfold findKey at hf
    rw [dif_pos ⟨i, v, hi⟩] at hf
    cases hf
  · exact CircA1.findKey_none' S k
def SrcD (As : List (Σ n, Fin n → Elem w)) : Prop :=
  (∀ A ∈ As, DistinctKeys A.2) ∧
    As.Pairwise (fun A B => ∀ i j (k v v' : Word w), A.2 i = some (k, v) → B.2 j = some (k, v') → False)
theorem nwFind_iff (k v : Word w) : ∀ (As : List (Σ n, Fin n → Elem w)), SrcD As →
    (nwFind k As = some v ↔ ∃ A ∈ As, ∃ i, A.2 i = some (k, v))
  | [], _ => by simp [nwFind]
  | A :: As, ⟨hD, hP⟩ => by
    have ih := nwFind_iff k v As ⟨fun B hB => hD B (List.mem_cons_of_mem _ hB), (List.pairwise_cons.1 hP).2⟩
    simp only [nwFind, List.mem_cons, exists_eq_or_imp]
    rw [← findKey_iff A.2 (hD A List.mem_cons_self), ← ih]
    cases hA : findKey A.2 k with
    | none => simp
    | some v0 =>
      simp only [Option.some_or, Option.some.injEq]
      constructor
      · intro e; exact Or.inl e
      · rintro (e | e)
        · exact e
        · exfalso
          obtain ⟨i, hi⟩ := (findKey_iff A.2 (hD A List.mem_cons_self) k v0).1 hA
          obtain ⟨B, hB, j, hj⟩ := ih.1 e
          exact (List.pairwise_cons.1 hP).1 B hB i j k v0 v hi hj
def flatS (As : List (Σ n, Fin n → Elem w)) : List (Elem w) := As.flatMap fun A => List.ofFn A.2
theorem mem_flatS (As : List (Σ n, Fin n → Elem w)) (x : Elem w) :
    x ∈ flatS As ↔ ∃ A ∈ As, ∃ i, A.2 i = x := by
  simp [flatS, List.mem_flatMap, List.mem_ofFn]
theorem flatS_nodup (As : List (Σ n, Fin n → Elem w)) (h : SrcD As) : ((flatS As).filterMap kOf).Nodup := by
  rw [flatS, List.filterMap_flatMap, List.nodup_flatMap]
  refine ⟨fun A hA => keys_nodup A.2 (h.1 A hA), ?_⟩
  refine h.2.imp fun {A B} hAB => ?_
  intro k hA hB
  obtain ⟨x, hx, ex⟩ := List.mem_filterMap.1 hA
  obtain ⟨y, hy, ey⟩ := List.mem_filterMap.1 hB
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
  simp only [kOf, Option.map_eq_some_iff] at ex ey
  obtain ⟨⟨k1, v1⟩, h1, rfl⟩ := ex
  obtain ⟨⟨k2, v2⟩, h2, e⟩ := ey
  simp only at e; subst e
  exact hAB i j _ _ _ h1 h2
theorem countP_ofFn {n : ℕ} (S : Fin n → Elem w) :
    (List.ofFn S).countP (fun o => o.isSome) = (Finset.univ.filter fun i => (S i).isSome).card := by
  rw [List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter, Finset.card_filter,
    Finset.sum_boole]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1
  ext i; simp
theorem flatS_count (As : List (Σ n, Fin n → Elem w)) :
    (flatS As).countP (fun o => o.isSome) =
      (As.map fun A => (Finset.univ.filter fun i => (A.2 i).isSome).card).sum := by
  rw [flatS, List.countP_flatMap]
  congr 1
  apply List.map_congr_left; intro A _
  exact countP_ofFn A.2
open OblivCircuit OptCompactLib
theorem map_range_getD {β : Type} (A : List ℕ) (f : ℕ → β) :
    A.map f = (List.range A.length).map (fun j => f (A.getD j 0)) := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simpa using h1)]
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem gC_spec (A : List ℕ) (W : ℕ) (mem : Mem w)
    (hA : ∀ b ∈ A, b + 3 ≤ W ∨ W + 3 * A.length ≤ b) :
    (∀ x, x < W ∨ W + 3 * A.length ≤ x → runD (gC A W) mem x = mem x) ∧
      arr (runD (gC A W) mem) W A.length = A.map (fun b => nrm (entAt mem b 0)) := by
  set gs := (List.range (3 * A.length)).map (gG (w := w) A W)
  have hts : gs.map CExt.CG.t = (List.range (3 * A.length)).map (W + ·) := by
    simp only [gs, List.map_map]; rfl
  have hT : (gs.map CExt.CG.t).Nodup := by
    rw [hts]; exact List.nodup_range.map (fun a b h => by simpa using h)
  have hsrc : ∀ b < 3 * A.length, ∀ x ∈ (gG (w := w) A W b).src, x + 3 ≤ W + 2 ∨ W + 3 * A.length ≤ x := by
    intro b hb x hx
    have hm : A.getD (b / 3) 0 ∈ A := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have := hA _ hm
    simp only [gG, List.mem_cons, List.mem_nil_iff, or_false] at hx
    omega
  have hS : ∀ g ∈ gs, ∀ h ∈ gs, g.t ∉ h.src := by
    intro g hg h hh hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hg
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hh
    rw [List.mem_range] at ha hb
    have := hsrc b hb _ hm
    simp only [gG] at this
    omega
  obtain ⟨hf, hv⟩ := CExt.passC_spec gs hT hS mem
  refine ⟨fun x hx => hf x ?_, ?_⟩
  · rw [hts]; intro hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
    rw [List.mem_range] at ha; omega
  · show arr (runD (CExt.passC gs) mem) W A.length = _
    rw [arr, map_range_getD A]
    apply List.map_congr_left; intro j hj
    rw [List.mem_range] at hj
    funext c
    simp only [entAt]
    have hc := c.2
    have := hv (gG A W (3 * j + c)) (List.mem_map.2 ⟨3 * j + c, List.mem_range.2 (by omega), rfl⟩)
    simp only [gG] at this
    rw [show W + 3 * ↑j + ↑c = W + (3 * ↑j + ↑c) by ring, this]
    have e1 : (3 * j + ↑c) / 3 = j := by omega
    have e2 : (⟨(3 * j + ↑c) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = c := Fin.ext (by simp)
    simp only [e1, e2, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
    congr 2
    funext c'; fin_cases c' <;> simp [entAt]
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem det_gC (A : List ℕ) (W : ℕ) : (gC (w := w) A W).Deterministic := CExt.det_passC _
theorem ofNat1_ne (hw : 1 ≤ w) : (Word.ofNat w 1 : OblivRAM.Word w) ≠ OblivRAM.Word.zero w := by
  intro h
  have := congrArg Fin.val h
  simp only [OblivRAM.Word.zero, OblivRAM.Word.ofNat] at this
  have h2 : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  omega
theorem dec_nrm (hw : 1 ≤ w) (e : Ent w) : decElem (nrm e) = decElem e :=
  CircA1.decElem_encElem' hw _
theorem mk_nrm (hw : 1 ≤ w) (e : Ent w) : mkW (nrm e 0) = (decElem (nrm e)).isSome := by
  rw [dec_nrm hw]
  unfold nrm
  cases decElem e with
  | none =>
    simp only [encElem, mkW, Option.isSome_none]
    exact decide_eq_false fun h => ofNat1_ne hw h.symm
  | some kv => simp [encElem, mkW]
theorem runD_prune {c : Circuit (OblivRAM.Word w)} (hc : c.Deterministic) (mem : Mem w) :
    runD (PerfORAM.prune c) mem = runD c mem := by
  have hp : (PerfORAM.prune c).Deterministic := fun g hg => hc g (PerfORAM.mem_prune hg)
  have h1 : PerfORAM.RunD c mem = PMF.pure (runD c mem) :=
    PerfORAM.RunD_det _ _ _ fun t => run_eq_runD c hc t mem
  have h2 : PerfORAM.RunD (PerfORAM.prune c) mem = PMF.pure (runD (PerfORAM.prune c) mem) :=
    PerfORAM.RunD_det _ _ _ fun t => run_eq_runD _ hp t mem
  have h3 := PerfORAM.RunD_prune c mem
  rw [h1, h2] at h3
  have := (PMF.mem_support_pure_iff (runD c mem) (runD (PerfORAM.prune c) mem)).1
    (by rw [← h3]; exact (PMF.mem_support_pure_iff _ _).2 rfl)
  exact this
theorem cmpK_props (hC : PerfORAM.CompactStmt) (S W Q : ℕ) :
    (cmpK (w := w) hC S W Q).Deterministic ∧ (cmpK (w := w) hC S W Q).MaxArity 8 ∧
      (cmpK (w := w) hC S W Q).cost ≤ 2 * (2 ^ 1000 * 3 * S) ∧ CkPos.PosAr (cmpK (w := w) hC S W Q) ∧
      ∀ g ∈ cmpK (w := w) hC S W Q, ∀ i, (W ≤ g.addr i ∧ g.addr i < W + 3 * S) ∨
        (Q ≤ g.addr i ∧ g.addr i < Q + 2 ^ 1000 * 3 * S) := by
  unfold cmpK
  split_ifs with h
  · obtain ⟨hd, ha, hc, hadr, -⟩ :=
      Classical.choose_spec (PerfORAM.compact_place hC w 3 S W Q (by norm_num) (mkW (w := w)) h.1 h.2)
    refine ⟨fun g hg => hd g (PerfORAM.mem_prune hg), fun g hg => ha g (PerfORAM.mem_prune hg),
      by rw [PerfORAM.prune_cost]; exact hc, fun g hg => ?_, fun g hg => hadr g (PerfORAM.mem_prune hg)⟩
    have := (List.mem_filter.1 hg).2
    simp only [ne_eq, decide_eq_true_eq] at this
    omega
  · exact ⟨det_nil, arity_nil 8, by simp [cost_nil], CkPos.pos_nil, fun g hg => by simp at hg⟩
theorem cmpK_run (hC : PerfORAM.CompactStmt) (S W Q : ℕ) (h : CmpH (w := w) S W Q) :
    ∃ σ : (Fin S → Bool) → Equiv.Perm (Fin S),
      (∀ x : Fin S → Rec w 3, OptCompact.IsTightCompaction (fun r => mkW (OptCompact.header (by norm_num) r)) x
        (x ∘ σ (fun i => mkW (OptCompact.header (by norm_num) (x i))))) ∧
      ∀ mem : Mem w, (∀ a, Q ≤ a → a < Q + 2 ^ 1000 * 3 * S → mem a = OblivRAM.Word.zero w) →
        runD (cmpK hC S W Q) mem = PerfORAM.writeRecs mem W (readRecs w 3 S W mem ∘
          σ (fun i => mkW (OptCompact.header (by norm_num) (readRecs w 3 S W mem i)))) := by
  have hs := Classical.choose_spec (PerfORAM.compact_place hC w 3 S W Q (by norm_num) (mkW (w := w)) h.1 h.2)
  obtain ⟨hd, -, -, -, σ, hT, hr⟩ := hs
  refine ⟨σ, hT, fun mem hz => ?_⟩
  unfold cmpK
  rw [dif_pos h, runD_prune hd]
  obtain ⟨t⟩ := CircC.tapeNE (Classical.choose
    (PerfORAM.compact_place hC w 3 S W Q (by norm_num) (mkW (w := w)) h.1 h.2))
  rw [← run_eq_runD _ hd t mem]
  exact hr mem t hz
theorem cpA_length (W k : ℕ) : (cpA W k).length = k := by simp [cpA]
theorem runD_fill (lo len : ℕ) (mem : Mem w) :
    runD (PerfORAM.Circ.fillC lo len (OblivRAM.Word.zero w)) mem =
      fun a => if lo ≤ a ∧ a < lo + len then OblivRAM.Word.zero w else mem a := by
  obtain ⟨t⟩ := CircC.tapeNE (PerfORAM.Circ.fillC lo len (OblivRAM.Word.zero w))
  rw [← run_eq_runD _ (PerfORAM.Circ.fillC_det _ _ _) t mem]
  exact PerfORAM.Circ.run_fillC lo _ len t mem
theorem arr_get {m : Mem w} {d n : ℕ} {l : List (Ent w)} (h : arr m d n = l) (j : ℕ) (hj : j < n) :
    entAt m d j = l[j]'(by rw [← h, arr_length]; exact hj) := by
  have := List.getElem_of_eq h (by rw [arr_length]; exact hj)
  simpa [arr] using this
theorem gC_at (A : List ℕ) (W : ℕ) (mem : Mem w) (hA : ∀ b ∈ A, b + 3 ≤ W ∨ W + 3 * A.length ≤ b)
    (j : ℕ) (hj : j < A.length) : entAt (runD (gC A W) mem) W j = nrm (entAt mem (A.getD j 0) 0) := by
  rw [arr_get (gC_spec A W mem hA).2 j hj, List.getElem_map, List.getD_eq_getElem _ _ hj]
theorem cpA_getD (W k j : ℕ) (hj : j < k) : (cpA W k).getD j 0 = W + 3 * j := by
  rw [List.getD_eq_getElem _ _ (by rw [cpA_length]; exact hj)]; simp [cpA]
def PreC (Z : List (Elem w)) : Prop :=
  ∀ i j (hi : i < Z.length) (hj : j < Z.length), i ≤ j → (Z[j]).isSome → (Z[i]).isSome
def outI (Z : List (Elem w)) (nT : ℕ) : Fin nT → Elem w :=
  fun j => if h : j.val < Z.length then Z[j.val] else none
end Headline.CircB
end
section
set_option autoImplicit false
namespace Headline.Exch
open Equiv
variable {α : Type}
section exch
variable [DecidableEq α] (mark : α → Bool) (z : α) {S T : ℕ}
  (σc : (Fin S → Bool) → Perm (Fin S))
def cmpT (y : Fin S → α) : Fin T → α :=
  fun j => if h : j.val < S then y (σc (fun i => mark (y i)) ⟨j.val, h⟩) else z
abbrev Gs (u : Fin T → α) := {ρ : Perm (Fin T) // ∀ i, mark (u i) = false → ρ i = i}
instance instNonemptyGs (u : Fin T → α) : Nonempty (Gs mark u) := ⟨⟨1, fun _ _ => rfl⟩⟩
end exch
end Headline.Exch
end
section
set_option autoImplicit false
namespace Headline.Shuf
open OblivCircuit PerfORAM PerfORAM.Circ Equiv
variable {w : ℕ}
theorem toReal_map {T β : Type} [Fintype T] [Nonempty T] (F : T → β) (y : β) :
    ((PMF.uniformOfFintype T).map F y).toReal = uprob (fun t => F t = y) := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
  unfold uprob
  simp only [ENNReal.toReal_natCast, div_eq_mul_inv]
  simp_rw [eq_comm (a := y)]
theorem map_eq_of_uprob {A B β : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (F : A → β) (G : B → β) (h : ∀ y, uprob (fun a => F a = y) = uprob (fun b => G b = y)) :
    (PMF.uniformOfFintype A).map F = (PMF.uniformOfFintype B).map G := by
  ext y
  have h1 := toReal_map F y
  have h2 := toReal_map G y
  rw [h y] at h1
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 (h1.trans h2.symm)
theorem range_of_map_eq {A B β : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (F : A → β) (G : B → β) (h : (PMF.uniformOfFintype A).map F = (PMF.uniformOfFintype B).map G)
    (a : A) : ∃ b, G b = F a := by
  have : F a ∈ ((PMF.uniformOfFintype A).map F).support := by
    rw [PMF.support_map]; exact ⟨a, by simp, rfl⟩
  rw [h, PMF.support_map] at this
  obtain ⟨b, -, hb⟩ := this
  exact ⟨b, hb⟩
def zW (Q B : ℕ) (mem : ℕ → Word w) : ℕ → Word w :=
  fun a => if Q ≤ a ∧ a < Q + B then Word.zero w else mem a
theorem renP_run (c0 : Circuit (Word w)) (s n B S Q : ℕ) (hs : 0 < s) (hB : c0.cost ≤ B)
    (h : S + s * n ≤ Q ∨ Q + B ≤ S) (t : (renP c0 (s * n) B S Q h).Tape) (mem : ℕ → Word w)
    (hz : ∀ a, Q ≤ a → a < Q + B → mem a = Word.zero w) (a : ℕ) (ha : ¬ (Q ≤ a ∧ a < Q + B)) :
    (renP c0 (s * n) B S Q h).run t mem a = writeRecs mem S (OptShuffle.output c0
      (tapeRen _ _ c0 (tapeRen _ _ (cmpC c0 (s * n)) t)) (readRecs w s n S mem)) a := by
  have hinj := placeMap_inj (s * n) B S Q h
  have hlt : ∀ g ∈ cmpC c0 (s * n), ∀ i, g.addr i < s * n + B := by
    intro g hg i; have := cmpC_addr_lt c0 (s * n) g hg i; omega
  unfold writeRecs
  by_cases hA : S ≤ a ∧ a < S + s * n
  · rw [dif_pos hA]
    obtain ⟨b, rfl⟩ : ∃ b, a = S + b := ⟨a - S, by omega⟩
    have hb : b < s * n := by omega
    have e1 := congrFun (run_renC_img (placeMap (s * n) B S Q) hinj (cmpC c0 (s * n)) t mem) b
    have hpb : placeMap (s * n) B S Q b = S + b := by simp [placeMap, hb]
    simp only [hpb] at e1
    unfold renP
    rw [e1, cmpC_spec c0 (s * n) (Word.zero w) _ _ (fun a h1 h2 => by
      apply hz
      · simp only [placeMap]; rw [if_neg (by omega), if_pos (by omega)]; omega
      · simp only [placeMap]; rw [if_neg (by omega), if_pos (by omega)]; omega) b hb]
    have hview : (fun b => if b < s * n then mem (placeMap (s * n) B S Q b) else Word.zero w) =
        loadRecs (readRecs w s n S mem) := by
      rw [← readRecs_view_load hs]
      funext b; split_ifs with h
      · simp [placeMap, h, Nat.add_comm]
      · rfl
    rw [hview]
    unfold OptShuffle.output readRecs
    congr 1
    have := Nat.div_add_mod b s
    simp only [Nat.add_sub_cancel_left]; omega
  · rw [dif_neg hA]
    apply run_untouched
    intro g hg i heq
    simp only [renP, renC, List.mem_map] at hg
    obtain ⟨g', hg', rfl⟩ := hg
    have := hlt g' hg' i
    revert heq
    show placeMap _ _ _ _ (g'.addr i) ≠ a
    unfold placeMap; split_ifs <;> omega
theorem uniform_map_snd {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] :
    (PMF.uniformOfFintype (A × B)).map Prod.snd = PMF.uniformOfFintype B := by
  have : (Prod.snd : A × B → B) = Prod.fst ∘ Equiv.prodComm A B := rfl
  rw [this, map_uniform_equiv, uniform_map_fst]
theorem readRecs_zW (s n S Q B : ℕ) (mem : ℕ → Word w) (h : S + s * n ≤ Q ∨ Q + B ≤ S) :
    readRecs w s n S (zW Q B mem) = readRecs w s n S mem := by
  funext i j
  simp only [readRecs, zW]
  have hi := i.2; have hj := j.2
  have : s * i.val + j.val < s * n := by
    calc s * i.val + j.val < s * i.val + s := by omega
      _ = s * (i.val + 1) := by ring
      _ ≤ s * n := Nat.mul_le_mul_left _ (by omega)
  rw [if_neg (by omega)]
theorem plc_law (c0 : Circuit (Word w)) (s n B S Q : ℕ) (hs : 0 < s) (hB : c0.cost ≤ B)
    (h : S + s * n ≤ Q ∨ Q + B ≤ S) (mem : ℕ → Word w) :
    RunD (plc c0 (s * n) B S Q) mem = (PMF.uniformOfFintype c0.Tape).map
      (fun u => writeRecs (zW Q B mem) S (OptShuffle.output c0 u (readRecs w s n S mem))) := by
  unfold plc
  rw [dif_pos h, RunD_prune]
  set A := fillC Q B (Word.zero w)
  set Bc := renP c0 (s * n) B S Q h
  set G := fun u => writeRecs (zW Q B mem) S (OptShuffle.output c0 u (readRecs w s n S mem))
  let φ : (A ++ (Bc ++ A)).Tape ≃ A.Tape × (c0.Tape × A.Tape) :=
    (tapeAppend A (Bc ++ A)).trans ((Equiv.refl _).prodCongr ((tapeAppend Bc A).trans
      (((tapeRen _ _ (cmpC c0 (s * n))).trans (tapeRen _ _ c0)).prodCongr (Equiv.refl _))))
  have hrun : (fun t => Circuit.run (A ++ (Bc ++ A)) t mem) = (G ∘ Prod.fst ∘ Prod.snd) ∘ φ := by
    funext t
    rw [run_append, run_append, run_fillC, run_fillC]
    funext a
    simp only [Function.comp, G, φ, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
      Prod.map_fst, Prod.map_snd, id]
    by_cases ha : Q ≤ a ∧ a < Q + B
    · rw [if_pos ha]
      unfold writeRecs
      rw [dif_neg (by omega)]
      simp only [zW]; rw [if_pos ha]
    · rw [if_neg ha]
      have := renP_run c0 s n B S Q hs hB h ((tapeAppend Bc A) (tapeAppend A (Bc ++ A) t).2).1 (zW Q B mem)
        (fun a h1 h2 => by simp only [zW]; rw [if_pos ⟨h1, h2⟩]) a ha
      rw [readRecs_zW s n S Q B mem h] at this
      exact this
  unfold RunD
  rw [hrun, map_uniform_equiv, ← PMF.map_comp, ← PMF.map_comp, uniform_map_snd, uniform_map_fst]
end Headline.Shuf
end
section
set_option autoImplicit false
namespace Headline.CircBS
open OblivRAM OblivRAMLib OblivHT OblivHT2 CombX.Call Headline.Dict Headline.DView Headline.Contr
open Headline.CircB OblivCircuit OptCompactLib Equiv
variable {w : ℕ}
theorem orp0_spec (hO : PerfORAM.ORPStmt) (n : ℕ) (h : n < 2 ^ w) :
    ∃ c : Circuit (OblivRAM.Word w), orp0 hO n = c ∧ c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 ^ 1003 * 3 * n * (Nat.clog 2 n + 1) ∧
      ∀ x : Fin n → Rec w 3, (PMF.uniformOfFintype c.Tape).map (fun t => OptShuffle.output c t x) =
        (PMF.uniformOfFintype (Perm (Fin n))).map (fun π : Perm (Fin n) => x ∘ π) := by
  refine ⟨_, by unfold orp0; rw [dif_pos h], ?_⟩
  obtain ⟨ha, hs, hc, hp⟩ := Classical.choose_spec (hO w 3 n (by norm_num) h)
  refine ⟨ha, hs, hc, fun x => Shuf.map_eq_of_uprob _ _ fun y => ?_⟩
  exact hp x y
theorem mul0_spec (hM : Shuf.MultiStmt) {k : ℕ} (ns : Fin k → ℕ) (h : ∑ i, ns i < 2 ^ w) :
    ∃ c : Circuit (OblivRAM.Word w), mul0 hM ns = c ∧ c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 ^ 1003 * 3 * ∑ i : Fin k, (k - (i : ℕ)) * ns i ∧
      ∀ x : Fin (∑ i, ns i) → Rec w 3,
        (PMF.uniformOfFintype (((i : Fin k) → Perm (Fin (ns i))) × c.Tape)).map
          (fun ω => OptShuffle.output c ω.2 (x ∘ OptShuffle.multiBlockPerm ns ω.1)) =
        (PMF.uniformOfFintype (Perm (Fin (∑ i, ns i)))).map (fun π : Perm (Fin (∑ i, ns i)) => x ∘ π) := by
  refine ⟨_, by unfold mul0; rw [dif_pos h], ?_⟩
  obtain ⟨ha, hs, hc, hp⟩ := Classical.choose_spec (hM w 3 k ns (by norm_num) h)
  exact ⟨ha, hs, hc, fun x => Shuf.map_eq_of_uprob _ _ fun y => hp x y⟩
def zR : Rec w 3 := fun _ => OblivRAM.Word.zero w
theorem rd0_spec (hR : Shuf.RDStmt) (n : ℕ) (h : n < 2 ^ w) :
    ∃ c : Circuit (OblivRAM.Word w), rd0 hR n = c ∧ c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 ^ 1002 * 3 * n ∧
      ∀ x : Fin n → Rec w 3, (∀ i, mkR (x i) = false → x i = zR) →
        (PMF.uniformOfFintype (Exch.Gs mkR x × c.Tape)).map
          (fun ω => OptShuffle.output c ω.2 (x ∘ ω.1.1)) =
        (PMF.uniformOfFintype (Perm (Fin n))).map (fun π : Perm (Fin n) => x ∘ π) := by
  refine ⟨_, by unfold rd0; rw [dif_pos h], ?_⟩
  obtain ⟨ha, hs, hc, hp⟩ := Classical.choose_spec (hR w 3 n (by norm_num) mkW h)
  exact ⟨ha, hs, hc, fun x hx => Shuf.map_eq_of_uprob _ _ fun y => hp zR x y hx⟩
section blocks
variable {k : ℕ} (ns : Fin k → ℕ) (bs : Fin k → ℕ)
theorem adrL_length : (adrL ns bs).length = ∑ i, ns i := by simp [adrL]
theorem adrL_getD (j : Fin (∑ i, ns i)) : (adrL ns bs).getD j 0 = adr ns bs j := by
  rw [List.getD_eq_getElem _ _ (by rw [adrL_length]; exact j.2)]
  simp [adrL]
def BDisj : Prop := ∀ i j : Fin k, i ≠ j → bs i + 3 * ns i ≤ bs j ∨ bs j + 3 * ns j ≤ bs i
theorem wB_aux (mem : Mem w) (y : (i : Fin k) → Fin (ns i) → Rec w 3) (hD : BDisj ns bs) :
    ∀ (l : List (Fin k)), l.Nodup →
      (∀ a, (∀ i ∈ l, a < bs i ∨ bs i + 3 * ns i ≤ a) →
        l.foldr (fun i m => PerfORAM.writeRecs m (bs i) (y i)) mem a = mem a) ∧
      ∀ i ∈ l, ∀ (r : Fin (ns i)) (c : Fin 3),
        l.foldr (fun i m => PerfORAM.writeRecs m (bs i) (y i)) mem (bs i + 3 * r + c) = y i r c := by
  intro l
  induction l with
  | nil => exact fun _ => ⟨fun _ _ => rfl, fun i hi => by simp at hi⟩
  | cons j l ih =>
    intro hnd
    obtain ⟨hj, hl⟩ := List.nodup_cons.1 hnd
    obtain ⟨h1, h2⟩ := ih hl
    refine ⟨fun a ha => ?_, fun i hi r c => ?_⟩
    · simp only [List.foldr_cons]
      rw [PerfORAM.writeRecs_apply_out _ _ _ _ (ha j (by simp))]
      exact h1 a fun i hi => ha i (by simp [hi])
    · simp only [List.foldr_cons]
      rcases List.mem_cons.1 hi with rfl | hi
      · exact PerfORAM.writeRecs_apply_in _ _ _ r c
      · have hne : i ≠ j := fun e => hj (e ▸ hi)
        have hr := r.2; have hc := c.2
        have hout : bs i + 3 * ↑r + ↑c < bs j ∨ bs j + 3 * ns j ≤ bs i + 3 * ↑r + ↑c := by
          rcases hD i j hne with h | h
          · left; nlinarith
          · right; omega
        rw [PerfORAM.writeRecs_apply_out _ _ _ _ hout]
        exact h2 i hi r c
theorem wB_in (mem : Mem w) (y : (i : Fin k) → Fin (ns i) → Rec w 3) (hD : BDisj ns bs)
    (i : Fin k) (r : Fin (ns i)) (c : Fin 3) : wB ns bs mem y (bs i + 3 * r + c) = y i r c :=
  (wB_aux ns bs mem y hD _ (List.nodup_finRange k)).2 i (List.mem_finRange i) r c
theorem cat_comp {α : Type} (y : (i : Fin k) → Fin (ns i) → α) (σs : (i : Fin k) → Perm (Fin (ns i))) :
    cat ns (fun i => y i ∘ σs i) = cat ns y ∘ OptShuffle.multiBlockPerm ns σs := by
  funext j
  simp only [cat, Function.comp, OptShuffle.multiBlockPerm, Equiv.trans_apply]
  rw [Equiv.symm_apply_apply]
  rfl
end blocks
def nrmA {n : ℕ} (x : Fin n → Rec w 3) : Fin n → Rec w 3 := fun j => nrm (x j)
theorem mkR_nrm (hw : 1 ≤ w) (r : Rec w 3) : mkR (nrm r) = mkR r := by
  have h1 := mk_nrm hw r
  rw [dec_nrm hw] at h1
  show mkW (nrm r 0) = mkW (r 0)
  rw [h1]
  unfold mkW decElem
  by_cases h : r 0 = Word.ofNat w 1
  · rw [if_pos h]; simp [h]
  · rw [if_neg h]; simp [h]
theorem nrm_dummy (hw : 1 ≤ w) (r : Rec w 3) (h : mkR (nrm r) = false) : nrm r = zR := by
  have h1 := mk_nrm hw r
  change mkW (nrm r 0) = false at h
  rw [h, dec_nrm hw] at h1
  unfold nrm
  cases hd : decElem r with
  | none => rfl
  | some kv => rw [hd] at h1; simp at h1
theorem RunD_detA {c c' : Circuit (OblivRAM.Word w)} (hc : c.Deterministic) (m : Mem w) :
    PerfORAM.RunD (c ++ c') m = PerfORAM.RunD c' (runD c m) := by
  rw [PerfORAM.RunD_append, PerfORAM.RunD_det c m (runD c m) (fun t => run_eq_runD c hc t m), PMF.pure_bind]
theorem RunD_detE {c : Circuit (OblivRAM.Word w)} (hc : c.Deterministic) (m : Mem w) :
    PerfORAM.RunD c m = PMF.pure (runD c m) :=
  PerfORAM.RunD_det c m (runD c m) (fun t => run_eq_runD c hc t m)
theorem RunD_plcA (c0 c' : Circuit (OblivRAM.Word w)) (s n B S Q : ℕ) (hs : 0 < s) (hB : c0.cost ≤ B)
    (h : S + s * n ≤ Q ∨ Q + B ≤ S) (m : Mem w) :
    PerfORAM.RunD (Shuf.plc c0 (s * n) B S Q ++ c') m = (PMF.uniformOfFintype c0.Tape).bind fun u =>
      PerfORAM.RunD c' (PerfORAM.writeRecs (Shuf.zW Q B m) S (OptShuffle.output c0 u (readRecs w s n S m))) := by
  rw [PerfORAM.RunD_append, Shuf.plc_law c0 s n B S Q hs hB h m, PMF.bind_map]; rfl
theorem det_zBlk_aux {k : ℕ} (bs rz : Fin k → ℕ) : ∀ l : List (Fin k),
    Circuit.Deterministic (l.flatMap fun i => PerfORAM.Circ.fillC (W := OblivRAM.Word w) (bs i) (rz i)
      (OblivRAM.Word.zero w)) ∧
    ∀ m : Mem w, runD (l.flatMap fun i => PerfORAM.Circ.fillC (bs i) (rz i) (OblivRAM.Word.zero w)) m =
      fun a => if ∃ i ∈ l, bs i ≤ a ∧ a < bs i + rz i then OblivRAM.Word.zero w else m a := by
  intro l
  induction l with
  | nil => exact ⟨fun g hg => by simp at hg, fun m => by funext a; rw [if_neg (by simp)]; rfl⟩
  | cons j l ih =>
    refine ⟨?_, fun m => ?_⟩
    · rw [List.flatMap_cons]; exact det_append (PerfORAM.Circ.fillC_det _ _ _) ih.1
    · rw [List.flatMap_cons, runD_append, runD_fill, ih.2]
      funext a
      by_cases h1 : bs j ≤ a ∧ a < bs j + rz j
      · rw [if_pos (show ∃ i ∈ j :: l, bs i ≤ a ∧ a < bs i + rz i from ⟨j, List.mem_cons_self .., h1⟩)]
        split_ifs <;> rfl
      · rw [if_neg h1]
        congr 1
        apply propext
        constructor
        · rintro ⟨i, hi, h⟩; exact ⟨i, List.mem_cons_of_mem _ hi, h⟩
        · rintro ⟨i, hi, h⟩
          rcases List.mem_cons.1 hi with rfl | hi
          · exact absurd h h1
          · exact ⟨i, hi, h⟩
theorem det_zBlk {k : ℕ} (bs rz : Fin k → ℕ) : (zBlk (w := w) bs rz).Deterministic :=
  (det_zBlk_aux bs rz _).1
theorem runD_zBlk {k : ℕ} (bs rz : Fin k → ℕ) (m : Mem w) :
    runD (zBlk bs rz) m = fun a => if ∃ i, bs i ≤ a ∧ a < bs i + rz i then OblivRAM.Word.zero w else m a := by
  unfold zBlk
  rw [(det_zBlk_aux bs rz (List.finRange k)).2 m]
  funext a; simp
section circ
variable (hO : PerfORAM.ORPStmt) (hM : Shuf.MultiStmt) (hC : PerfORAM.CompactStmt) (hR : Shuf.RDStmt)
  {k : ℕ} (ns bs rz : Fin (k + 1) → ℕ) (W Q tb tSp nT : ℕ)
def gath (mem : Mem w) : Fin (Sz ns) → Rec w 3 := fun j => nrm (entAt mem (adr ns bs j) 0)
def clean (mem : Mem w) : Mem w := fun a =>
  if (Q ≤ a ∧ a < Q + Bq ns nT) ∨ (W ≤ a ∧ a < W + 3 * Sz ns) ∨ (tb ≤ a ∧ a < tb + tSp) ∨
      (∃ i, bs i ≤ a ∧ a < bs i + rz i) then OblivRAM.Word.zero w else mem a
variable {ns bs rz W Q tb tSp nT}
theorem B_le (h : BSL (w := w) ns bs rz W Q tb tSp nT) :
    Bo ns ≤ Bq ns nT ∧ Bm ns ≤ Bq ns nT ∧ Bc ns ≤ Bq ns nT ∧ Br nT ≤ Bq ns nT := by
  unfold Bq; omega
theorem adr_lt (j : Fin (∑ i, ns i)) :
    ∃ i, bs i ≤ adr ns bs j ∧ adr ns bs j + 3 ≤ bs i + 3 * ns i := by
  refine ⟨(finSigmaFinEquiv.symm j).1, ?_, ?_⟩
  · unfold adr; omega
  · unfold adr; have := (finSigmaFinEquiv.symm j).2.2; omega
theorem hA_gath (h : BSL (w := w) ns bs rz W Q tb tSp nT) :
    ∀ b ∈ adrL ns bs, b + 3 ≤ W ∨ W + 3 * (adrL ns bs).length ≤ b := by
  intro b hb
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hb
  rw [adrL_length]
  obtain ⟨i, h1, h2⟩ := adr_lt (ns := ns) (bs := bs) j
  have := h.hrz i
  rcases h.hBW i with h3 | h3
  · left; omega
  · right; show W + 3 * Sz ns ≤ _; omega
theorem readRecs_gath (h : BSL (w := w) ns bs rz W Q tb tSp nT) (mem : Mem w) :
    readRecs w 3 (Sz ns) W (runD (gC (adrL ns bs) W) mem) = gath ns bs mem := by
  funext j c
  have e := congrFun (gC_at (adrL ns bs) W mem (hA_gath h) j (by rw [adrL_length]; exact j.2)) c
  simp only [entAt] at e
  simp only [readRecs, gath]
  rw [show W + 3 * (j : ℕ) + (c : ℕ) = W + 3 * j + c from rfl, e, adrL_getD]
theorem readRecs_zgath (h : BSL (w := w) ns bs rz W Q tb tSp nT) (mem : Mem w) :
    readRecs w 3 (Sz ns) W (runD (zBlk bs rz) (runD (gC (adrL ns bs) W) mem)) = gath ns bs mem := by
  rw [← readRecs_gath h mem, runD_zBlk]
  funext j c
  simp only [readRecs]
  have hj := j.2; have hc := c.2
  rw [if_neg]
  rintro ⟨i, h1, h2⟩
  rcases h.hBW i with h3 | h3 <;> omega
theorem rest_law (h : BSL (w := w) ns bs rz W Q tb tSp nT) :
    ∃ σc : (Fin (Sz ns) → Bool) → Perm (Fin (Sz ns)),
      (∀ y : Fin (Sz ns) → Rec w 3, ∀ i j : Fin (Sz ns), i ≤ j →
        mkR (y (σc (fun k => mkR (y k)) j)) = true → mkR (y (σc (fun k => mkR (y k)) i)) = true) ∧
      ∀ mem : Mem w, PerfORAM.RunD (rest hM hC hR ns bs rz W Q tb tSp nT) mem =
        (PMF.uniformOfFintype (mul0 hM ns).Tape).bind fun tm =>
          (PMF.uniformOfFintype (rd0 (w := w) hR nT).Tape).map fun tr =>
            PerfORAM.writeRecs (clean ns bs rz W Q tb tSp nT mem) tb
              (OptShuffle.output (rd0 hR nT) tr (Exch.cmpT (T := nT) mkR zR σc
                (nrmA (OptShuffle.output (mul0 hM ns) tm (gath ns bs mem))))) := by
  obtain ⟨σ, hT, hr⟩ := cmpK_run hC (Sz ns) W Q ⟨h.hS, by have := (B_le h).2.2.1; unfold Bc at this; rcases h.hWQ with h1 | h1 <;> [left; right] <;> omega⟩
  refine ⟨σ, fun y i j hij hj => (hT y).2 i j hij hj, fun mem => ?_⟩
  have hBl := B_le h
  have hcM : (mul0 (w := w) hM ns).cost ≤ Bm ns := by
    obtain ⟨c, hc, -, -, h1, -⟩ := mul0_spec (w := w) hM ns h.hS; rw [hc]; exact h1
  have hcR : (rd0 (w := w) hR nT).cost ≤ Br nT := by
    obtain ⟨c, hc, -, -, h1, -⟩ := rd0_spec (w := w) hR nT h.hnT; rw [hc]; exact h1
  have hWQm : W + 3 * Sz ns ≤ Q ∨ Q + Bm ns ≤ W := by rcases h.hWQ with h1 | h1 <;> [left; right] <;> omega
  have hTQr : tb + 3 * nT ≤ Q ∨ Q + Br nT ≤ tb := by
    have := h.hTs; rcases h.hQT with h1 | h1 <;> [right; left] <;> omega
  unfold rest
  rw [RunD_detA (det_gC _ _), RunD_detA (det_zBlk bs rz),
    RunD_plcA (mul0 hM ns) _ 3 (Sz ns) (Bm ns) W Q (by norm_num) hcM hWQm]
  refine congrArg (PMF.bind _) (funext fun tm => ?_)
  rw [RunD_detA (PerfORAM.Circ.fillC_det _ _ _), RunD_detA (cmpK_props hC _ _ _).1,
    RunD_detA (PerfORAM.Circ.fillC_det _ _ _), RunD_detA (det_gC _ _),
    RunD_plcA (rd0 hR nT) _ 3 nT (Br nT) tb Q (by norm_num) hcR hTQr]
  refine congrArg (PMF.bind _) (funext fun tr => ?_)
  rw [RunD_detE (det_append (PerfORAM.Circ.fillC_det _ _ _) (PerfORAM.Circ.fillC_det _ _ _))]
  refine congrArg PMF.pure ?_
  have hBl' := hBl
  obtain ⟨hBo, hBm, hBc, hBr⟩ := hBl'
  have hTs := h.hTs
  rw [readRecs_zgath h mem]
  set m1 := runD (gC (adrL ns bs) W) mem with hm1
  obtain ⟨hf1, -⟩ := gC_spec (adrL ns bs) W mem (hA_gath h)
  rw [adrL_length] at hf1
  set m1z := runD (zBlk bs rz) m1 with hm1z
  set y := OptShuffle.output (mul0 hM ns) tm (gath ns bs mem) with hy0
  set m2 := PerfORAM.writeRecs (Shuf.zW Q (Bm ns) m1z) W y with hm2
  rw [runD_fill Q (Bc ns)]
  set m3a : Mem w := fun a => if Q ≤ a ∧ a < Q + Bc ns then OblivRAM.Word.zero w else m2 a with hm3a
  have hy : readRecs w 3 (Sz ns) W m3a = y := by
    funext j c
    have hj := j.2; have hc := c.2
    have hlt : 3 * (j : ℕ) + c < 3 * Sz ns := by omega
    simp only [readRecs, m3a]
    rw [if_neg (by rcases h.hWQ with h1 | h1 <;> omega)]
    exact PerfORAM.writeRecs_apply_in _ _ _ j c
  rw [hr m3a (fun a h1 h2 => by simp only [m3a]; rw [if_pos ⟨h1, h2⟩]), hy]
  set σy := σ (fun i => mkW (OptCompact.header (by norm_num) (y i))) with hσy
  set m3 := PerfORAM.writeRecs m3a W (y ∘ σy) with hm3
  rw [runD_fill tb tSp]
  set m4a : Mem w := fun a => if tb ≤ a ∧ a < tb + tSp then OblivRAM.Word.zero w else m3 a with hm4a
  set kk := min nT (Sz ns) with hkk
  have hAk : ∀ b ∈ cpA W kk, b + 3 ≤ tb ∨ tb + 3 * (cpA W kk).length ≤ b := by
    intro b hb
    simp only [cpA, List.mem_map, List.mem_range] at hb
    obtain ⟨j, hj, rfl⟩ := hb
    rw [cpA_length]
    have : kk ≤ Sz ns := min_le_right _ _
    have : kk ≤ nT := min_le_left _ _
    rcases h.hWT with h1 | h1 <;> omega
  obtain ⟨hf5, -⟩ := gC_spec (cpA W kk) tb m4a hAk
  rw [cpA_length] at hf5
  set m4 := runD (gC (cpA W kk) tb) m4a with hm4
  have hmk : (fun k => mkR (nrmA y k)) = fun i => mkW (OptCompact.header (by norm_num) (y i)) := by
    funext i; exact mkR_nrm h.hw (y i)
  have hu : readRecs w 3 nT tb m4 = Exch.cmpT mkR zR σ (nrmA y) := by
    funext j c
    have hj := j.2; have hc := c.2
    simp only [readRecs, Exch.cmpT]
    rw [hmk]
    by_cases hjS : (j : ℕ) < Sz ns
    · rw [dif_pos hjS]
      have hjk : (j : ℕ) < kk := lt_min hj hjS
      have e := congrFun (gC_at (cpA W kk) tb m4a hAk j (by rw [cpA_length]; exact hjk)) c
      simp only [entAt] at e
      rw [← hm4] at e
      rw [e, cpA_getD W kk _ hjk]
      simp only [nrmA, ← hσy]
      congr 1
      funext c'
      simp only [entAt, m4a]
      have hc' := c'.2
      rw [if_neg (by rcases h.hWT with h1 | h1 <;> omega)]
      simp only [m3]
      rw [show W + 3 * (j : ℕ) + 3 * 0 + (c' : ℕ) = W + 3 * j + c' by ring]
      exact PerfORAM.writeRecs_apply_in _ _ _ ⟨j, hjS⟩ c'
    · rw [dif_neg hjS]
      rw [hf5 _ (Or.inr (by have : kk ≤ Sz ns := min_le_right _ _; omega))]
      simp only [m4a]
      rw [if_pos (by omega)]
      rfl
  rw [hu, runD_append, runD_fill Q (Bq ns nT), runD_fill W (3 * Sz ns)]
  set v := OptShuffle.output (rd0 hR nT) tr (Exch.cmpT mkR zR σ (nrmA y)) with hv
  funext a
  beta_reduce
  by_cases hA : tb ≤ a ∧ a < tb + 3 * nT
  · obtain ⟨i, c, rfl⟩ := PerfORAM.region_cases (s := 3) (n := nT) tb a hA
    have hi := i.2; have hc := c.2
    have n2 : ¬ (W ≤ tb + 3 * (i : ℕ) + c ∧ tb + 3 * (i : ℕ) + c < W + 3 * Sz ns) := by
      rcases h.hWT with h1 | h1 <;> omega
    have n3 : ¬ (Q ≤ tb + 3 * (i : ℕ) + c ∧ tb + 3 * (i : ℕ) + c < Q + Bq ns nT) := by
      rcases h.hQT with h1 | h1 <;> omega
    rw [if_neg n2, if_neg n3, PerfORAM.writeRecs_apply_in, PerfORAM.writeRecs_apply_in]
  · have hout : a < tb ∨ tb + 3 * nT ≤ a := by omega
    rw [PerfORAM.writeRecs_apply_out (clean ns bs rz W Q tb tSp nT mem) tb _ a hout,
      PerfORAM.writeRecs_apply_out (Shuf.zW Q (Br nT) m4) tb _ a hout]
    unfold clean
    beta_reduce
    by_cases hW : W ≤ a ∧ a < W + 3 * Sz ns
    · rw [if_pos hW, if_pos (Or.inr (Or.inl hW))]
    rw [if_neg hW]
    by_cases hQ : Q ≤ a ∧ a < Q + Bq ns nT
    · rw [if_pos hQ, if_pos (Or.inl hQ)]
    rw [if_neg hQ]
    have nQr : ¬ (Q ≤ a ∧ a < Q + Br nT) := fun h' => hQ ⟨h'.1, by omega⟩
    show (if Q ≤ a ∧ a < Q + Br nT then OblivRAM.Word.zero w else m4 a) = _
    rw [if_neg nQr, hf5 a (by have : kk ≤ nT := min_le_left _ _; omega)]
    show (if tb ≤ a ∧ a < tb + tSp then OblivRAM.Word.zero w else m3 a) = _
    by_cases hT' : tb ≤ a ∧ a < tb + tSp
    · rw [if_pos hT', if_pos (Or.inr (Or.inr (Or.inl hT')))]
    rw [if_neg hT']
    have hWo : a < W ∨ W + 3 * Sz ns ≤ a := by omega
    rw [hm3, PerfORAM.writeRecs_apply_out _ _ _ _ hWo]
    have nQc : ¬ (Q ≤ a ∧ a < Q + Bc ns) := fun h' => hQ ⟨h'.1, by omega⟩
    show (if Q ≤ a ∧ a < Q + Bc ns then OblivRAM.Word.zero w else m2 a) = _
    rw [if_neg nQc, hm2, PerfORAM.writeRecs_apply_out _ _ _ _ hWo]
    have nQm : ¬ (Q ≤ a ∧ a < Q + Bm ns) := fun h' => hQ ⟨h'.1, by omega⟩
    show (if Q ≤ a ∧ a < Q + Bm ns then OblivRAM.Word.zero w else m1z a) = _
    rw [if_neg nQm, hm1z, runD_zBlk]
    beta_reduce
    by_cases hB : ∃ i, bs i ≤ a ∧ a < bs i + rz i
    · rw [if_pos hB, if_pos (Or.inr (Or.inr (Or.inr hB)))]
    rw [if_neg hB, if_neg (show ¬ ((Q ≤ a ∧ a < Q + Bq ns nT) ∨ (W ≤ a ∧ a < W + 3 * Sz ns) ∨
      (tb ≤ a ∧ a < tb + tSp) ∨ ∃ i, bs i ≤ a ∧ a < bs i + rz i) from fun h' => by
        rcases h' with h' | h' | h' | h'
        · exact hQ h'
        · exact hW h'
        · exact hT' h'
        · exact hB h')]
    exact hf1 a hWo
end circ
end Headline.CircBS
end
section
set_option autoImplicit false
namespace Headline.CircBS
open OblivRAM OblivRAMLib OblivHT OblivHT2 CombX.Call Headline.Dict Headline.DView Headline.Contr
open Headline.CircB OblivCircuit OptCompactLib Equiv
variable {w : ℕ}
theorem univ_sig {k : ℕ} (ns : Fin k → ℕ) :
    (Finset.univ : Finset ((i : Fin k) × Fin (ns i))).val =
      Multiset.sigma Finset.univ.val (fun i => (Finset.univ : Finset (Fin (ns i))).val) := by
  rw [← Finset.univ_sigma_univ]; rfl
theorem cat_perm {k : ℕ} (ns : Fin k → ℕ) (Y : (i : Fin k) → Fin (ns i) → Elem w) :
    (List.ofFn (cat ns Y)).Perm (flatS (List.ofFn fun i => (⟨ns i, Y i⟩ : Σ n, Fin n → Elem w))) := by
  rw [← Multiset.coe_eq_coe, flatS, ← Multiset.coe_bind, ← Fin.univ_val_map, ← Fin.univ_val_map]
  simp only [← Fin.univ_val_map]
  have e : cat ns Y = (fun s : (i : Fin k) × Fin (ns i) => Y s.1 s.2) ∘ finSigmaFinEquiv.symm := rfl
  rw [e, ← Multiset.map_map, Multiset.map_univ_val_equiv, univ_sig, Multiset.sigma, Multiset.map_bind,
    Multiset.bind_map]
  congr 1; funext i
  rw [Multiset.map_map]; rfl
theorem load_of_perm (Z : List (Elem w)) (As : List (Σ n, Fin n → Elem w)) (nT : ℕ)
    (hZ : Z.Perm (flatS As)) (hpre : PreC Z) (hok : SrcOk As nT) :
    DistinctKeys (outI Z nT) ∧ ∀ k : OblivRAM.Word w, findKey (outI Z nT) k = nwFind k As := by
  have hD : SrcD As := ⟨hok.1, hok.2.1⟩
  have hc : Z.countP (fun o => o.isSome) ≤ nT := by
    rw [hZ.countP_eq, flatS_count]; exact hok.2.2
  have hnd : (Z.filterMap kOf).Nodup := ((hZ.filterMap kOf).nodup_iff).2 (flatS_nodup As hD)
  have hmem : ∀ kv, (∃ j, outI Z nT j = some kv) ↔ some kv ∈ flatS As := by
    intro kv; rw [← hZ.mem_iff]; constructor
    · rintro ⟨j, hj⟩
      unfold outI at hj
      split_ifs at hj with h
      rw [← hj]; exact List.getElem_mem _
    · intro hm
      obtain ⟨j, hj, e⟩ := List.getElem_of_mem hm
      have hlt := pre_lt Z nT hpre hc j hj (by rw [e]; rfl)
      exact ⟨⟨j, hlt⟩, by simp only [outI]; rw [dif_pos hj, e]⟩
  have hDI : DistinctKeys (outI Z nT) := by
    intro i j k v v' hi hj
    unfold outI at hi hj
    split_ifs at hi hj with h1 h2
    exact Fin.ext (nd_pos (b := k) kOf Z hnd i j h1 h2 (by simp [kOf, hi]) (by simp [kOf, hj]))
  refine ⟨hDI, fun k => Option.ext fun v => ?_⟩
  rw [findKey_iff _ hDI, nwFind_iff k v As hD]
  constructor
  · rintro ⟨i, hi⟩
    exact (mem_flatS As _).1 ((hmem _).1 ⟨i, hi⟩)
  · rintro ⟨B, hB, j, hj⟩
    exact (hmem _).2 ((mem_flatS As _).2 ⟨B, hB, j, hj⟩)
theorem dk_comp {n : ℕ} (J : Fin n → Elem w) (π : Perm (Fin n)) (h : DistinctKeys J) :
    DistinctKeys (J ∘ π) := fun i j k v v' hi hj => π.injective (h _ _ k v v' hi hj)
theorem findKey_comp {n : ℕ} (J : Fin n → Elem w) (π : Perm (Fin n)) (h : DistinctKeys J) (k : OblivRAM.Word w) :
    findKey (J ∘ π) k = findKey J k := by
  have h' := dk_comp J π h
  cases e : findKey J k with
  | none =>
    rw [findKey_none_iff] at e ⊢
    exact fun i v hi => e (π i) v hi
  | some v =>
    obtain ⟨i, hi⟩ := (findKey_iff J h k v).1 e
    exact (findKey_iff _ h' k v).2 ⟨π.symm i, by simp [hi]⟩
theorem out_perm {A : Type} [Fintype A] [Nonempty A] {n : ℕ} (F : A → Fin n → Rec w 3) (x : Fin n → Rec w 3)
    (h : (PMF.uniformOfFintype A).map F = (PMF.uniformOfFintype (Perm (Fin n))).map (fun π : Perm (Fin n) => x ∘ π))
    (a : A) : ∃ π : Perm (Fin n), F a = x ∘ π := by
  obtain ⟨π, hπ⟩ := Shuf.range_of_map_eq F (fun π : Perm (Fin n) => x ∘ π) h a
  exact ⟨π, hπ.symm⟩
theorem enc_nrm (hw : 1 ≤ w) (r : Rec w 3) : encElem (decElem (nrm r)) = nrm r := by
  unfold nrm; rw [CircA1.decElem_encElem' hw]
theorem zR_enc : (zR : Rec w 3) = encElem none := rfl
theorem dec_zR (hw : 1 ≤ w) : decElem (zR : Rec w 3) = none := by
  rw [zR_enc, CircA1.decElem_encElem' hw]
theorem mkR_dec (hw : 1 ≤ w) (r : Rec w 3) : mkR (nrm r) = (decElem (nrm r)).isSome :=
  mk_nrm hw r
section load
variable (hO : PerfORAM.ORPStmt) (hM : Shuf.MultiStmt) (hC : PerfORAM.CompactStmt) (hR : Shuf.RDStmt)
  {k : ℕ} {ns bs rz : Fin (k + 1) → ℕ} {W Q tb tSp nT : ℕ}
noncomputable def srcB (ns bs : Fin (k + 1) → ℕ) (mem : Mem w) : List (Σ n, Fin n → Elem w) :=
  List.ofFn fun i => (⟨ns i, readArrAt (bs i) (ns i) mem⟩ : Σ n, Fin n → Elem w)
theorem cBs_load (h : BSL (w := w) ns bs rz W Q tb tSp nT) (mem : Mem w)
    (t : Circuit.Tape (cBs hO hM hC hR ns bs rz W Q tb tSp nT))
    (hok : SrcOk (srcB ns bs mem) nT) :
    ∃ I : Fin nT → Elem w, view tb tSp (Circuit.run (cBs hO hM hC hR ns bs rz W Q tb tSp nT) t mem) = loadArr I ∧
      DistinctKeys I ∧ ∀ k : OblivRAM.Word w, findKey I k = nwFind k (srcB ns bs mem) := by
  have hw := h.hw
  obtain ⟨σc, hT, hrest⟩ := rest_law hM hC hR h
  have hn0 : ns 0 < 2 ^ w := lt_of_le_of_lt (Finset.single_le_sum (fun i _ => Nat.zero_le (ns i))
    (Finset.mem_univ 0)) h.hS
  obtain ⟨cO, hcO, -, -, hcostO, hlawO⟩ := orp0_spec (w := w) hO (ns 0) hn0
  obtain ⟨cM, hcM, -, -, -, hlawM⟩ := mul0_spec (w := w) hM ns h.hS
  obtain ⟨cR, hcR, -, -, -, hlawR⟩ := rd0_spec (w := w) hR nT h.hnT
  rw [hcM, hcR] at hrest
  have hBo : Bo ns ≤ Bq ns nT := (B_le h).1
  have hO0 : bs 0 + 3 * ns 0 ≤ Q ∨ Q + Bo ns ≤ bs 0 := by
    have := h.hrz 0; rcases h.hBQ 0 with h1 | h1 <;> [left; right] <;> omega
  have hsup : Circuit.run (cBs hO hM hC hR ns bs rz W Q tb tSp nT) t mem ∈
      (PerfORAM.RunD (cBs hO hM hC hR ns bs rz W Q tb tSp nT) mem).support := by
    unfold PerfORAM.RunD; rw [PMF.support_map]; exact ⟨t, by simp, rfl⟩
  set out := Circuit.run (cBs hO hM hC hR ns bs rz W Q tb tSp nT) t mem with hout
  clear_value out
  have hlaw : PerfORAM.RunD (cBs hO hM hC hR ns bs rz W Q tb tSp nT) mem =
      (PMF.uniformOfFintype cO.Tape).bind fun u => PerfORAM.RunD (rest hM hC hR ns bs rz W Q tb tSp nT)
        (PerfORAM.writeRecs (Shuf.zW Q (Bo ns) mem) (bs 0)
          (OptShuffle.output cO u (readRecs w 3 (ns 0) (bs 0) mem))) := by
    unfold cBs; rw [hcO, RunD_plcA cO _ 3 (ns 0) (Bo ns) (bs 0) Q (by norm_num) hcostO hO0]
  rw [hlaw, PMF.mem_support_bind_iff] at hsup
  obtain ⟨u, -, hsup⟩ := hsup
  set x0 := readRecs w 3 (ns 0) (bs 0) mem with hx0
  obtain ⟨π0, hπ0⟩ := out_perm (fun u => OptShuffle.output cO u x0) x0 (hlawO x0) u
  rw [hπ0] at hsup
  set m' := PerfORAM.writeRecs (Shuf.zW Q (Bo ns) mem) (bs 0) (x0 ∘ π0) with hm'
  rw [hrest, PMF.mem_support_bind_iff] at hsup
  obtain ⟨tm, -, hsup⟩ := hsup
  rw [PMF.support_map] at hsup
  obtain ⟨tr, -, hsup⟩ := hsup
  set g := gath ns bs m' with hg
  let e1 := OptShuffle.multiBlockPerm ns (fun _ => (1 : Perm (Fin _)))
  obtain ⟨π1, hπ1⟩ := out_perm (fun ω : ((i : Fin (k + 1)) → Perm (Fin (ns i))) × cM.Tape =>
      OptShuffle.output cM ω.2 ((g ∘ e1.symm) ∘ OptShuffle.multiBlockPerm ns ω.1)) (g ∘ e1.symm)
    (hlawM (g ∘ e1.symm)) ((fun _ => 1), tm)
  have hg1 : (g ∘ ⇑e1.symm) ∘ ⇑(OptShuffle.multiBlockPerm ns (fun _ => (1 : Perm (Fin _)))) = g := by
    funext j; simp [e1]
  simp only [hg1] at hπ1
  set y := nrmA (OptShuffle.output cM tm g) with hy
  set mk := fun j => mkR (y j) with hmk
  set xc : Fin nT → Rec w 3 := Exch.cmpT mkR zR σc y with hxc
  have hxcz : ∀ i, mkR (xc i) = false → xc i = zR := by
    intro i hi
    simp only [hxc, Exch.cmpT] at hi ⊢
    split_ifs at hi ⊢ with h1
    · simp only [hy, nrmA] at hi ⊢; exact nrm_dummy hw _ (by rw [mkR_nrm hw] at hi ⊢; exact hi)
    · rfl
  obtain ⟨π2, hπ2⟩ := out_perm (fun ω : Exch.Gs mkR xc × cR.Tape => OptShuffle.output cR ω.2 (xc ∘ ω.1.1)) xc
    (hlawR xc hxcz) (⟨1, fun _ _ => rfl⟩, tr)
  simp only [Equiv.Perm.coe_one, Function.comp_id] at hπ2
  beta_reduce at hsup
  rw [hπ2] at hsup
  subst hsup
  set Z : List (Elem w) := List.ofFn fun j => decElem (y (σc mk j)) with hZ
  have hy_enc : ∀ j, encElem (decElem (y j)) = y j := fun j => by simp only [hy, nrmA]; exact enc_nrm hw _
  have hxc_dec : (fun j => decElem (xc j)) = outI Z nT := by
    funext j
    simp only [hxc, Exch.cmpT, outI, hZ, List.length_ofFn]
    split_ifs with h1
    · simp [hmk]
    · exact dec_zR hw
  refine ⟨outI Z nT ∘ π2, ?_, ?_⟩
  ·
    funext a
    unfold view loadArr
    by_cases ha : a < 3 * nT
    · have hTs := h.hTs
      rw [if_pos (by omega), dif_pos ha]
      have e : tb + a = tb + 3 * (a / 3 : ℕ) + (a % 3 : ℕ) := by omega
      rw [e, PerfORAM.writeRecs_apply_in (s := 3) (n := nT) _ tb (xc ∘ π2) ⟨a / 3, by omega⟩
        ⟨a % 3, Nat.mod_lt _ (by norm_num)⟩]
      simp only [Function.comp_apply]
      rw [← hxc_dec]
      show _ = encElem (decElem (xc (π2 ⟨a / 3, _⟩))) ⟨a % 3, _⟩
      congr 1
      simp only [hxc, Exch.cmpT]
      split_ifs with h1
      · exact congrFun (hy_enc _).symm _
      · rw [dec_zR hw]; rfl
    · rw [dif_neg ha]
      split_ifs with hb
      · rw [PerfORAM.writeRecs_apply_out _ _ _ _ (Or.inr (by omega))]
        unfold clean; rw [if_pos (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))]
      · rfl
  set σs : (i : Fin (k + 1)) → Perm (Fin (ns i)) := Function.update (fun _ => 1) 0 π0 with hσs
  have hs0 : σs 0 = π0 := by rw [hσs]; exact Function.update_self _ _ _
  have hsi : ∀ i, i ≠ 0 → σs i = 1 := fun i hi => by rw [hσs]; exact Function.update_of_ne hi _ _
  have hY' : ∀ (i : Fin (k + 1)) (r : Fin (ns i)),
      readArrAt (bs i) (ns i) m' r = readArrAt (bs i) (ns i) mem (σs i r) := by
    intro i r
    have hD : BDisj ns bs := fun i j hij => by
      have := h.hrz i; have := h.hrz j; rcases h.hRD i j hij with h1 | h1 <;> [left; right] <;> omega
    simp only [readArrAt]
    congr 1; funext c
    have hr := r.2; have hc := c.2; have hri := h.hrz i
    by_cases hi : i = 0
    · subst hi
      rw [hs0, hm']
      rw [PerfORAM.writeRecs_apply_in (s := 3) _ (bs 0) (x0 ∘ π0) r c]
      simp only [Function.comp_apply, hx0, readRecs]
    · rw [hsi i hi, Equiv.Perm.coe_one, id, hm', PerfORAM.writeRecs_apply_out]
      · simp only [Shuf.zW]
        rw [if_neg (by rcases h.hBQ i with h1 | h1 <;> omega)]
      · have := h.hrz 0
        rcases h.hRD i 0 hi with h1 | h1 <;> omega
  have hgY : (fun j => decElem (g j)) = cat ns (fun i r => readArrAt (bs i) (ns i) mem (σs i r)) := by
    funext j
    simp only [hg, gath, cat, dec_nrm hw]
    rw [← hY']
    simp only [readArrAt, entAt]
    congr 1
  have hcat : cat ns (fun i r => readArrAt (bs i) (ns i) mem (σs i r)) =
      cat ns (fun i => readArrAt (bs i) (ns i) mem) ∘ OptShuffle.multiBlockPerm ns σs :=
    cat_comp ns (fun i => readArrAt (bs i) (ns i) mem) _
  have hZp : Z.Perm (flatS (srcB ns bs mem)) := by
    have p1 : Z.Perm (List.ofFn fun j => decElem (y j)) := by
      rw [hZ]; exact Equiv.Perm.ofFn_comp_perm (σc mk) (fun j => decElem (y j))
    have e2 : (fun j => decElem (y j)) = (fun j => decElem (g j)) ∘ e1.symm ∘ π1 := by
      funext j
      simp only [hy, nrmA, dec_nrm hw, hπ1, Function.comp_apply]
    have p2 : (List.ofFn fun j => decElem (y j)).Perm (List.ofFn fun j => decElem (g j)) := by
      rw [e2]
      refine (Equiv.Perm.ofFn_comp_perm (e1.symm * π1) _).trans ?_
      rfl
    have p3 : (List.ofFn fun j => decElem (g j)).Perm (List.ofFn (cat ns fun i => readArrAt (bs i) (ns i) mem)) := by
      rw [hgY, hcat]
      exact Equiv.Perm.ofFn_comp_perm _ _
    exact p1.trans (p2.trans (p3.trans (cat_perm ns _)))
  have hpre : PreC Z := by
    intro i j hi hj hij hs
    simp only [hZ, List.getElem_ofFn] at hs ⊢
    have hsy : ∀ q, mkR (y q) = (decElem (y q)).isSome := fun q => by
      simp only [hy, nrmA]; exact mkR_dec hw _
    have := hT y ⟨i, by simpa [hZ] using hi⟩ ⟨j, by simpa [hZ] using hj⟩ hij
    rw [← hsy]; rw [← hsy] at hs
    exact this hs
  obtain ⟨hDI, hfk⟩ := load_of_perm Z (srcB ns bs mem) nT hZp hpre hok
  exact ⟨dk_comp _ π2 hDI, fun k => by rw [findKey_comp _ π2 hDI, hfk]⟩
end load
end Headline.CircBS
end
section
set_option autoImplicit false
namespace Headline.HSched
open Headline.Access Headline.Rebuild Headline.GRun
section counter
variable (P0 K : ℕ)
variable {P0}
theorem div_acc (_hP : 0 < P0) {c : ℕ} (h : due P0 (c + 1) = false) : (c + 1) / P0 = c / P0 := by
  rw [Nat.succ_div, if_neg]; · rfl
  intro hd
  simp only [due, decide_eq_false_iff_not, not_and] at h
  exact h (Nat.succ_pos c) (Nat.mod_eq_zero_of_dvd hd)
theorem cDs_eq (hP : 0 < P0) : ∀ c, cDs (due P0) c = c % P0
  | 0 => by simp [cDs]
  | c + 1 => by
    simp only [cDs]
    by_cases hd : due P0 (c + 1) = true
    · rw [if_pos hd]
      simp only [due, decide_eq_true_eq] at hd
      exact hd.2.symm
    · rw [if_neg hd, cDs_eq hP c]
      have hd' : due P0 (c + 1) = false := by simpa using hd
      have e := div_acc hP hd'
      have h1 := Nat.mod_add_div (c + 1) P0
      have h2 := Nat.mod_add_div c P0
      rw [e] at h1; omega
end counter
theorem bt_tgt (K : ℕ) {r : ℕ} (hr : 1 ≤ r) : bt K r (tgt K r) = r :=
  Nat.findGreatest_eq ⟨hr, rfl⟩
theorem bt_succ (K r i : ℕ) (h : tgt K (r + 1) ≠ i) : bt K (r + 1) i = bt K r i := by
  unfold bt
  rw [Nat.findGreatest_succ, if_neg (fun h' => h h'.2)]
end Headline.HSched
end
section
set_option autoImplicit false
namespace Headline.WOram
open OblivRAM OblivHT OblivHT2 OblivRAMLib Headline.Lazy Headline.WSys
variable {w K m₁ m₂ : ℕ}
@[simp] theorem rsA_extA {n : ℕ} (I : Fin n → Elem w) : rsA n (extA I) = I := by
  funext j; simp [rsA, extA, j.2]
def Ev.off {Lab : Type} (X : ℕ) : Ev Lab → Prop
  | .bld i => i ≠ X
  | .lk i => i ≠ X
  | .ext i => i ≠ X
  | _ => True
def Ev.isX {Lab : Type} (X : ℕ) : Ev Lab → Bool
  | .bld i => decide (i = X)
  | .lk i => decide (i = X)
  | .ext i => decide (i = X)
  | _ => false
section steps
variable (P : WPar w K m₁ m₂) (k : ℕ) (O : Oracle w)
theorem runF_append (l₁ l₂ : List (Ev P.Lab)) (ω : P.St) :
    runF P k O (l₁ ++ l₂) ω = (runF P k O l₁ ω).bind (runF P k O l₂) := by
  induction l₁ generalizing ω with
  | nil => simp only [List.nil_append, runF, PMF.pure_bind]
  | cons e l ih =>
    simp only [List.cons_append, runF, PMF.bind_bind]
    congr 1; funext ω'; exact ih ω'
end steps
section dead
theorem bind_congr_supp {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]
end dead
section tape
theorem map_const' {α β : Type} (p : PMF α) (b : β) : p.map (fun _ => b) = PMF.pure b :=
  PMF.map_const _ _
end tape
end Headline.WOram
end
section
set_option autoImplicit false
namespace Headline.WSched
open OblivRAM OblivRAMLib Headline.WOram Headline.WHyb Headline.HSched
section alive
variable (K : ℕ)
theorem alive_iff (b r : ℕ) :
    aliveB K b r = true ↔ fullR K r (tgt K b) = true ∧ bt K r (tgt K b) = b := by
  simp [aliveB]
theorem alive_self {b : ℕ} (hb : 1 ≤ b) : aliveB K b b = true := by
  obtain ⟨r, rfl⟩ : ∃ r, b = r + 1 := ⟨b - 1, by omega⟩
  rw [alive_iff]
  exact ⟨by simp [fullR], bt_tgt K hb⟩
theorem alive_le {b r : ℕ} (h : aliveB K b r = true) : 1 ≤ b ∧ b ≤ r := by
  rw [alive_iff] at h
  obtain ⟨h1, -, h3⟩ := fullR_bt K r _ h.1
  rw [h.2] at h1 h3; exact ⟨h1, h3⟩
theorem fullR_succ_ne {r i : ℕ} (h : tgt K (r + 1) ≠ i) :
    fullR K (r + 1) i = (fullR K r i && decide (tgt K (r + 1) < i)) := by
  simp only [fullR]
  have : decide (i = tgt K (r + 1)) = false := by simp; omega
  rw [this, Bool.or_false]
theorem alive_succ {b r : ℕ} (h : aliveB K b (r + 1) = true) : r + 1 = b ∨ aliveB K b r = true := by
  rw [alive_iff] at h ⊢
  by_cases ht : tgt K (r + 1) = tgt K b
  · left
    have h2 := h.2
    rw [← ht, bt_tgt K (by omega)] at h2
    exact h2
  · right
    rw [bt_succ K r _ ht] at h
    refine ⟨?_, h.2⟩
    have := h.1
    rw [fullR_succ_ne K ht] at this
    simp only [Bool.and_eq_true] at this
    exact this.1
theorem alive_mono {b : ℕ} : ∀ r, aliveB K b r = true → ∀ r', b ≤ r' → r' ≤ r → aliveB K b r' = true
  | 0, h, r', _, _ => by have := alive_le K h; omega
  | r + 1, h, r', h1, h2 => by
    by_cases hr : r' = r + 1
    · subst hr; exact h
    · rcases alive_succ K h with e | e
      · omega
      · exact alive_mono r e r' h1 (by omega)
theorem alive_lvl {b X r : ℕ} (hb : aliveB K b r = true) (hX : aliveB K X r = true) (hbX : b < X) :
    tgt K X < tgt K b := by
  have hXr := alive_le K hX
  have hbX' := alive_mono K r hb X (by omega) hXr.2
  obtain ⟨q, rfl⟩ : ∃ q, X = q + 1 := ⟨X - 1, by omega⟩
  rw [alive_iff] at hbX'
  by_cases ht : tgt K (q + 1) = tgt K b
  · have h2 := hbX'.2
    rw [← ht, bt_tgt K (by omega)] at h2
    omega
  · have := hbX'.1
    rw [fullR_succ_ne K ht] at this
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2
end alive
section filt
variable {Lab : Type} {P0 K : ℕ} (G : Glue Lab) (T : ℕ)
theorem envs_filter (X : ℕ) (l : List Lab) : (envs l).filter (Ev.isX X) = [] := by
  simp [envs, List.filter_map, Function.comp_def, Ev.isX]
theorem flatMap_single {β : Type} (t : ℕ) (L : List β) :
    ∀ n, (List.range n).flatMap (fun i => if i = t then L else []) = if t < n then L else []
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_single t L n]
    by_cases h : t < n
    · simp [h, show t < n + 1 by omega, show n ≠ t by omega]
    · by_cases h' : t = n
      · subst h'; simp
      · simp [h, show ¬ t < n + 1 by omega, show n ≠ t by omega]
theorem filt_lks (hK : 0 < K) (X c : ℕ) :
    (lks P0 K G T c).filter (Ev.isX X) =
      if aliveB K X (c / P0) = true then Ev.lk X :: extIf P0 K T c X else [] := by
  unfold lks
  rw [List.filter_flatMap]
  rw [List.flatMap_congr (g := fun i => if i = tgt K X then
      (if aliveB K X (c / P0) = true then Ev.lk X :: extIf P0 K T c X else []) else []) ?_]
  · rw [flatMap_single, if_pos (tgt_lt hK X)]
  · intro i _
    simp only [lvl, List.filter_append, envs_filter, List.nil_append]
    by_cases hf : fullR K (c / P0) i = true
    · rw [if_pos hf]
      by_cases hb : bt K (c / P0) i = X
      · have ht : tgt K X = i := by rw [← hb]; exact (fullR_bt K _ i hf).2.1
        have ha : aliveB K X (c / P0) = true := by rw [alive_iff, ht]; exact ⟨hf, hb⟩
        rw [if_pos ht.symm, if_pos ha, hb]
        simp [Ev.isX, extIf]
      · rw [List.filter_cons]
        have h1 : (Ev.lk (bt K (c / P0) i) : Ev Lab).isX X = false := by simp [Ev.isX, hb]
        have h2 : (extIf P0 K T c (bt K (c / P0) i) : List (Ev Lab)).filter (Ev.isX X) = [] := by
          unfold extIf; split_ifs <;> simp [Ev.isX, hb]
        rw [if_neg (by simp [h1]), h2]
        split_ifs with hi ha
        · subst hi; exact absurd ((alive_iff K X _).1 ha).2 hb
        · rfl
        · rfl
    · rw [if_neg hf]
      split_ifs with hi ha
      · subst hi; exact absurd ((alive_iff K X _).1 ha).1 hf
      · rfl
      · rfl
theorem filt_rbd (X c : ℕ) :
    (rbd P0 G T c).filter (Ev.isX X) =
      if due P0 (c + 1) = true ∧ (c + 1) / P0 = X then
        Ev.bld X :: (if c + 1 = T then [Ev.ext X] else []) else [] := by
  unfold rbd
  by_cases hd : due P0 (c + 1) = true
  · rw [if_pos hd]
    by_cases hq : (c + 1) / P0 = X
    · rw [if_pos (show due P0 (c + 1) = true ∧ (c + 1) / P0 = X from ⟨hd, hq⟩)]
      subst hq
      by_cases hT : c + 1 = T
      · rw [if_pos hT]; simp [envs_filter, Ev.isX]
      · rw [if_neg hT]; simp [envs_filter, Ev.isX]
    · rw [if_neg (show ¬ (due P0 (c + 1) = true ∧ (c + 1) / P0 = X) from fun h => hq h.2)]
      by_cases hT : c + 1 = T
      · rw [if_pos hT]; simp [envs_filter, Ev.isX, hq]
      · rw [if_neg hT]; simp [envs_filter, Ev.isX, hq]
  · rw [if_neg hd, if_neg (show ¬ (due P0 (c + 1) = true ∧ (c + 1) / P0 = X) from fun h => hd h.1)]; rfl
theorem filt_acc (hK : 0 < K) (X c : ℕ) :
    (acc P0 K G T c).filter (Ev.isX X) =
      (if aliveB K X (c / P0) = true then Ev.lk X :: extIf P0 K T c X else []) ++
      (if due P0 (c + 1) = true ∧ (c + 1) / P0 = X then
        Ev.bld X :: (if c + 1 = T then [Ev.ext X] else []) else []) := by
  simp only [acc, List.filter_append, envs_filter, filt_lks G T hK, filt_rbd G T, List.nil_append,
    List.append_nil]
theorem cnt_props (Q : ℕ → Bool) (a : ℕ) (hd : ∀ c c', a ≤ c' → c' ≤ c → Q c = true → Q c' = true) :
    ∀ n, ((List.range' a n).filter Q).length ≤ n ∧
      (∀ c, a ≤ c → c < a + ((List.range' a n).filter Q).length → Q c = true) ∧
      (((List.range' a n).filter Q).length < n → Q (a + ((List.range' a n).filter Q).length) = false)
  | 0 => ⟨by simp, fun c h1 h2 => by simp at h2; omega, fun h => by simp at h⟩
  | n + 1 => by
    obtain ⟨h1, h2, h3⟩ := cnt_props Q a hd n
    rw [List.range'_1_concat, List.filter_append]
    set m := ((List.range' a n).filter Q).length with hm
    by_cases hq : Q (a + n) = true
    · have hmn : m = n := by
        by_contra hne
        have := h3 (by omega)
        rw [hd (a + n) (a + m) (by omega) (by omega) hq] at this; exact absurd this (by simp)
      simp only [List.filter_cons, hq, if_true, List.filter_nil, List.length_append, List.length_cons,
        List.length_nil]
      refine ⟨by omega, fun c hc1 hc2 => ?_, fun h => by omega⟩
      by_cases hc : c < a + m
      · exact h2 c hc1 hc
      · rw [show c = a + n by omega]; exact hq
    · have hq' : Q (a + n) = false := by simpa using hq
      simp only [List.filter_cons, hq', List.filter_nil, Bool.false_eq_true, if_false, List.append_nil]
      refine ⟨by omega, h2, fun h => ?_⟩
      by_cases hmn : m < n
      · exact h3 hmn
      · rw [show a + m = a + n by omega]; exact hq'
theorem flatMap_const_lk {α β : Type} (l : List α) (f : α → List β) (x : β) (h : ∀ a ∈ l, f a = [x]) :
    l.flatMap f = List.replicate l.length x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, h a (List.mem_cons_self ..), ih (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))]
    simp [List.replicate_succ]
theorem flatMap_nil' {α β : Type} (l : List α) (f : α → List β) (h : ∀ a ∈ l, f a = []) :
    l.flatMap f = [] := by
  rw [List.flatMap_congr h]; simp
theorem life_props (hP : 0 < P0) {X : ℕ} (hX : 1 ≤ X) (hT : X * P0 < T) :
    let Q : ℕ → Bool := fun c => aliveB K X (c / P0)
    let cnt := TlS P0 K T X
    1 ≤ cnt ∧ X * P0 + cnt ≤ T ∧ (∀ c, X * P0 ≤ c → c < X * P0 + cnt → Q c = true) ∧
      (∀ c, X * P0 + cnt ≤ c → c < T → Q c = false) := by
  intro Q cnt
  have hd : ∀ c c', X * P0 ≤ c' → c' ≤ c → Q c = true → Q c' = true := by
    intro c c' h1 h2 hq
    refine alive_mono K (c / P0) hq (c' / P0) ?_ (Nat.div_le_div_right h2)
    exact (Nat.le_div_iff_mul_le hP).2 h1
  have hQa : Q (X * P0) = true := by
    show aliveB K X (X * P0 / P0) = true
    rw [Nat.mul_div_cancel _ hP]; exact alive_self K hX
  obtain ⟨h1, h2, h3⟩ := cnt_props Q (X * P0) hd (T - X * P0)
  have hc : cnt = ((List.range' (X * P0) (T - X * P0)).filter Q).length := rfl
  rw [← hc] at h1 h2 h3
  have hpos : 1 ≤ cnt := by
    by_contra h0
    have := h3 (by omega)
    rw [show X * P0 + cnt = X * P0 by omega, hQa] at this; exact absurd this (by simp)
  refine ⟨hpos, by omega, h2, fun c hc1 hc2 => ?_⟩
  have hlt : cnt < T - X * P0 := by omega
  have hf := h3 hlt
  by_contra hq
  have := hd c (X * P0 + cnt) (by omega) hc1 (by simpa using hq)
  rw [hf] at this; exact absurd this (by simp)
theorem range_split (a T : ℕ) (ha : 1 ≤ a) (haT : a ≤ T) :
    List.range T = List.range' 0 (a - 1) ++ (a - 1) :: List.range' a (T - a) := by
  rw [List.range_eq_range']
  have := (List.range'_append_1 : List.range' 0 (a - 1) ++ List.range' (0 + (a - 1)) (T - a + 1) =
    List.range' 0 (a - 1 + (T - a + 1)))
  rw [show a - 1 + (T - a + 1) = T by omega, show 0 + (a - 1) = a - 1 by omega, List.range'_succ,
    show a - 1 + 1 = a by omega] at this
  exact this.symm
theorem range'_split (a n m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    List.range' a n = List.range' a (m - 1) ++ (a + m - 1) :: List.range' (a + m) (n - m) := by
  have := (List.range'_append_1 : List.range' a (m - 1) ++ List.range' (a + (m - 1)) (n - m + 1) =
    List.range' a (m - 1 + (n - m + 1)))
  rw [show m - 1 + (n - m + 1) = n by omega, List.range'_succ, show a + (m - 1) + 1 = a + m by omega,
    show a + (m - 1) = a + m - 1 by omega] at this
  exact this.symm
theorem due_X (hP : 0 < P0) {X : ℕ} (hX : 1 ≤ X) : due P0 (X * P0 - 1 + 1) = true := by
  have : 0 < X * P0 := Nat.mul_pos (by omega) hP
  simp only [due, decide_eq_true_eq, show X * P0 - 1 + 1 = X * P0 by omega]
  exact ⟨this, Nat.mul_mod_left _ _⟩
theorem rbd_none (_hP : 0 < P0) {X c : ℕ} (hc : c + 1 ≠ X * P0) :
    ¬ (due P0 (c + 1) = true ∧ (c + 1) / P0 = X) := by
  rintro ⟨hd, hq⟩
  simp only [due, decide_eq_true_eq] at hd
  apply hc
  rw [← hq]
  exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hd.2)).symm
theorem filt_sched (hP : 0 < P0) (hK : 0 < K) {X : ℕ} (hX : 1 ≤ X) (hT : X * P0 ≤ T) :
    (schedE P0 K G T).filter (Ev.isX X) =
      Ev.bld X :: (List.replicate (TlS P0 K T X) (Ev.lk X) ++ [Ev.ext X]) := by
  have ha : 1 ≤ X * P0 := Nat.mul_pos (by omega) hP
  unfold schedE
  rw [List.filter_flatMap, range_split (X * P0) T ha hT, List.flatMap_append, List.flatMap_cons]
  have hpre : (List.range' 0 (X * P0 - 1)).flatMap (fun c => (acc P0 K G T c).filter (Ev.isX X)) = [] := by
    apply flatMap_nil'
    intro c hc
    rw [List.mem_range'_1] at hc
    rw [filt_acc G T hK, if_neg, if_neg (rbd_none hP (by omega))]
    · rfl
    · intro h
      have := (alive_le K h).2
      have : c / P0 < X := (Nat.div_lt_iff_lt_mul hP).2 (by omega)
      omega
  have hmid : (acc P0 K G T (X * P0 - 1)).filter (Ev.isX X) =
      Ev.bld X :: (if X * P0 = T then [Ev.ext X] else []) := by
    have hd' : (X * P0 - 1 + 1) / P0 = X := by
      rw [show X * P0 - 1 + 1 = X * P0 by omega, Nat.mul_div_cancel _ hP]
    have hna : ¬ aliveB K X ((X * P0 - 1) / P0) = true := by
      intro h
      have := (alive_le K h).2
      have : (X * P0 - 1) / P0 < X := (Nat.div_lt_iff_lt_mul hP).2 (by omega)
      omega
    rw [filt_acc G T hK, if_neg hna, if_pos ⟨due_X hP hX, hd'⟩]
    simp [show X * P0 - 1 + 1 = X * P0 by omega]
  have hpost : ∀ c ∈ List.range' (X * P0) (T - X * P0), (acc P0 K G T c).filter (Ev.isX X) =
      if aliveB K X (c / P0) = true then Ev.lk X :: extIf P0 K T c X else [] := by
    intro c hc
    rw [List.mem_range'_1] at hc
    rw [filt_acc G T hK, if_neg (rbd_none hP (by omega)), List.append_nil]
  rw [hpre, hmid, List.flatMap_congr hpost, List.nil_append]
  by_cases haT : X * P0 = T
  · rw [if_pos haT]
    have h0 : T - X * P0 = 0 := by omega
    simp [h0, TlS]
  · rw [if_neg haT]
    have hlt : X * P0 < T := by omega
    obtain ⟨c1, c2, c3, c4⟩ := life_props (K := K) (T := T) hP hX hlt
    set cnt := TlS P0 K T X
    rw [range'_split (X * P0) (T - X * P0) cnt c1 (by omega), List.flatMap_append, List.flatMap_cons]
    have e1 : (List.range' (X * P0) (cnt - 1)).flatMap (fun c =>
        if aliveB K X (c / P0) = true then Ev.lk X :: extIf P0 K T c X else []) =
        List.replicate (cnt - 1) (Ev.lk X : Ev Lab) := by
      rw [flatMap_const_lk _ _ (Ev.lk X), List.length_range']
      intro c hc
      rw [List.mem_range'_1] at hc
      rw [if_pos (c3 c (by omega) (by omega)), extIf, if_neg]
      push Not
      exact ⟨by omega, by simpa using c3 (c + 1) (by omega) (by omega)⟩
    have e2 : (if aliveB K X ((X * P0 + cnt - 1) / P0) = true then
        Ev.lk X :: extIf P0 K T (X * P0 + cnt - 1) X else []) = [(Ev.lk X : Ev Lab), Ev.ext X] := by
      rw [if_pos (c3 _ (by omega) (by omega)), extIf, if_pos]
      rw [show X * P0 + cnt - 1 + 1 = X * P0 + cnt by omega]
      by_cases h : X * P0 + cnt = T
      · exact Or.inl h
      · exact Or.inr (c4 _ le_rfl (by omega))
    have e3 : (List.range' (X * P0 + cnt) (T - X * P0 - cnt)).flatMap (fun c =>
        if aliveB K X (c / P0) = true then Ev.lk X :: extIf P0 K T c X else []) = ([] : List (Ev Lab)) := by
      apply flatMap_nil'
      intro c hc
      rw [List.mem_range'_1] at hc
      rw [if_neg (by simp [c4 c (by omega) (by omega)])]
    rw [e1, e2, e3]
    simp only [List.append_nil]
    rw [show cnt = cnt - 1 + 1 by omega, List.replicate_succ']
    simp
end filt
end Headline.WSched
end
section
set_option autoImplicit false
namespace Headline.HCap
open Headline.HSched Headline.HInst
theorem two_adic (r : ℕ) : ∃ q, r + 1 = 2 ^ padicValNat 2 (r + 1) * (2 * q + 1) := by
  have hd : 2 ^ padicValNat 2 (r + 1) ∣ r + 1 := pow_padicValNat_dvd
  have hnd : ¬ 2 ^ (padicValNat 2 (r + 1) + 1) ∣ r + 1 := pow_succ_padicValNat_not_dvd (by omega)
  generalize padicValNat 2 (r + 1) = v at *
  obtain ⟨m, hm⟩ := hd
  have hodd : m % 2 = 1 := by
    by_contra hc
    apply hnd
    obtain ⟨k, rfl⟩ : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    exact ⟨k, by rw [hm, pow_succ]; ring⟩
  exact ⟨m / 2, by rw [hm]; congr 1; omega⟩
theorem bit_succ (r t q i : ℕ) (h : r + 1 = 2 ^ t * (2 * q + 1)) :
    ((r + 1) / 2 ^ i % 2 = 1 ↔ (i = t ∨ (t < i ∧ r / 2 ^ i % 2 = 1))) := by
  have hp : 0 < 2 ^ t := Nat.two_pow_pos t
  rcases lt_trichotomy i t with hi | hi | hi
  ·
    have hdv : 2 ^ (i + 1) ∣ r + 1 := by
      rw [h]; exact Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) _
    obtain ⟨k, hk⟩ := hdv
    have : (r + 1) / 2 ^ i = 2 * k := by
      rw [hk, pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos i)]
    rw [this]; constructor
    · intro h'; omega
    · rintro (h' | ⟨h', _⟩) <;> omega
  · subst hi
    have : (r + 1) / 2 ^ i = 2 * q + 1 := by rw [h, Nat.mul_div_cancel_left _ hp]
    rw [this]; simp
  ·
    obtain ⟨d, rfl⟩ : ∃ d, i = t + 1 + d := ⟨i - t - 1, by omega⟩
    have e1 : r + 1 = 2 ^ (t + 1) * q + 2 ^ t := by rw [h, pow_succ]; ring
    have e2 : r = 2 ^ (t + 1) * q + (2 ^ t - 1) := by omega
    have hlt : 2 ^ t < 2 ^ (t + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have d1 : (r + 1) / 2 ^ (t + 1) = q := by
      rw [e1, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, Nat.add_zero]
    have d2 : r / 2 ^ (t + 1) = q := by
      rw [e2, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have e3 : ∀ x, x / 2 ^ (t + 1 + d) = x / 2 ^ (t + 1) / 2 ^ d := fun x => by
      rw [pow_add, Nat.div_div_eq_div_mul]
    rw [e3, e3, d1, d2]
    constructor
    · intro h'; exact Or.inr ⟨by omega, h'⟩
    · rintro (h' | ⟨_, h'⟩)
      · omega
      · exact h'
theorem fullR_iff (K : ℕ) : ∀ (r i : ℕ), i + 1 < K → (fullR K r i = true ↔ r / 2 ^ i % 2 = 1)
  | 0, i, _ => by simp [fullR]
  | r + 1, i, hi => by
    obtain ⟨q, hq⟩ := two_adic r
    have ih := fullR_iff K r i hi
    have hb := bit_succ r _ q i hq
    by_cases hK : padicValNat 2 (r + 1) ≤ K - 1
    · have htg : tgt K (r + 1) = padicValNat 2 (r + 1) := by unfold tgt; rw [min_eq_left hK]
      simp only [fullR, htg, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rw [hb, ih]
      constructor
      · rintro (⟨h1, h2⟩ | h1)
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl h1
      · rintro (h1 | ⟨h1, h2⟩)
        · exact Or.inr h1
        · exact Or.inl ⟨h2, h1⟩
    · have htg : tgt K (r + 1) = K - 1 := by unfold tgt; rw [min_eq_right (by omega)]
      simp only [fullR, htg, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rw [hb, ih]
      constructor
      · rintro (⟨_, h2⟩ | h1) <;> omega
      · rintro (h1 | ⟨h1, _⟩) <;> omega
theorem srcs_of_tgt (K r : ℕ) (hr : 0 < r) (ht : tgt K r + 1 < K) :
    (∀ i < tgt K r, fullR K (r - 1) i = true) ∧ fullR K (r - 1) (tgt K r) = false := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  obtain ⟨q, hq⟩ := two_adic r'
  have htv : tgt K (r' + 1) = padicValNat 2 (r' + 1) := by
    unfold tgt; rw [min_eq_left]; unfold tgt at ht
    by_contra hc; rw [min_eq_right (by omega)] at ht; omega
  rw [htv] at ht ⊢
  set t := padicValNat 2 (r' + 1)
  clear_value t
  have e2 : r' = 2 ^ (t + 1) * q + (2 ^ t - 1) := by
    have h1 : 2 ^ (t + 1) * q + 2 ^ t = r' + 1 := by rw [hq, pow_succ]; ring
    have hp := Nat.two_pow_pos t
    omega
  refine ⟨fun i hi => (fullR_iff K r' i (by omega)).2 ?_, ?_⟩
  ·
    have hlt : 2 ^ i < 2 ^ t := Nat.pow_lt_pow_right (by norm_num) hi
    obtain ⟨d, rfl⟩ : ∃ d, t = i + 1 + d := ⟨t - i - 1, by omega⟩
    have e : 2 ^ (i + 1 + d) - 1 = 2 ^ i * (2 * 2 ^ d - 1) + (2 ^ i - 1) := by
      have h1 : 2 ^ (i + 1 + d) = 2 ^ i * (2 * 2 ^ d) := by rw [pow_add, pow_add, pow_one]; ring
      have h2 : 1 ≤ 2 * 2 ^ d := by have := Nat.two_pow_pos d; omega
      have h3 := Nat.two_pow_pos i
      rw [h1, Nat.mul_sub, Nat.mul_one]
      have : 2 ^ i ≤ 2 ^ i * (2 * 2 ^ d) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have e3 : 2 ^ (i + 1 + d + 1) * q = 2 ^ i * (2 * 2 ^ (d + 1) * q) := by
      rw [show i + 1 + d + 1 = i + (d + 1 + 1) by ring, pow_add, pow_succ]; ring
    rw [e2, e, e3, ← Nat.add_assoc, ← Nat.mul_add, Nat.mul_add_div (Nat.two_pow_pos i),
      Nat.div_eq_of_lt (by have := Nat.two_pow_pos i; omega), Nat.add_zero]
    have : 2 * 2 ^ d - 1 = 2 * (2 ^ d - 1) + 1 := by have := Nat.two_pow_pos d; omega
    rw [this, Nat.mul_assoc]
    generalize 2 ^ (d + 1) * q = A
    generalize 2 ^ d - 1 = B
    omega
  ·
    rcases hb : fullR K r' t with _ | _
    · rfl
    · exfalso
      have h1 := (fullR_iff K r' t (by omega)).1 hb
      have hlt : 2 ^ t - 1 < 2 ^ t := by have := Nat.two_pow_pos t; omega
      have e3 : 2 ^ (t + 1) * q = 2 ^ t * (2 * q) := by rw [pow_succ]; ring
      rw [e2, e3, Nat.mul_add_div (Nat.two_pow_pos t), Nat.div_eq_of_lt hlt, Nat.add_zero] at h1
      omega
theorem cap_ok {w N lam : ℕ} (h : Hard w N lam) (t : ℕ) (ht : t + 1 < KK N lam) :
    2 ^ (l0 lam + t) ≤ nTv N lam t ∧ 2 * 2 ^ (l0 lam + t) ≤ 2 ^ (l0 lam + 1 + t) := by
  refine ⟨?_, by rw [show l0 lam + 1 + t = l0 lam + t + 1 by ring, pow_succ]; omega⟩
  have h1 := N_gt h
  have h2 : 2 ^ (l0 lam + t) ≤ 2 ^ (LL N - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by unfold KK at ht; omega)
  unfold nTv; rw [le_min_iff]
  exact ⟨Nat.pow_le_pow_right (by norm_num) (by omega), by omega⟩
end Headline.HCap
end
section
set_option autoImplicit false
namespace Headline.WNoOv
open Headline.HSched Headline.WSched
variable (K : ℕ)
theorem no_overwrite {r : ℕ} (ht : tgt K (r + 1) + 1 < K) : fullR K r (tgt K (r + 1)) = false := by
  have := (HCap.srcs_of_tgt K (r + 1) (by omega) ht).2
  simpa using this
theorem alive_xl (hK : 0 < K) {b r : ℕ} (hb : aliveB K b r = true) :
    aliveB K b (r + 1) = false ↔ xlR K (r + 1) (tgt K b) = true := by
  have hle := alive_le K hb
  rw [alive_iff] at hb
  obtain ⟨hf, hbt⟩ := hb
  have htl := tgt_lt hK (r + 1)
  simp only [xlR, hf, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
  rcases lt_trichotomy (tgt K b) (tgt K (r + 1)) with hl | hl | hl
  · have hne : tgt K (r + 1) ≠ tgt K b := by omega
    have : aliveB K b (r + 1) = false := by
      rcases hA : aliveB K b (r + 1) with _ | _
      · rfl
      · rw [alive_iff, fullR_succ_ne K hne] at hA
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hA
        omega
    simp only [this, true_iff]; exact Or.inl hl
  · have hA : aliveB K b (r + 1) = false := by
      rcases hA : aliveB K b (r + 1) with _ | _
      · rfl
      · rw [alive_iff, hl, bt_tgt K (by omega)] at hA
        omega
    simp only [hA, true_iff]
    right
    refine ⟨hl, ?_⟩
    by_contra hc
    have := no_overwrite K (r := r) (by omega)
    rw [← hl, hf] at this
    exact absurd this (by simp)
  · have hne : tgt K (r + 1) ≠ tgt K b := by omega
    have hA : aliveB K b (r + 1) = true := by
      rw [alive_iff, bt_succ K r _ hne, fullR_succ_ne K hne, hf, hbt]
      simp only [Bool.true_and, decide_eq_true_eq, and_true]; exact hl
    simp only [hA, Bool.true_eq_false, false_iff, not_or, not_lt, not_and]
    exact ⟨by omega, fun h => by omega⟩
theorem xs_nodup (X : ℕ) : (xs K X).Nodup := (List.nodup_range).filter _
theorem xs_zero : xs K 0 = [] := by
  simp [xs, xlR]
theorem src_alive (hK : 0 < K) {X : ℕ} (t : Fin (xs K X).length) :
    aliveB K (src K X t) (X - 1) = true ∧ aliveB K (src K X t) X = false := by
  have hX : 1 ≤ X := by
    rcases Nat.eq_zero_or_pos X with h | h
    · subst h; have := t.2; simp [xs_zero] at this
    · exact h
  have ha : aliveB K (src K X t) (X - 1) = true := by
    rw [alive_iff, src_tgt]; exact ⟨src_full K t, rfl⟩
  refine ⟨ha, ?_⟩
  have := (alive_xl K hK ha).2
  rw [Nat.sub_add_cancel hX, src_tgt] at this
  exact this ((xs_mem K).1 (xs_get_mem K X t)).2
theorem src_inj (X : ℕ) : Function.Injective (src K X) := by
  intro t t' h
  have h1 := src_tgt K t; have h2 := src_tgt K t'
  rw [h, h2] at h1
  exact (List.Nodup.get_inj_iff (xs_nodup K X)).1 h1.symm
end Headline.WNoOv
end
section
set_option autoImplicit false
namespace Headline.WInst
set_option linter.constructorNameAsVariable false
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Lazy Headline.WOram
open Headline.WHyb Headline.WMerge Headline.HSched Headline.WSched Headline.HInst Headline.RInst
open Headline.HBud Headline.WNoOv Headline.WBud Headline.HErr Equiv
theorem src_injL (K X : ℕ) (l : List ℕ) (hl : l = xs K X) :
    Function.Injective fun t : Fin l.length => bt K (X - 1) (l.get t) := by
  subst hl; exact src_inj K X
section inst
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
theorem srcW_inj (X : ℕ) : Function.Injective (srcW hX hC h X) :=
  src_injL _ X _ (xsW_eq hX hC h X)
end inst
end Headline.WInst
end
section
set_option autoImplicit false
namespace Headline.WOL
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Dict Headline.WOram Headline.WInst Headline.WSched Headline.Access Headline.DView CombX.Call Headline.CCall Headline.HSched Headline.HInst Headline.RInst Headline.HBud
variable {w : ℕ}
variable (P : Pub w) {NL : ℕ} (A : OblivRAM.Adversary w NL)
theorem accSince_iff (lg : List (ℕ × ℕ)) (t k : ℕ) :
    accSince lg t k = true ↔ ∃ q ∈ lg, t ≤ q.1 ∧ q.2 = k := by
  simp [accSince]
theorem stB_lg (c : ℕ) (r : WR w) : (stB P c r).lg = r.lg := by
  unfold stB; split <;> rfl
theorem mem_freshSt {m₁ m₂ : ℕ} (X : ℕ) (r : WR w) (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w)
    (e : Ent w) : e ∈ freshSt P X r S₁ S₂ ↔
      e ∈ lvE (P.lvl X) S₁ S₂ ∧ ¬ ∃ q ∈ r.lg, X * P.p0 ≤ q.1 ∧ q.2 = key e := by
  rw [freshSt, List.mem_filter, staleW, ← accSince_iff]
  simp
theorem dedup_nodup_keys : ∀ l : List (Ent w), ((dedup l).map key).Nodup
  | [] => List.nodup_nil
  | e :: l => by
    rw [dedup, List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, (dedup_nodup_keys l).sublist (List.filter_sublist.map _)⟩
    obtain ⟨e', he', hk⟩ := List.mem_map.1 hm
    have := (List.mem_filter.1 he').2
    simp [hk] at this
end Headline.WOL
end
section
set_option autoImplicit false
namespace Headline.WRelI
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelF Headline.Access Headline.Rebuild Headline.PRun Headline.HInst Headline.HBud Headline.RInst Headline.GRun Headline.Dict
section gen
variable {w : ℕ} (I : Inst.IPar w)
theorem PbG_srcs (Q : WOL.Pub w) (srcs : ℕ → List ℕ) : (PbG I Q srcs).srcs = srcs := rfl
end gen
section data
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
theorem P0_eq : (hJ hX hC h).P0 = 2 ^ l0 lam := rfl
theorem srcsI_def (c : ℕ) : srcsI hX hC h c =
    if due (2 ^ l0 lam) (c + 1) = true then List.ofFn (WInst.srcW hX hC h ((c + 1) / 2 ^ l0 lam)) else [] := rfl
theorem PbI_p0 (Q : WOL.Pub w) : (PbI hX hC h Q).p0 = 2 ^ l0 lam := P0_eq hX hC h
theorem PbI_due (Q : WOL.Pub w) : (PbI hX hC h Q).due = due (2 ^ l0 lam) := by
  show due (hJ hX hC h).P0 = _
  rw [P0_eq]
theorem PbI_srcs (Q : WOL.Pub w) (c : ℕ) : (PbI hX hC h Q).srcs c =
    if due (2 ^ l0 lam) (c + 1) = true then List.ofFn (WInst.srcW hX hC h ((c + 1) / 2 ^ l0 lam)) else [] := by
  rw [PbG_srcs, srcsI_def]
end data
end Headline.WRelI
end
section
set_option autoImplicit false
namespace Headline.WIPub
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.WOram Headline.WSched Headline.WOL Headline.Access Headline.DView Headline.CCall Headline.HSched CombX.Call
theorem bind_congr_supp {α β : Type} (μ : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ μ.support, f a = g a) : μ.bind f = μ.bind g := by
  ext x
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ μ.support
  · rw [h a ha]
  · rw [PMF.apply_eq_zero_iff μ a |>.2 ha]; simp
theorem map_congr_supp {α β : Type} (μ : PMF α) (f g : α → β)
    (h : ∀ a ∈ μ.support, f a = g a) : μ.map f = μ.map g := by
  simp only [← PMF.bind_pure_comp]
  exact bind_congr_supp μ _ _ fun a ha => by simp only [Function.comp, h a ha]
section gen
variable {w K m₁ m₂ : ℕ}
noncomputable def runA {E α : Type} (stA : E → α → PMF α) : List E → α → PMF α
  | [], a => PMF.pure a
  | e :: l, a => (stA e a).bind (runA stA l)
theorem runA_append {E α : Type} (stA : E → α → PMF α) (l₁ l₂ : List E) (a : α) :
    runA stA (l₁ ++ l₂) a = (runA stA l₁ a).bind (runA stA l₂) := by
  induction l₁ generalizing a with
  | nil => simp only [List.nil_append, runA, PMF.pure_bind]
  | cons e l ih =>
    simp only [List.cons_append, runA, PMF.bind_bind]
    congr 1; funext a'; exact ih a'
variable (P : WPar w K m₁ m₂) (k : ℕ) (O : Oracle w) {α : Type} (stA : Ev P.Lab → α → PMF α)
def Cpl (l : List (Ev P.Lab)) (R₁ R₂ : P.St → α → Prop) : Prop :=
  ∀ ω a, R₁ ω a → ∃ ν : PMF (P.St × α), ν.map Prod.fst = runF P k O l ω ∧
    ν.map Prod.snd = runA stA l a ∧ ∀ p ∈ ν.support, R₂ p.1 p.2
theorem cpl_nil (R : P.St → α → Prop) : Cpl P k O stA [] R R := by
  intro ω a h
  refine ⟨PMF.pure (ω, a), by simp only [runF, PMF.pure_map], by simp only [runA, PMF.pure_map], ?_⟩
  intro p hp
  rw [PMF.support_pure, Set.mem_singleton_iff] at hp
  subst hp; exact h
theorem cpl_mono {l : List (Ev P.Lab)} {R₁ R₁' R₂ R₂' : P.St → α → Prop} (h : Cpl P k O stA l R₁ R₂)
    (h1 : ∀ ω a, R₁' ω a → R₁ ω a) (h2 : ∀ ω a, R₂ ω a → R₂' ω a) : Cpl P k O stA l R₁' R₂' := by
  intro ω a hr
  obtain ⟨ν, e1, e2, hs⟩ := h ω a (h1 ω a hr)
  exact ⟨ν, e1, e2, fun p hp => h2 _ _ (hs p hp)⟩
theorem cpl_append {l₁ l₂ : List (Ev P.Lab)} {R₁ R₂ R₃ : P.St → α → Prop}
    (h₁ : Cpl P k O stA l₁ R₁ R₂) (h₂ : Cpl P k O stA l₂ R₂ R₃) :
    Cpl P k O stA (l₁ ++ l₂) R₁ R₃ := by
  classical
  intro ω a hr
  obtain ⟨ν₁, e1, e2, hs⟩ := h₁ ω a hr
  let f : P.St × α → PMF (P.St × α) := fun p =>
    if hp : R₂ p.1 p.2 then Classical.choose (h₂ p.1 p.2 hp) else PMF.pure p
  have hf : ∀ p ∈ ν₁.support, (f p).map Prod.fst = runF P k O l₂ p.1 ∧
      (f p).map Prod.snd = runA stA l₂ p.2 ∧ ∀ q ∈ (f p).support, R₃ q.1 q.2 := by
    intro p hp
    have hR := hs p hp
    simp only [f, dif_pos hR]
    exact Classical.choose_spec (h₂ p.1 p.2 hR)
  refine ⟨ν₁.bind f, ?_, ?_, ?_⟩
  · rw [PMF.map_bind, bind_congr_supp ν₁ _ (fun p => runF P k O l₂ p.1) (fun p hp => (hf p hp).1),
      runF_append, ← e1, PMF.bind_map]
    rfl
  · rw [PMF.map_bind, bind_congr_supp ν₁ _ (fun p => runA stA l₂ p.2) (fun p hp => (hf p hp).2.1),
      runA_append, ← e2, PMF.bind_map]
    rfl
  · intro q hq
    rw [PMF.mem_support_bind_iff] at hq
    obtain ⟨p, hp, hq⟩ := hq
    exact (hf p hp).2.2 q hq
theorem cpl_step (e : Ev P.Lab) (R₁ R₂ : P.St → α → Prop)
    (h : ∀ ω a, R₁ ω a → ∃ ν : PMF (P.St × α), ν.map Prod.fst = stepF P k O e ω ∧
      ν.map Prod.snd = stA e a ∧ ∀ p ∈ ν.support, R₂ p.1 p.2) :
    Cpl P k O stA [e] R₁ R₂ := by
  intro ω a hr
  obtain ⟨ν, e1, e2, hs⟩ := h ω a hr
  refine ⟨ν, ?_, ?_, hs⟩
  · rw [e1]; simp only [runF, PMF.bind_pure]
  · rw [e2]; simp only [runA, PMF.bind_pure]
theorem cpl_det (e : Ev P.Lab) (R₁ R₂ : P.St → α → Prop) (g : α → α)
    (hA : ∀ a, stA e a = PMF.pure (g a))
    (h : ∀ ω a, R₁ ω a → ∀ ω' ∈ (stepF P k O e ω).support, R₂ ω' (g a)) :
    Cpl P k O stA [e] R₁ R₂ := by
  refine cpl_step P k O stA e R₁ R₂ fun ω a hr => ⟨(stepF P k O e ω).map fun ω' => (ω', g a), ?_, ?_, ?_⟩
  · rw [PMF.map_comp]; exact PMF.map_id _
  · rw [PMF.map_comp, hA]; exact map_const' _ _
  · intro p hp
    rw [PMF.support_map] at hp
    obtain ⟨ω', hω', rfl⟩ := hp
    exact h ω a hr ω' hω'
theorem cpl_draw (e : Ev P.Lab) (R₁ R₂ : P.St → α → Prop)
    (h : ∀ ω a, R₁ ω a → ∃ (U : Type) (μ : PMF U) (f : U → P.St) (f' : U → α),
      stepF P k O e ω = μ.map f ∧ stA e a = μ.map f' ∧ ∀ u ∈ μ.support, R₂ (f u) (f' u)) :
    Cpl P k O stA [e] R₁ R₂ := by
  refine cpl_step P k O stA e R₁ R₂ fun ω a hr => ?_
  obtain ⟨U, μ, f, f', e1, e2, hs⟩ := h ω a hr
  refine ⟨μ.map fun u => (f u, f' u), ?_, ?_, ?_⟩
  · rw [PMF.map_comp, e1]; rfl
  · rw [PMF.map_comp, e2]; rfl
  · intro p hp
    rw [PMF.support_map] at hp
    obtain ⟨u, hu, rfl⟩ := hp
    exact hs u hu
theorem world_of_cpl {β : Type} (l : List (Ev P.Lab)) (R₀ Rf : P.St → α → Prop)
    (hc : Cpl P k O stA l R₀ Rf) (F : P.R → β) (o : α → Option (β × Bool))
    (hout : ∀ ω a, Rf ω a → outW P F ω = PMF.pure (o a)) (ω : P.St) (a : α) (h0 : R₀ ω a) :
    world P k O l ω F = (runA stA l a).map o := by
  obtain ⟨ν, e1, e2, hs⟩ := hc ω a h0
  unfold world
  rw [← e1, ← e2, PMF.bind_map, PMF.map_comp, ← PMF.bind_pure_comp]
  exact bind_congr_supp ν _ _ fun p hp => by simp only [Function.comp, hout p.1 p.2 (hs p hp)]
def Ev.le {Lab : Type} (k : ℕ) : Ev Lab → Prop
  | .bld i => i ≤ k
  | .lk i => i ≤ k
  | .ext i => i ≤ k
  | _ => True
end gen
section pub
variable {w : ℕ}
variable (P : Pub w) (L : List Trace) (Tl : ℕ → ℕ)
def Ev.idx {Lab : Type} : Ev Lab → Option ℕ
  | .bld i => some i
  | .lk i => some i
  | .ext i => some i
  | _ => none
theorem psStep_congr (Ls Ls' : ℕ → List Trace) (e : Ev WLab)
    (h : ∀ i, Ev.idx e = some i → Ls i = Ls' i) (s : PS) :
    psStep P L Tl Ls e s = psStep P L Tl Ls' e s := by
  cases e with
  | env l => cases l <;> rfl
  | mrg i => rfl
  | bld i => simp only [psStep]; rw [show Ls i = Ls' i from h i rfl]
  | lk i => simp only [psStep]; rw [show Ls i = Ls' i from h i rfl]
  | ext i => simp only [psStep]; rw [show Ls i = Ls' i from h i rfl]
variable (Sim : ℕ → ℕ → PMF (List Trace))
noncomputable def stepAbs : Ev WLab → (ℕ → List Trace) × PS → PMF ((ℕ → List Trace) × PS)
  | .bld i, a => (Sim i (Tl i)).map fun Li =>
      (Function.update a.1 i Li, psStep P L Tl (Function.update a.1 i Li) (.bld i) a.2)
  | .env l, a => PMF.pure (a.1, psStep P L Tl a.1 (.env l) a.2)
  | .mrg j, a => PMF.pure (a.1, psStep P L Tl a.1 (.mrg j) a.2)
  | .lk j, a => PMF.pure (a.1, psStep P L Tl a.1 (.lk j) a.2)
  | .ext j, a => PMF.pure (a.1, psStep P L Tl a.1 (.ext j) a.2)
theorem drawsL_supp : ∀ (l : List (Ev WLab)) (Ls Ls' : ℕ → List Trace),
    Ls' ∈ (drawsL Tl Sim l Ls).support → ∀ i, Ev.bld i ∉ l → Ls' i = Ls i
  | [], Ls, Ls', h, i, _ => by
    simp only [drawsL, PMF.support_pure, Set.mem_singleton_iff] at h; rw [h]
  | .bld j :: l, Ls, Ls', h, i, hi => by
    simp only [drawsL, PMF.mem_support_bind_iff] at h
    obtain ⟨Li, -, h⟩ := h
    have hji : j ≠ i := fun e => hi (by simp [e])
    rw [drawsL_supp l _ Ls' h i (fun h' => hi (List.mem_cons_of_mem _ h')),
      Function.update_of_ne (Ne.symm hji)]
  | .env _ :: l, Ls, Ls', h, i, hi => drawsL_supp l Ls Ls' h i (fun h' => hi (List.mem_cons_of_mem _ h'))
  | .mrg _ :: l, Ls, Ls', h, i, hi => drawsL_supp l Ls Ls' h i (fun h' => hi (List.mem_cons_of_mem _ h'))
  | .lk _ :: l, Ls, Ls', h, i, hi => drawsL_supp l Ls Ls' h i (fun h' => hi (List.mem_cons_of_mem _ h'))
  | .ext _ :: l, Ls, Ls', h, i, hi => drawsL_supp l Ls Ls' h i (fun h' => hi (List.mem_cons_of_mem _ h'))
def Good (l : List (Ev WLab)) : Prop :=
  ∀ i, Ev.bld i ∈ l → ∃ t, l.filter (Ev.isX i) = Ev.bld i :: t ∧ Ev.bld i ∉ t
theorem good_tail (e : Ev WLab) (l : List (Ev WLab)) (h : Good (e :: l)) : Good l := by
  intro i hi
  obtain ⟨t, ht, hn⟩ := h i (List.mem_cons_of_mem _ hi)
  by_cases he : e.isX i = true
  · rw [List.filter_cons_of_pos he] at ht
    obtain ⟨rfl, rfl⟩ := List.cons.inj ht
    exact absurd ((List.mem_filter).2 ⟨hi, by simp [Ev.isX]⟩) hn
  · rw [List.filter_cons_of_neg he] at ht
    exact ⟨t, ht, hn⟩
theorem good_head (e : Ev WLab) (l : List (Ev WLab)) (h : Good (e :: l)) (i : ℕ) (hi : Ev.idx e = some i) :
    Ev.bld i ∉ l := by
  intro hb
  obtain ⟨t, ht, hn⟩ := h i (List.mem_cons_of_mem _ hb)
  have he : e.isX i = true := by
    cases e <;> simp_all [Ev.idx, Ev.isX]
  rw [List.filter_cons_of_pos he] at ht
  obtain ⟨rfl, rfl⟩ := List.cons.inj ht
  exact hn ((List.mem_filter).2 ⟨hb, by simp [Ev.isX]⟩)
theorem runA_eq : ∀ (l : List (Ev WLab)), Good l → ∀ (Ls : ℕ → List Trace) (s : PS),
    runA (stepAbs P L Tl Sim) l (Ls, s) = (drawsL Tl Sim l Ls).map fun Ls' => (Ls', psRun P L Tl Ls' l s)
  | [], _, Ls, s => by simp only [runA, drawsL, psRun, PMF.pure_map]
  | e :: l, hG, Ls, s => by
    have hG' := good_tail e l hG
    have hh := good_head e l hG
    have key : ∀ Ls₀ : ℕ → List Trace, (∀ i, Ev.idx e = some i → Ev.bld i ∉ l) →
        (drawsL Tl Sim l Ls₀).map (fun Ls' => (Ls', psRun P L Tl Ls' l (psStep P L Tl Ls₀ e s))) =
          (drawsL Tl Sim l Ls₀).map (fun Ls' => (Ls', psRun P L Tl Ls' (e :: l) s)) := by
      intro Ls₀ hb
      refine map_congr_supp _ _ _ fun Ls' hLs' => ?_
      simp only [psRun]
      rw [psStep_congr P L Tl Ls₀ Ls' e (fun i hi => (drawsL_supp Tl Sim l Ls₀ Ls' hLs' i (hb i hi)).symm)]
    cases e with
    | bld i =>
      simp only [runA, stepAbs, PMF.bind_map, drawsL, PMF.map_bind]
      congr 1; funext Li
      simp only [Function.comp]
      rw [runA_eq l hG' _ _]
      exact key (Function.update Ls i Li) hh
    | env lb =>
      simp only [runA, stepAbs, PMF.pure_bind, drawsL]
      rw [runA_eq l hG' _ _]
      exact key Ls hh
    | mrg j =>
      simp only [runA, stepAbs, PMF.pure_bind, drawsL]
      rw [runA_eq l hG' _ _]
      exact key Ls hh
    | lk j =>
      simp only [runA, stepAbs, PMF.pure_bind, drawsL]
      rw [runA_eq l hG' _ _]
      exact key Ls hh
    | ext j =>
      simp only [runA, stepAbs, PMF.pure_bind, drawsL]
      rw [runA_eq l hG' _ _]
      exact key Ls hh
end pub
section sched
variable {Lab : Type} (P0 K : ℕ) (G : Glue Lab) (T : ℕ)
theorem filt_acc_nil (_hP : 0 < P0) (hK : 0 < K) (X c : ℕ) (hc : c < T)
    (hX : ¬ (1 ≤ X ∧ X * P0 ≤ T)) : (acc P0 K G T c).filter (Ev.isX X) = [] := by
  rw [filt_acc G T hK X c]
  have h1 : aliveB K X (c / P0) = false := by
    by_contra hne
    have ha := alive_le K (Bool.not_eq_false _ ▸ hne)
    apply hX
    refine ⟨ha.1, ?_⟩
    calc X * P0 ≤ c / P0 * P0 := Nat.mul_le_mul_right _ ha.2
      _ ≤ c := Nat.div_mul_le_self c P0
      _ ≤ T := hc.le
  have h2 : ¬ (due P0 (c + 1) = true ∧ (c + 1) / P0 = X) := by
    rintro ⟨hd, hq⟩
    simp only [due, decide_eq_true_eq] at hd
    have hm : (c + 1) / P0 * P0 = c + 1 := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hd.2)
    apply hX
    rw [← hq]
    refine ⟨?_, by rw [hm]; omega⟩
    by_contra h0
    have : (c + 1) / P0 = 0 := by omega
    rw [this] at hm; omega
  rw [if_neg (by simp [h1]), if_neg h2]; rfl
theorem filt_sched_nil (hP : 0 < P0) (hK : 0 < K) (X : ℕ) (hX : ¬ (1 ≤ X ∧ X * P0 ≤ T)) :
    (schedE P0 K G T).filter (Ev.isX X) = [] := by
  unfold schedE
  rw [List.filter_flatMap, List.flatMap_eq_nil_iff]
  intro c hc
  exact filt_acc_nil P0 K G T hP hK X c (List.mem_range.1 hc) hX
end sched
theorem good_sched (P0 K : ℕ) (G : Glue WLab) (T : ℕ) (hP : 0 < P0) (hK : 0 < K) :
    Good (schedE P0 K G T) := by
  intro i hi
  by_cases hX : 1 ≤ i ∧ i * P0 ≤ T
  · refine ⟨_, filt_sched G T hP hK hX.1 hX.2, ?_⟩
    simp [List.mem_replicate]
  · have := filt_sched_nil P0 K G T hP hK i hX
    have hm : Ev.bld i ∈ (schedE P0 K G T).filter (Ev.isX i) :=
      List.mem_filter.2 ⟨hi, by simp [Ev.isX]⟩
    rw [this] at hm; simp at hm
section final
variable {w N : ℕ}
def outI (A : OblivRAM.Adversary w N) (T : ℕ) (a : (ℕ → List Trace) × PS) : Option (Hist w × Bool) :=
  some (idealRun A (fun i => a.2.htr.getD i []) T (fun _ => Word.zero w) [], false)
theorem final_eq (SimP : ℕ → PMF (List Trace)) (nP : ℕ → ℕ) (Pb : Pub w)
    (Tl : ℕ → ℕ → ℕ) (Sim : ℕ → ℕ → ℕ → PMF (List Trace)) (sch : ℕ → List (Ev WLab))
    (A : OblivRAM.Adversary w N) (T : ℕ) (hG : Good (sch T))
    (W : List Trace → PMF (Option (Hist w × Bool)))
    (hW : ∀ L, W L = (runA (stepAbs Pb L (Tl T) (Sim T)) (sch T) (fun _ => [], ps₀)).map (outI A T)) :
    (SimP (nP T)).bind W = (OblivRAM.idealExp (SimO SimP nP Pb Tl Sim sch) A T).map gI := by
  unfold OblivRAM.idealExp SimO
  rw [PMF.map_comp, PMF.map_bind]
  congr 1; funext L
  rw [hW L, runA_eq Pb L (Tl T) (Sim T) (sch T) hG, PMF.map_comp, PMF.map_comp]
  rfl
end final
end Headline.WIPub
end
section
set_option autoImplicit false
namespace Headline.WIInv
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.WOram Headline.WSched Headline.WOL Headline.WIPub Headline.Access Headline.DView Headline.CCall Headline.HSched CombX.Call Headline.Lazy Headline.Dict
section hist
variable {w N : ℕ} (A : OblivRAM.Adversary w N)
def updQ (q : Req w N) (D : Fin N → Word w) : Fin N → Word w :=
  if q.isWrite then Function.update D q.addr q.data else D
def memOf (h : Hist w) : Fin N → Word w :=
  ((List.range h.length).map fun j => A (h.take j)).foldl (fun D q => updQ q D) (fun _ => Word.zero w)
theorem memOf_nil : memOf A [] = fun _ => Word.zero w := rfl
theorem memOf_snoc (h : Hist w) (x : Word w × Trace) : memOf A (h ++ [x]) = updQ (A h) (memOf A h) := by
  unfold memOf
  rw [List.length_append, List.length_singleton, List.range_succ, List.map_append, List.foldl_append]
  have e : (List.range h.length).map (fun j => A ((h ++ [x]).take j)) =
      (List.range h.length).map fun j => A (h.take j) := by
    refine List.map_congr_left fun j hj => ?_
    rw [List.take_append_of_le_length (by have := List.mem_range.1 hj; omega)]
  rw [e]
  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
  rw [List.take_append_of_le_length (le_refl _), List.take_length]
def IdealH (h : Hist w) : Prop :=
  ∀ j (hj : j < h.length), (h.get ⟨j, hj⟩).1 = memOf A (h.take j) (A (h.take j)).addr
theorem idealH_nil : IdealH A [] := fun j hj => absurd hj (by simp)
theorem idealH_snoc (h : Hist w) (x : Word w × Trace) :
    IdealH A (h ++ [x]) ↔ IdealH A h ∧ x.1 = memOf A h (A h).addr := by
  constructor
  · intro H
    refine ⟨fun j hj => ?_, ?_⟩
    · have := H j (by simp; omega)
      rw [List.take_append_of_le_length (by omega)] at this
      rw [← this, List.get_eq_getElem, List.get_eq_getElem, List.getElem_append_left hj]
    · have := H h.length (by simp)
      rw [List.take_append_of_le_length (le_refl _), List.take_length] at this
      rw [← this, List.get_eq_getElem, List.getElem_append_right (le_refl _)]
      simp
  · rintro ⟨H, hx⟩ j hj
    rw [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_or_ge j h.length with hj' | hj'
    · rw [List.take_append_of_le_length hj'.le, List.get_eq_getElem, List.getElem_append_left hj']
      have := H j hj'
      rwa [List.get_eq_getElem] at this
    · obtain rfl : j = h.length := by omega
      rw [List.take_append_of_le_length (le_refl _), List.take_length, List.get_eq_getElem,
        List.getElem_append_right (le_refl _)]
      simpa using hx
def stepH (S : ℕ → Trace) (h : Hist w) : Hist w := h ++ [(memOf A h (A h).addr, S h.length)]
theorem idealRun_iter (S : ℕ → Trace) : ∀ (n : ℕ) (h : Hist w),
    idealRun A S n (memOf A h) h = (stepH A S)^[n] h
  | 0, h => rfl
  | n + 1, h => by
    rw [Function.iterate_succ_apply]
    simp only [idealRun]
    rw [← idealRun_iter S n (stepH A S h), stepH, memOf_snoc]
    rfl
theorem iter_of_idealH : ∀ (h : Hist w), IdealH A h → ∀ S : ℕ → Trace,
    (∀ i (hi : i < h.length), S i = (h.get ⟨i, hi⟩).2) → (stepH A S)^[h.length] [] = h := by
  intro h
  induction h using List.reverseRecOn with
  | nil => intro _ _ _; rfl
  | append_singleton h x ih =>
    intro H S hS
    rw [idealH_snoc] at H
    rw [List.length_append, List.length_singleton, Function.iterate_succ_apply']
    rw [ih H.1 S (fun i hi => by
      rw [hS i (by simp; omega), List.get_eq_getElem, List.get_eq_getElem, List.getElem_append_left hi])]
    rw [stepH, ← H.2]
    have := hS h.length (by simp)
    rw [List.get_eq_getElem, List.getElem_append_right (le_refl _)] at this
    simp only [Nat.sub_self, List.getElem_cons_zero] at this
    rw [this]
theorem idealRun_of (h : Hist w) (H : IdealH A h) (S : ℕ → Trace)
    (hS : ∀ i (hi : i < h.length), S i = (h.get ⟨i, hi⟩).2) :
    idealRun A S h.length (fun _ => Word.zero w) [] = h := by
  rw [← memOf_nil A, idealRun_iter]
  exact iter_of_idealH A h H S hS
theorem idealRun_of' (h : Hist w) (H : IdealH A h) (htr : List Trace) (he : h.map Prod.snd = htr) :
    idealRun A (fun i => htr.getD i []) h.length (fun _ => Word.zero w) [] = h := by
  refine idealRun_of A h H _ fun i hi => ?_
  subst he
  simp [hi]
end hist
section wpi
variable {w K m₁ m₂ N : ℕ} (P : Pub w) (A : OblivRAM.Adversary w N)
noncomputable def WPI (n : ℕ → ℕ) (M : ℕ → Machine w K) (fu Tl : ℕ → ℕ) (Sim : ℕ → ℕ → PMF (List Trace))
    (κ : (i : ℕ) → StashKernel w (n i) m₁ m₂) (mU : ℕ → Type) (mν : (i : ℕ) → PMF (mU i))
    (mG : (i : ℕ) → WR w → (ℕ → ℕ → Elem w) → mU i → Fin (n i) → Elem w) : WPar w K m₁ m₂ where
  R := WR w
  Lab := WLab
  n := n
  M := M
  fu := fu
  Tl := Tl
  Sim := Sim
  κ := κ
  eU := fun _ => Unit
  eν := fun _ => PMF.pure ()
  eg := eg P A
  mU := mU
  mν := mν
  mG := mG
  qry := qry
  rcv := rcv P
  rcvB := rcvB P
  absorb := absorb P
variable (n : ℕ → ℕ) (M : ℕ → Machine w K) (fu Tl : ℕ → ℕ) (Sim : ℕ → ℕ → PMF (List Trace))
  (κ : (i : ℕ) → StashKernel w (n i) m₁ m₂) (mU : ℕ → Type) (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WR w → (ℕ → ℕ → Elem w) → mU i → Fin (n i) → Elem w)
variable (k : ℕ) (O : Oracle w)
theorem stepF_env (l : WLab) (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) :
    stepF (WPI P A n M fu Tl Sim κ mU mν mG) k O (.env l) ω = PMF.pure { ω with r := WOL.eg P A l ω.r () } := by
  simp only [stepF, stepN, WPI, PMF.pure_map, Option.getD_some]
theorem stepF_mrg (i : ℕ) (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) :
    stepF (WPI P A n M fu Tl Sim κ mU mν mG) k O (.mrg i) ω = (mν i).map fun u => setInp (WPI P A n M fu Tl Sim κ mU mν mG) i ω (mG i ω.r ω.out u) := by
  simp only [stepF, stepN, PMF.map_comp]
  rfl
theorem stepF_bld (i : ℕ) (hi : i ≤ k) (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) :
    stepF (WPI P A n M fu Tl Sim κ mU mν mG) k O (.bld i) ω = (Sim i (Tl i)).map fun L => bldI (WPI P A n M fu Tl Sim κ mU mν mG) i ω L := by
  simp only [stepF, stepN, bldS, if_pos hi, PMF.map_comp]
  rfl
theorem stepF_lk (i : ℕ) (hi : i ≤ k) (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) (I : ℕ → Elem w) (L : List Trace) (h : LHist w)
    (Q : List (Option (Word w))) (hs : ω.sl i = .ideal I L h Q) :
    stepF (WPI P A n M fu Tl Sim κ mU mν mG) k O (.lk i) ω = PMF.pure (lkI (WPI P A n M fu Tl Sim κ mU mν mG) i ω I L h Q) := by
  simp only [stepF, stepN, lkS, if_pos hi, hs, PMF.pure_map, Option.getD_some]
theorem supp_ext (i : ℕ) (hi : i ≤ k) (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) (I : ℕ → Elem w) (L : List Trace) (h : LHist w)
    (Q : List (Option (Word w))) (hs : ω.sl i = .ideal I L h Q) (ω' : (WPI P A n M fu Tl Sim κ mU mν mG).St)
    (hω : ω' ∈ (stepF (WPI P A n M fu Tl Sim κ mU mν mG) k O (.ext i) ω).support) :
    ∃ (f : (Fin m₁ → Option (Fin (n i))) × (Fin m₂ → Option (Fin (n i)))) (σ₁ : Equiv.Perm (Fin m₁))
      (σ₂ : Equiv.Perm (Fin m₂)) (σ : Equiv.Perm (Fin (n i))),
      ω' = finW (WPI P A n M fu Tl Sim κ mU mν mG) i ω (L.getD 0 [], placeArr (rsA (n i) I) f.1 ∘ ⇑σ₁,
        placeArr (rsA (n i) I) f.2 ∘ ⇑σ₂, h, tableOf (rsA (n i) I) f Q ∘ ⇑σ, L.getD (Tl i + 1) []) := by
  simp only [stepF, stepN, extS, if_pos hi, hs, extI, PMF.support_map, PMF.support_bind,
    Set.mem_image, Set.mem_iUnion] at hω
  obtain ⟨o, ⟨f, -, σ₁, -, σ₂, -, σ, -, ho⟩, rfl⟩ := hω
  subst ho
  exact ⟨f, σ₁, σ₂, σ, rfl⟩
end wpi
section cont
variable {w K m₁ m₂ : ℕ}
def inpOf : Slot w K m₁ m₂ → ℕ → Elem w
  | .ideal I _ _ _ => I
  | _ => fun _ => none
variable (Pw : WPar w K m₁ m₂)
def Has (ω : Pw.St) (X : ℕ) (k v : Word w) : Prop := ∃ j, j < Pw.n X ∧ inpOf (ω.sl X) j = some (k, v)
def Unv (ω : Pw.St) (X : ℕ) (k : Word w) : Prop := (∃ v, Has Pw ω X k v) ∧ some k ∉ ω.gl X
def DKs (ω : Pw.St) (X : ℕ) : Prop :=
  ∀ j j' (k v v' : Word w), j < Pw.n X → j' < Pw.n X → inpOf (ω.sl X) j = some (k, v) →
    inpOf (ω.sl X) j' = some (k, v') → j = j'
def InO (ω : Pw.St) (k v : Word w) : Prop := ∃ Y j, ω.out Y j = some (k, v)
theorem idealAnswer_has {n : ℕ} (I : ℕ → Elem w)
    (hd : ∀ j j' (k v v' : Word w), j < n → j' < n → I j = some (k, v) → I j' = some (k, v') → j = j')
    {j : ℕ} (hj : j < n) {k v : Word w} (hI : I j = some (k, v)) :
    idealAnswer (rsA n I) (some k) = some v := by
  classical
  have hex : ∃ i v, rsA n I i = some (k, v) := ⟨⟨j, hj⟩, v, hI⟩
  simp only [idealAnswer, dif_pos hex]
  have hi := Classical.choose_spec (Classical.choose_spec hex)
  have := hd (Classical.choose hex).val j k _ v (Classical.choose hex).2 hj hi hI
  have e : rsA n I (Classical.choose hex) = I j := by show I _ = I j; rw [this]
  have h2 := hi.symm.trans (e.trans hI)
  exact congrArg some (Prod.ext_iff.1 (Option.some.inj h2)).2
theorem idealAnswer_nhas {n : ℕ} (I : ℕ → Elem w) {k : Word w}
    (hn : ∀ j v, j < n → I j ≠ some (k, v)) : idealAnswer (rsA n I) (some k) = none := by
  classical
  have hex : ¬ ∃ i v, rsA n I i = some (k, v) := by
    rintro ⟨i, v, hi⟩; exact hn i.val v i.2 hi
  simp only [idealAnswer, dif_neg hex]
theorem rep_snoc_none (L : List (Option (Word w))) : rep (L ++ [none]) = rep L := by
  simp [rep, List.filter_append]
theorem rep_snoc_some (L : List (Option (Word w))) (k : Word w) (hk : some k ∉ L) (hL : rep L = false) :
    rep (L ++ [some k]) = false := by
  simp only [rep, Bool.not_eq_false', decide_eq_true_eq] at hL ⊢
  rw [List.filter_append]
  simp only [List.filter_cons, Option.isSome_some, if_true, List.filter_nil]
  refine List.nodup_append.2 ⟨hL, List.nodup_singleton _, ?_⟩
  intro a ha b hb
  rw [List.mem_singleton] at hb
  subst hb
  rintro rfl
  exact hk (List.mem_filter.1 ha).1
end cont
section look
variable {w K m₁ m₂ N : ℕ} (P : Pub w) (A : OblivRAM.Adversary w N)
  (n : ℕ → ℕ) (M : ℕ → Machine w K) (fu Tl : ℕ → ℕ) (Sim : ℕ → ℕ → PMF (List Trace))
  (κ : (i : ℕ) → StashKernel w (n i) m₁ m₂) (mU : ℕ → Type) (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WR w → (ℕ → ℕ → Elem w) → mU i → Fin (n i) → Elem w)
def Wait (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) (k v : Word w) : Prop :=
  InO (WPI P A n M fu Tl Sim κ mU mν mG) ω k v ∨ ∃ e ∈ ω.r.wt, realE e = true ∧ e 0 = k ∧ e 2 = v
end look
section extr
variable {w : ℕ}
theorem placeArr_some {n m : ℕ} (I : ℕ → Elem w) (f : Fin m → Option (Fin n)) (p : Fin m) {k v : Word w}
    (h : placeArr (rsA n I) f p = some (k, v)) : ∃ i : Fin n, f p = some i ∧ I i = some (k, v) := by
  unfold placeArr at h
  cases hf : f p with
  | none => rw [hf] at h; cases h
  | some i => rw [hf] at h; exact ⟨i, rfl, h⟩
theorem tableOf_some {n m₁ m₂ : ℕ} (I : ℕ → Elem w) (f : (Fin m₁ → Option (Fin n)) × (Fin m₂ → Option (Fin n)))
    (Q : List (Option (Word w))) (i : Fin n) {k v : Word w} (h : tableOf (rsA n I) f Q i = some (k, v)) :
    I i = some (k, v) ∧ some k ∉ Q := by
  classical
  unfold tableOf at h
  split_ifs at h with hp
  unfold unvisited at h
  cases hI : rsA n I i with
  | none => rw [hI] at h; cases h
  | some kv =>
    rw [hI] at h
    obtain ⟨k', v'⟩ := kv
    simp only at h
    split_ifs at h with hq
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Option.some.inj h)
    exact ⟨hI, hq⟩
theorem tableOf_of {n m₁ m₂ : ℕ} (I : ℕ → Elem w) (f : (Fin m₁ → Option (Fin n)) × (Fin m₂ → Option (Fin n)))
    (Q : List (Option (Word w))) (i : Fin n) {k v : Word w} (hI : I i = some (k, v)) (hq : some k ∉ Q)
    (hp : ¬ (Placed f.1 i ∨ Placed f.2 i)) : tableOf (rsA n I) f Q i = some (k, v) := by
  classical
  unfold tableOf
  rw [if_neg hp]
  unfold unvisited
  have : rsA n I i = some (k, v) := hI
  simp only [this, if_neg hq]
theorem kf_place {n m : ℕ} (I : ℕ → Elem w)
    (hd : ∀ j j' (k v v' : Word w), j < n → j' < n → I j = some (k, v) → I j' = some (k, v') → j = j')
    (f : Fin m → Option (Fin n)) (σ : Equiv.Perm (Fin m)) : KF (placeArr (rsA n I) f ∘ ⇑σ) := by
  intro p q k v v' hp hq
  obtain ⟨i, -, hi⟩ := placeArr_some I f _ hp
  obtain ⟨i', -, hi'⟩ := placeArr_some I f _ hq
  have := hd i i' k v v' i.2 i'.2 hi hi'
  rw [this] at hi
  rw [hi] at hi'
  exact (Prod.ext_iff.1 (Option.some.inj hi')).2
end extr
section extw
variable {w K m₁ m₂ N : ℕ} (P : Pub w) (A : OblivRAM.Adversary w N)
  (n : ℕ → ℕ) (M : ℕ → Machine w K) (fu Tl : ℕ → ℕ) (Sim : ℕ → ℕ → PMF (List Trace))
  (κ : (i : ℕ) → StashKernel w (n i) m₁ m₂) (mU : ℕ → Type) (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WR w → (ℕ → ℕ → Elem w) → mU i → Fin (n i) → Elem w)
theorem ext_step (k : ℕ) (O : Oracle w) (X : ℕ) (hX : X ≤ k) (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) (I : ℕ → Elem w)
    (L : List Trace) (h : LHist w) (Q : List (Option (Word w))) (hs : ω.sl X = .ideal I L h Q)
    (hDK : DKs (WPI P A n M fu Tl Sim κ mU mν mG) ω X) (hR : rep (ω.gl X) = false) (hQ : ∀ k', some k' ∈ Q ↔ some k' ∈ ω.gl X)
    (hF5 : ∀ k' v, Has (WPI P A n M fu Tl Sim κ mU mν mG) ω X k' v → (∃ q ∈ ω.r.lg, X * P.p0 ≤ q.1 ∧ q.2 = k'.val) → some k' ∈ ω.gl X)
    (hF6 : ∀ k', some k' ∈ ω.gl X → ∃ q ∈ ω.r.lg, X * P.p0 ≤ q.1 ∧ q.2 = k'.val)
    (hreal : ∀ k' v, Has (WPI P A n M fu Tl Sim κ mU mν mG) ω X k' v → k'.val < 2 ^ w - 1)
    (ω' : (WPI P A n M fu Tl Sim κ mU mν mG).St) (hω : ω' ∈ (stepF (WPI P A n M fu Tl Sim κ mU mν mG) k O (.ext X) ω).support) :
    ω'.flag = ω.flag ∧ ω'.dead = ω.dead ∧ ω'.sl X = .emp ∧ (∀ Z, Z ≠ X → ω'.sl Z = ω.sl Z) ∧
    ω'.gl = ω.gl ∧ ω'.inp = ω.inp ∧ (∀ Y, Y ≠ X → ω'.out Y = ω.out Y) ∧
    ω'.r = { ω.r with wt := ω'.r.wt, pend := Function.update ω.r.pend X (L.getD (Tl X + 1) []) } ∧
    (∀ k' v, Wait P A n M fu Tl Sim κ mU mν mG ω' k' v → Wait P A n M fu Tl Sim κ mU mν mG ω k' v ∨
      (Has (WPI P A n M fu Tl Sim κ mU mν mG) ω X k' v ∧ some k' ∉ ω.gl X)) ∧
    (X ∈ P.srcs ω.r.c → ∀ k' v, Has (WPI P A n M fu Tl Sim κ mU mν mG) ω X k' v → some k' ∉ ω.gl X → Wait P A n M fu Tl Sim κ mU mν mG ω' k' v) ∧
    (∀ e ∈ ω'.r.wt, e ∈ ω.r.wt ∨ ∃ k' v, Has (WPI P A n M fu Tl Sim κ mU mν mG) ω X k' v ∧ some k' ∉ ω.gl X ∧ (e = tagE (8 * P.lvl X + 1) k' v ∨
      e = tagE (8 * P.lvl X + 2) k' v)) ∧
    (X ∉ P.srcs ω.r.c → ω'.r.wt = ω.r.wt) ∧
    (∀ j k' v, ω'.out X j = some (k', v) → Has (WPI P A n M fu Tl Sim κ mU mν mG) ω X k' v) := by
  obtain ⟨f, σ₁, σ₂, σ, rfl⟩ := supp_ext P A n M fu Tl Sim κ mU mν mG k O X hX ω I L h Q hs ω' hω
  have hd : ∀ j j' (k v v' : Word w), j < n X → j' < n X → I j = some (k, v) → I j' = some (k, v') → j = j' :=
    fun j j' k v v' h1 h2 h3 h4 => hDK j j' k v v' h1 h2 (by rw [hs]; exact h3) (by rw [hs]; exact h4)
  have hHas : ∀ k' v, Has (WPI P A n M fu Tl Sim κ mU mν mG) ω X k' v ↔ ∃ j, j < n X ∧ I j = some (k', v) := by
    intro k' v; simp only [Has, hs, inpOf]; rfl
  have hbad : badX (ω.gl X) (placeArr (rsA (n X) I) f.1 ∘ ⇑σ₁) (placeArr (rsA (n X) I) f.2 ∘ ⇑σ₂) = false := by
    classical
    unfold badX
    simp only [hR, Bool.false_or, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq]
    exact ⟨kf_place I hd f.1 σ₁, kf_place I hd f.2 σ₂⟩
  set ω' := finW (WPI P A n M fu Tl Sim κ mU mν mG) X ω (L.getD 0 [], placeArr (rsA (n X) I) f.1 ∘ ⇑σ₁, placeArr (rsA (n X) I) f.2 ∘ ⇑σ₂, h,
    tableOf (rsA (n X) I) f Q ∘ ⇑σ, L.getD (Tl X + 1) []) with hω'
  have ewt0 : ω'.r.wt = ω.r.wt ++ (if X ∈ P.srcs ω.r.c then freshSt P X ω.r (placeArr (rsA (n X) I) f.1 ∘ ⇑σ₁)
      (placeArr (rsA (n X) I) f.2 ∘ ⇑σ₂) else []) := rfl
  have ewt : X ∈ P.srcs ω.r.c → ω'.r.wt = ω.r.wt ++ freshSt P X ω.r (placeArr (rsA (n X) I) f.1 ∘ ⇑σ₁)
      (placeArr (rsA (n X) I) f.2 ∘ ⇑σ₂) := fun hx => by rw [ewt0, if_pos hx]
  have ewtn : X ∉ P.srcs ω.r.c → ω'.r.wt = ω.r.wt := fun hx => by rw [ewt0, if_neg hx, List.append_nil]
  have hwt' : ∀ e ∈ ω'.r.wt, e ∈ ω.r.wt ∨ e ∈ freshSt P X ω.r (placeArr (rsA (n X) I) f.1 ∘ ⇑σ₁)
      (placeArr (rsA (n X) I) f.2 ∘ ⇑σ₂) := by
    intro e he
    by_cases hx : X ∈ P.srcs ω.r.c
    · rw [ewt hx] at he; exact List.mem_append.1 he
    · rw [ewtn hx] at he; exact Or.inl he
  have eoutX : ω'.out X = extA (tableOf (rsA (n X) I) f Q ∘ ⇑σ) := Function.update_self _ _ _
  have eout : ∀ Y, Y ≠ X → ω'.out Y = ω.out Y := fun Y hY => Function.update_of_ne hY _ _
  have hlg : ω'.r.lg = ω.r.lg := rfl
  have hnew : ∀ e ∈ freshSt P X ω.r (placeArr (rsA (n X) I) f.1 ∘ ⇑σ₁) (placeArr (rsA (n X) I) f.2 ∘ ⇑σ₂),
      ∃ k' v, Has (WPI P A n M fu Tl Sim κ mU mν mG) ω X k' v ∧ some k' ∉ ω.gl X ∧ (e = tagE (8 * P.lvl X + 1) k' v ∨
        e = tagE (8 * P.lvl X + 2) k' v) := by
    intro e he
    obtain ⟨he, hns⟩ := (mem_freshSt P X (ω.r : WR w) _ _ e).1 he
    have hfin : ∀ (t m : ℕ) (g : Fin m → Option (Fin (n X))) (τ : Equiv.Perm (Fin m)),
        e ∈ tgE t (placeArr (rsA (n X) I) g ∘ ⇑τ) →
        ∃ k' v, Has (WPI P A n M fu Tl Sim κ mU mν mG) ω X k' v ∧ some k' ∉ ω.gl X ∧ e = tagE t k' v := by
      intro t m g τ hm
      obtain ⟨p, k', v, hp, rfl⟩ := (mem_tgE t _ e).1 hm
      obtain ⟨i, -, hi⟩ := placeArr_some I g _ hp
      refine ⟨k', v, (hHas k' v).2 ⟨i, i.2, hi⟩, fun hg => hns ?_, rfl⟩
      obtain ⟨q, hq, h1, h2⟩ := hF6 k' hg
      exact ⟨q, hq, h1, by rw [h2]; rfl⟩
    rcases List.mem_append.1 he with h1 | h1
    · obtain ⟨k', v, a, b, c⟩ := hfin _ _ f.1 σ₁ h1; exact ⟨k', v, a, b, Or.inl c⟩
    · obtain ⟨k', v, a, b, c⟩ := hfin _ _ f.2 σ₂ h1; exact ⟨k', v, a, b, Or.inr c⟩
  refine ⟨?_, rfl, Function.update_self _ _ _, fun Z hZ => Function.update_of_ne hZ _ _, rfl, rfl, eout, rfl,
    ?_, ?_, ?_, ewtn, ?_⟩
  · show (ω.flag || badX (ω.gl X) _ _) = ω.flag
    rw [hbad, Bool.or_false]
  · rintro k' v (⟨Y, j, hY⟩ | ⟨e, he, hre, hk, hv⟩)
    · by_cases hYX : Y = X
      · subst hYX
        rw [eoutX] at hY
        unfold extA at hY
        split_ifs at hY with hj
        obtain ⟨h1, h2⟩ := tableOf_some I f Q _ hY
        exact Or.inr ⟨(hHas k' v).2 ⟨_, (σ ⟨j, hj⟩).2, h1⟩, fun hg => h2 ((hQ k').2 hg)⟩
      · exact Or.inl (Or.inl ⟨Y, j, by rw [← eout Y hYX]; exact hY⟩)
    · rcases hwt' e he with he | he
      · exact Or.inl (Or.inr ⟨e, he, hre, hk, hv⟩)
      · obtain ⟨k'', v'', hH, hg, he'⟩ := hnew e he
        have : k'' = k' ∧ v'' = v := by
          rcases he' with rfl | rfl <;> exact ⟨hk, hv⟩
        obtain ⟨rfl, rfl⟩ := this
        exact Or.inr ⟨hH, hg⟩
  · intro hsrc k' v hH hg
    obtain ⟨j, hj, hI⟩ := (hHas k' v).1 hH
    have hkr := hreal k' v hH
    have hfr : ∀ e : Headline.Dict.Ent w, key e = k'.val → ¬ ∃ q ∈ ω.r.lg, X * P.p0 ≤ q.1 ∧ q.2 = key e := by
      rintro e hke ⟨q, hq, h1, h2⟩
      exact hg (hF5 k' v hH ⟨q, hq, h1, by rw [h2, hke]⟩)
    have hre : ∀ t : ℕ, realE (tagE t k' v) = true := by
      intro t; exact decide_eq_true hkr
    by_cases hp1 : Placed f.1 ⟨j, hj⟩
    · obtain ⟨p, hp⟩ := hp1
      refine Or.inr ⟨tagE (8 * P.lvl X + 1) k' v, ?_, hre _, rfl, rfl⟩
      rw [ewt hsrc]
      refine List.mem_append_right _ ((mem_freshSt P X ω.r _ _ _).2 ⟨?_, hfr _ rfl⟩)
      refine List.mem_append_left _ ((mem_tgE _ _ _).2 ⟨σ₁.symm p, k', v, ?_, rfl⟩)
      simp only [Function.comp, Equiv.apply_symm_apply, placeArr, hp]
      exact hI
    by_cases hp2 : Placed f.2 ⟨j, hj⟩
    · obtain ⟨p, hp⟩ := hp2
      refine Or.inr ⟨tagE (8 * P.lvl X + 2) k' v, ?_, hre _, rfl, rfl⟩
      rw [ewt hsrc]
      refine List.mem_append_right _ ((mem_freshSt P X ω.r _ _ _).2 ⟨?_, hfr _ rfl⟩)
      refine List.mem_append_right _ ((mem_tgE _ _ _).2 ⟨σ₂.symm p, k', v, ?_, rfl⟩)
      simp only [Function.comp, Equiv.apply_symm_apply, placeArr, hp]
      exact hI
    · refine Or.inl ⟨X, (σ.symm ⟨j, hj⟩).val, ?_⟩
      rw [eoutX]
      unfold extA
      rw [dif_pos (σ.symm ⟨j, hj⟩).2]
      simp only [Function.comp, Fin.eta, Equiv.apply_symm_apply]
      exact tableOf_of I f Q ⟨j, hj⟩ hI (fun hq => hg ((hQ k').1 hq)) (fun h' => h'.elim hp1 hp2)
  · intro e he
    rcases hwt' e he with he | he
    · exact Or.inl he
    · obtain ⟨k', v, a, b, c⟩ := hnew e he
      exact Or.inr ⟨k', v, a, b, c⟩
  · intro j k' v hj
    rw [eoutX] at hj
    unfold extA at hj
    split_ifs at hj with hjn
    obtain ⟨h1, -⟩ := tableOf_some I f Q _ hj
    exact (hHas k' v).2 ⟨_, (σ ⟨j, hjn⟩).2, h1⟩
theorem ext_flag (k : ℕ) (O : Oracle w) (X : ℕ) (hX : X ≤ k) (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) (I : ℕ → Elem w)
    (L : List Trace) (h : LHist w) (Q : List (Option (Word w))) (hs : ω.sl X = .ideal I L h Q)
    (hDK : DKs (WPI P A n M fu Tl Sim κ mU mν mG) ω X) (hR : rep (ω.gl X) = false)
    (ω' : (WPI P A n M fu Tl Sim κ mU mν mG).St) (hω : ω' ∈ (stepF (WPI P A n M fu Tl Sim κ mU mν mG) k O (.ext X) ω).support) :
    ω'.flag = ω.flag ∧ ω'.dead = ω.dead ∧ ω'.sl X = .emp ∧ (∀ Z, Z ≠ X → ω'.sl Z = ω.sl Z) ∧
    ω'.r = { ω.r with wt := ω'.r.wt, pend := Function.update ω.r.pend X (L.getD (Tl X + 1) []) } := by
  obtain ⟨f, σ₁, σ₂, σ, rfl⟩ := supp_ext P A n M fu Tl Sim κ mU mν mG k O X hX ω I L h Q hs ω' hω
  have hd : ∀ j j' (k v v' : Word w), j < n X → j' < n X → I j = some (k, v) → I j' = some (k, v') → j = j' :=
    fun j j' k v v' h1 h2 h3 h4 => hDK j j' k v v' h1 h2 (by rw [hs]; exact h3) (by rw [hs]; exact h4)
  have hbad : badX (ω.gl X) (placeArr (rsA (n X) I) f.1 ∘ ⇑σ₁) (placeArr (rsA (n X) I) f.2 ∘ ⇑σ₂) = false := by
    classical
    unfold badX
    simp only [hR, Bool.false_or, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq]
    exact ⟨kf_place I hd f.1 σ₁, kf_place I hd f.2 σ₂⟩
  refine ⟨?_, rfl, Function.update_self _ _ _, fun Z hZ => Function.update_of_ne hZ _ _, rfl⟩
  show (ω.flag || badX (ω.gl X) _ _) = ω.flag
  rw [hbad, Bool.or_false]
end extw
section d1
variable {w : ℕ}
theorem mem_dedup : ∀ (l : List (Ent w)) (e : Ent w),
    e ∈ WOL.dedup l ↔ l.find? (fun e' => decide (key e' = key e)) = some e
  | [], e => by simp [WOL.dedup]
  | a :: l, e => by
    rw [WOL.dedup, List.mem_cons, List.mem_filter, mem_dedup l e, List.find?_cons]
    by_cases hk : key a = key e
    · simp only [hk, decide_true, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, and_false,
        or_false, Option.some.injEq]
      exact eq_comm
    · have hne : e ≠ a := fun h' => hk (by rw [h'])
      simp only [hk, decide_false, hne, false_or, ne_eq]
      constructor
      · rintro ⟨h1, -⟩; exact h1
      · intro h1; exact ⟨h1, decide_eq_true fun h2 => hk h2.symm⟩
theorem mem_d1L (V wt : List (Ent w)) (e : Ent w) :
    e ∈ WOL.d1L V wt ↔ realE e = true ∧
      (V ++ wt.mergeSort WOL.tagLe).find? (fun e' => decide (key e' = key e)) = some e := by
  rw [WOL.d1L, List.mem_filter, mem_dedup, and_comm]
theorem d1L_of_V (V wt : List (Ent w)) (e : Ent w) (hV : V.find? (fun e' => decide (key e' = key e)) = some e)
    (hr : realE e = true) : e ∈ WOL.d1L V wt := by
  rw [mem_d1L, List.find?_append, hV]
  exact ⟨hr, rfl⟩
theorem d1L_of_wt (V wt : List (Ent w)) (e : Ent w) (hV : V.find? (fun e' => decide (key e' = key e)) = none)
    (hw : e ∈ wt) (hr : realE e = true) : ∃ e' ∈ wt, key e' = key e ∧ e' ∈ WOL.d1L V wt := by
  have hm : e ∈ wt.mergeSort WOL.tagLe := (List.mem_mergeSort).2 hw
  obtain ⟨e', he', hk⟩ : ∃ e', (wt.mergeSort WOL.tagLe).find? (fun e' => decide (key e' = key e)) = some e' ∧
      key e' = key e := by
    cases hf : (wt.mergeSort WOL.tagLe).find? (fun e' => decide (key e' = key e)) with
    | none =>
      rw [List.find?_eq_none] at hf
      exact absurd (by simp) (hf e hm)
    | some e' =>
      have := List.find?_some hf
      exact ⟨e', rfl, by simpa using this⟩
  refine ⟨e', (List.mem_mergeSort).1 (List.mem_of_find?_eq_some he'), hk, ?_⟩
  rw [mem_d1L, hk, List.find?_append, hV, Option.none_or]
  refine ⟨?_, he'⟩
  simp only [realE, hk]; exact hr
theorem d1L_sub (V wt : List (Ent w)) (e : Ent w) (h : e ∈ WOL.d1L V wt) : e ∈ V ∨ e ∈ wt := by
  rw [mem_d1L] at h
  have := List.mem_of_find?_eq_some h.2
  rcases List.mem_append.1 this with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ((List.mem_mergeSort).1 h1)
end d1
end Headline.WIInv
end
section
set_option autoImplicit false
namespace Headline.WIRun
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.WOram Headline.WSched Headline.WOL Headline.WIPub Headline.WIInv Headline.Access Headline.DView Headline.CCall Headline.HSched CombX.Call Headline.Lazy Headline.Dict
section mem
variable {w N : ℕ} (A : OblivRAM.Adversary w N)
def Dw (M : Fin N → Word w) (k : Word w) : Word w := if h : k.val < N then M ⟨k.val, h⟩ else Word.zero w
theorem enc1_val (hN : N < 2 ^ w) (q : Req w N) : (q.encode 1).val = q.addr.val := by
  show (Word.ofNat w q.addr).val = _
  simp only [Word.ofNat]
  exact Nat.mod_eq_of_lt (lt_trans q.addr.2 hN)
theorem enc0_val (hw : 1 ≤ w) (q : Req w N) : (q.encode 0).val = 1 ↔ q.isWrite = true := by
  show (Word.ofNat w (if q.isWrite then 1 else 0)).val = 1 ↔ _
  have h2 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  cases q.isWrite <;> simp [Word.ofNat, Nat.mod_eq_of_lt h2]
theorem ans_dw (hN : N < 2 ^ w) (h : Hist w) :
    memOf A h (A h).addr = Dw (memOf A h) ((A h).encode 1) := by
  simp only [Dw, enc1_val hN, (A h).addr.2, dif_pos]
theorem dw_snoc (hw : 1 ≤ w) (hN : N < 2 ^ w) (h : Hist w) (x : Word w × Trace) (r : WR w)
    (hrq : r.rq = (A h).encode) (han : r.an = Dw (memOf A h) (r.rq 1)) :
    Dw (memOf A (h ++ [x])) = Function.update (Dw (memOf A h)) (r.rq 1) (neW r 2) := by
  rw [memOf_snoc]
  funext k
  have h1 : (r.rq 1).val = (A h).addr.val := by rw [hrq]; exact enc1_val hN _
  by_cases hk : k = r.rq 1
  · subst hk
    rw [Function.update_self]
    have e : (⟨(r.rq 1).val, by rw [h1]; exact (A h).addr.2⟩ : Fin N) = (A h).addr := Fin.ext h1
    simp only [Dw, h1, (A h).addr.2, dif_pos]
    show updQ (A h) (memOf A h) ⟨(A h).addr.val, _⟩ = neW r 2
    simp only [Fin.eta, updQ, neW]
    show _ = if (r.rq 0).val = 1 then r.rq 2 else r.an
    have h0 : (r.rq 0).val = 1 ↔ (A h).isWrite = true := by rw [hrq]; exact enc0_val hw _
    have h2 : r.rq 2 = (A h).data := by rw [hrq]; rfl
    cases hW : (A h).isWrite
    · have : ¬ (r.rq 0).val = 1 := fun h' => by have := h0.1 h'; rw [hW] at this; cases this
      rw [if_neg this, han]; simp only [Bool.false_eq_true, if_false, Dw, h1, (A h).addr.2, dif_pos]
    · rw [if_pos (h0.2 hW), h2]; simp only [if_true, Function.update_self]
  · rw [Function.update_of_ne hk]
    simp only [Dw]
    split_ifs with hkN
    · simp only [updQ]
      split_ifs
      · rw [Function.update_of_ne]
        intro he
        apply hk
        apply Fin.ext
        rw [h1, ← he]
      · rfl
    · rfl
end mem
section sem
variable {w K m₁ m₂ N : ℕ} (P : Pub w) (A : OblivRAM.Adversary w N)
  (n : ℕ → ℕ) (M : ℕ → Machine w K) (fu Tl : ℕ → ℕ) (Sim : ℕ → ℕ → PMF (List Trace))
  (κ : (i : ℕ) → StashKernel w (n i) m₁ m₂) (mU : ℕ → Type) (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WR w → (ℕ → ℕ → Elem w) → mU i → Fin (n i) → Elem w)
def IsI (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) (X : ℕ) : Prop :=
  ∃ I L h Q, ω.sl X = .ideal I L h Q
structure Sem (D : Word w → Word w) (ex : Word w → Prop) (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) : Prop where
  vV : ∀ k e, lkV ω.r.V k = some e → e 2 = D k
  vU : ∀ X k v, Has (WPI P A n M fu Tl Sim κ mU mν mG) ω X k v → some k ∉ ω.gl X → v = D k
  vW : ∀ k v, Wait P A n M fu Tl Sim κ mU mν mG ω k v → v = D k
  uVU : ∀ X k e, lkV ω.r.V k = some e → ¬ Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω X k
  uVW : ∀ k e v, lkV ω.r.V k = some e → ¬ Wait P A n M fu Tl Sim κ mU mν mG ω k v
  uUU : ∀ X Y k, Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω X k → Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω Y k → X = Y
  uUW : ∀ X k v, Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω X k → ¬ Wait P A n M fu Tl Sim κ mU mν mG ω k v
  zr : ∀ k, ¬ ex k → lkV ω.r.V k = none → (∀ X, ¬ Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω X k) →
    (∀ v, ¬ Wait P A n M fu Tl Sim κ mU mν mG ω k v) → D k = Word.zero w
  sS : ∀ Y k, ¬ ex k → IsI P A n M fu Tl Sim κ mU mν mG ω Y → some k ∈ ω.gl Y →
    (∃ e, lkV ω.r.V k = some e) ∨ (∃ Z, Y < Z ∧ Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω Z k) ∨
      ∃ v, Wait P A n M fu Tl Sim κ mU mν mG ω k v
  dk : ∀ X, DKs (WPI P A n M fu Tl Sim κ mU mν mG) ω X
  rp : ∀ X, IsI P A n M fu Tl Sim κ mU mν mG ω X → rep (ω.gl X) = false
  qg : ∀ X I L h Q, ω.sl X = .ideal I L h Q → ∀ k, some k ∈ Q ↔ some k ∈ ω.gl X
  f6 : ∀ X k, IsI P A n M fu Tl Sim κ mU mν mG ω X → some k ∈ ω.gl X →
    ∃ q ∈ ω.r.lg, X * P.p0 ≤ q.1 ∧ q.2 = k.val
theorem sem_frame (D : Word w → Word w) (ex : Word w → Prop) (ω ω' : (WPI P A n M fu Tl Sim κ mU mν mG).St)
    (hV : ω'.r.V = ω.r.V) (hwt : ω'.r.wt = ω.r.wt) (hsl : ω'.sl = ω.sl) (hgl : ω'.gl = ω.gl)
    (hout : ω'.out = ω.out) (hlg : ∀ q ∈ ω.r.lg, q ∈ ω'.r.lg)
    (H : Sem P A n M fu Tl Sim κ mU mν mG D ex ω) : Sem P A n M fu Tl Sim κ mU mν mG D ex ω' := by
  have eHas : ∀ X k v, Has (WPI P A n M fu Tl Sim κ mU mν mG) ω' X k v ↔ Has (WPI P A n M fu Tl Sim κ mU mν mG) ω X k v := by
    intro X k v; simp only [Has, hsl]
  have eUnv : ∀ X k, Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω' X k ↔ Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω X k := by
    intro X k; simp only [Unv, eHas, hgl]
  have eWait : ∀ k v, Wait P A n M fu Tl Sim κ mU mν mG ω' k v ↔ Wait P A n M fu Tl Sim κ mU mν mG ω k v := by
    intro k v; simp only [Wait, InO, hout, hwt]
  have eIsI : ∀ X, IsI P A n M fu Tl Sim κ mU mν mG ω' X ↔ IsI P A n M fu Tl Sim κ mU mν mG ω X := by
    intro X; simp only [IsI, hsl]
  have eDK : ∀ X, DKs (WPI P A n M fu Tl Sim κ mU mν mG) ω' X ↔ DKs (WPI P A n M fu Tl Sim κ mU mν mG) ω X := by
    intro X; simp only [DKs, hsl]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k e he; rw [hV] at he; exact H.vV k e he
  · intro X k v h1 h2; rw [hgl] at h2; exact H.vU X k v ((eHas X k v).1 h1) h2
  · intro k v h1; exact H.vW k v ((eWait k v).1 h1)
  · intro X k e he hu; rw [hV] at he; exact H.uVU X k e he ((eUnv X k).1 hu)
  · intro k e v he hw; rw [hV] at he; exact H.uVW k e v he ((eWait k v).1 hw)
  · intro X Y k h1 h2; exact H.uUU X Y k ((eUnv X k).1 h1) ((eUnv Y k).1 h2)
  · intro X k v h1 h2; exact H.uUW X k v ((eUnv X k).1 h1) ((eWait k v).1 h2)
  · intro k hx h1 h2 h3
    rw [hV] at h1
    exact H.zr k hx h1 (fun X hu => h2 X ((eUnv X k).2 hu)) (fun v hw => h3 v ((eWait k v).2 hw))
  · intro Y k hx hY hg
    rw [hgl] at hg
    rcases H.sS Y k hx ((eIsI Y).1 hY) hg with ⟨e, he⟩ | ⟨Z, hZ, hu⟩ | ⟨v, hw⟩
    · exact Or.inl ⟨e, by rw [hV]; exact he⟩
    · exact Or.inr (Or.inl ⟨Z, hZ, (eUnv Z k).2 hu⟩)
    · exact Or.inr (Or.inr ⟨v, (eWait k v).2 hw⟩)
  · intro X; exact (eDK X).2 (H.dk X)
  · intro X hX; rw [hgl]; exact H.rp X ((eIsI X).1 hX)
  · intro X I L h Q hs k; rw [hgl]; exact H.qg X I L h Q (by rw [← hsl]; exact hs) k
  · intro X k hX hg
    rw [hgl] at hg
    obtain ⟨q, hq, h1, h2⟩ := H.f6 X k ((eIsI X).1 hX) hg
    exact ⟨q, hlg q hq, h1, h2⟩
theorem sem_lk (D : Word w → Word w) (ex : Word w → Prop) (X : ℕ) (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St)
    (I : ℕ → Elem w) (L : List Trace) (h : LHist w) (Q : List (Option (Word w))) (hs : ω.sl X = .ideal I L h Q)
    (hex : ex (ω.r.rq 1)) (hlg : ∃ q ∈ ω.r.lg, X * P.p0 ≤ q.1 ∧ q.2 = (ω.r.rq 1).val)
    (hrX : rep ((lkI (WPI P A n M fu Tl Sim κ mU mν mG) X ω I L h Q).gl X) = false)
    (hqX : ∀ k', some k' ∈ Q ++ [gq (WPI P A n M fu Tl Sim κ mU mν mG) X ω] ↔
      some k' ∈ (lkI (WPI P A n M fu Tl Sim κ mU mν mG) X ω I L h Q).gl X)
    (H : Sem P A n M fu Tl Sim κ mU mν mG D ex ω) :
    Sem P A n M fu Tl Sim κ mU mν mG D ex (lkI (WPI P A n M fu Tl Sim κ mU mν mG) X ω I L h Q) := by
  set ω' := lkI (WPI P A n M fu Tl Sim κ mU mν mG) X ω I L h Q with hω'
  have eV : ω'.r.V = ω.r.V := rfl
  have ewt : ω'.r.wt = ω.r.wt := rfl
  have elg : ω'.r.lg = ω.r.lg := rfl
  have eout : ω'.out = ω.out := rfl
  have esl : ∀ Z, Z ≠ X → ω'.sl Z = ω.sl Z := fun Z hZ => Function.update_of_ne hZ _ _
  have eslX : ω'.sl X = .ideal I L (h ++ [(idealAnswer (rsA (n X) I) (gq (WPI P A n M fu Tl Sim κ mU mν mG) X ω), L.getD (h.length + 1) [])])
      (Q ++ [gq (WPI P A n M fu Tl Sim κ mU mν mG) X ω]) := Function.update_self _ _ _
  have egl : ∀ Z, Z ≠ X → ω'.gl Z = ω.gl Z := fun Z hZ => Function.update_of_ne hZ _ _
  have eglX : ω'.gl X = ω.gl X ++ [WOL.qry X ω.r] := Function.update_self _ _ _
  have eHas : ∀ Z k v, Has (WPI P A n M fu Tl Sim κ mU mν mG) ω' Z k v ↔ Has (WPI P A n M fu Tl Sim κ mU mν mG) ω Z k v := by
    intro Z k v
    by_cases hZ : Z = X
    · subst hZ; simp only [Has, eslX, hs, inpOf]
    · simp only [Has, esl Z hZ]
  have eIsI : ∀ Z, IsI P A n M fu Tl Sim κ mU mν mG ω' Z ↔ IsI P A n M fu Tl Sim κ mU mν mG ω Z := by
    intro Z
    by_cases hZ : Z = X
    · subst hZ; simp only [IsI, eslX, hs]; exact ⟨fun _ => ⟨_, _, _, _, rfl⟩, fun _ => ⟨_, _, _, _, rfl⟩⟩
    · simp only [IsI, esl Z hZ]
  have hglsub : ∀ Z k, some k ∈ ω.gl Z → some k ∈ ω'.gl Z := by
    intro Z k hk
    by_cases hZ : Z = X
    · subst hZ; rw [eglX]; exact List.mem_append_left _ hk
    · rw [egl Z hZ]; exact hk
  have hgl' : ∀ Z k, k ≠ ω.r.rq 1 → (some k ∈ ω'.gl Z ↔ some k ∈ ω.gl Z) := by
    intro Z k hk
    by_cases hZ : Z = X
    · subst hZ; rw [eglX]
      constructor
      · intro hm
        rcases List.mem_append.1 hm with hm | hm
        · exact hm
        · exfalso
          simp only [WOL.qry, List.mem_singleton] at hm
          split_ifs at hm
          all_goals (cases hm; exact hk rfl)
      · exact fun hm => List.mem_append_left _ hm
    · rw [egl Z hZ]
  have eWait : ∀ k v, Wait P A n M fu Tl Sim κ mU mν mG ω' k v ↔ Wait P A n M fu Tl Sim κ mU mν mG ω k v := by
    intro k v; simp only [Wait, InO, eout, ewt]
  have eUnv : ∀ Z k, Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω' Z k → Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω Z k := by
    intro Z k ⟨⟨v, hh⟩, hn⟩
    exact ⟨⟨v, (eHas Z k v).1 hh⟩, fun hm => hn (hglsub Z k hm)⟩
  have eUnv' : ∀ Z k, k ≠ ω.r.rq 1 → Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω Z k →
      Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω' Z k := by
    intro Z k hk ⟨⟨v, hh⟩, hn⟩
    exact ⟨⟨v, (eHas Z k v).2 hh⟩, fun hm => hn ((hgl' Z k hk).1 hm)⟩
  have hne : ∀ k, ¬ ex k → k ≠ ω.r.rq 1 := fun k hk he => hk (he ▸ hex)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k e he; rw [eV] at he; exact H.vV k e he
  · intro Z k v h1 h2; exact H.vU Z k v ((eHas Z k v).1 h1) (fun hm => h2 (hglsub Z k hm))
  · intro k v h1; exact H.vW k v ((eWait k v).1 h1)
  · intro Z k e he hu; rw [eV] at he; exact H.uVU Z k e he (eUnv Z k hu)
  · intro k e v he hw; rw [eV] at he; exact H.uVW k e v he ((eWait k v).1 hw)
  · intro Z Y k h1 h2; exact H.uUU Z Y k (eUnv Z k h1) (eUnv Y k h2)
  · intro Z k v h1 h2; exact H.uUW Z k v (eUnv Z k h1) ((eWait k v).1 h2)
  · intro k hx h1 h2 h3
    rw [eV] at h1
    exact H.zr k hx h1 (fun Z hu => h2 Z (eUnv' Z k (hne k hx) hu)) (fun v hw => h3 v ((eWait k v).2 hw))
  · intro Y k hx hY hg
    rw [hgl' Y k (hne k hx)] at hg
    rcases H.sS Y k hx ((eIsI Y).1 hY) hg with ⟨e, he⟩ | ⟨Z, hZ, hu⟩ | ⟨v, hw⟩
    · exact Or.inl ⟨e, by rw [eV]; exact he⟩
    · exact Or.inr (Or.inl ⟨Z, hZ, eUnv' Z k (hne k hx) hu⟩)
    · exact Or.inr (Or.inr ⟨v, (eWait k v).2 hw⟩)
  · intro Z j j' k v v' h1 h2 h3 h4
    by_cases hZ : Z = X
    · subst hZ
      rw [eslX] at h3 h4
      exact H.dk Z j j' k v v' h1 h2 (by rw [hs]; exact h3) (by rw [hs]; exact h4)
    · rw [esl Z hZ] at h3 h4
      exact H.dk Z j j' k v v' h1 h2 h3 h4
  · intro Z hZ
    by_cases hZX : Z = X
    · subst hZX; exact hrX
    · rw [egl Z hZX]; exact H.rp Z ((eIsI Z).1 hZ)
  · intro Z I' L' h' Q' hs' k
    by_cases hZX : Z = X
    · subst hZX
      rw [eslX] at hs'
      cases hs'
      exact hqX k
    · rw [egl Z hZX]; rw [esl Z hZX] at hs'; exact H.qg Z I' L' h' Q' hs' k
  · intro Z k hZ hg
    rw [elg]
    by_cases hk : k = ω.r.rq 1
    · subst hk
      by_cases hZX : Z = X
      · subst hZX; exact hlg
      · rw [egl Z hZX] at hg; exact H.f6 Z _ ((eIsI Z).1 hZ) hg
    · rw [hgl' Z k hk] at hg; exact H.f6 Z k ((eIsI Z).1 hZ) hg
theorem stB_V (c : ℕ) (r : WR w) : (stB P c r).V = neW r :: r.V := by unfold stB; split <;> rfl
theorem stB_wt (c : ℕ) (r : WR w) : (stB P c r).wt = r.wt := by unfold stB; split <;> rfl
theorem lkV_cons (e : Ent w) (V : List (Ent w)) (k : Word w) :
    lkV (e :: V) k = if (e 0).val = k.val then some e else lkV V k := by
  simp only [lkV, List.find?_cons, fk, key]
  by_cases h : (e 0).val = k.val <;> simp [h]
theorem sem_commit (D : Word w → Word w) (ex : Word w → Prop) (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St)
    (c : ℕ) (ex' : Word w → Prop) (hex : ∀ k, ex k → ¬ ex' k → k = ω.r.rq 1)
    (hFd : ω.r.fnd = true → ω.r.an = D (ω.r.rq 1) ∧ (∀ Z, ¬ Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω Z (ω.r.rq 1)) ∧
      ∀ v, ¬ Wait P A n M fu Tl Sim κ mU mν mG ω (ω.r.rq 1) v)
    (hNf : ω.r.fnd = false → lkV ω.r.V (ω.r.rq 1) = none ∧ (∀ Z v, ¬ Has (WPI P A n M fu Tl Sim κ mU mν mG) ω Z (ω.r.rq 1) v) ∧
      ∀ v, ¬ Wait P A n M fu Tl Sim κ mU mν mG ω (ω.r.rq 1) v)
    (H : Sem P A n M fu Tl Sim κ mU mν mG D ex ω) :
    Sem P A n M fu Tl Sim κ mU mν mG (Function.update D (ω.r.rq 1) (neW ω.r 2)) ex'
      { ω with r := stB P c ω.r } := by
  set ka := ω.r.rq 1 with hka
  set ω' : (WPI P A n M fu Tl Sim κ mU mν mG).St := { ω with r := stB P c ω.r } with hω'
  have eV : ω'.r.V = neW ω.r :: ω.r.V := stB_V P c ω.r
  have ewt : ω'.r.wt = ω.r.wt := stB_wt P c ω.r
  have elg : ω'.r.lg = ω.r.lg := stB_lg P c ω.r
  have eHas : ∀ Z k v, Has (WPI P A n M fu Tl Sim κ mU mν mG) ω' Z k v ↔ Has (WPI P A n M fu Tl Sim κ mU mν mG) ω Z k v :=
    fun _ _ _ => Iff.rfl
  have eUnv : ∀ Z k, Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω' Z k ↔ Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω Z k :=
    fun _ _ => Iff.rfl
  have eWait : ∀ k v, Wait P A n M fu Tl Sim κ mU mν mG ω' k v ↔ Wait P A n M fu Tl Sim κ mU mν mG ω k v := by
    intro k v; simp only [Wait, InO, ewt]; rfl
  have eIsI : ∀ Z, IsI P A n M fu Tl Sim κ mU mν mG ω' Z ↔ IsI P A n M fu Tl Sim κ mU mν mG ω Z := fun _ => Iff.rfl
  have hkv : ∀ k : Word w, (neW ω.r 0).val = k.val ↔ k = ka := by
    intro k; show (ω.r.rq 1).val = k.val ↔ _
    constructor
    · intro h'; exact (Fin.ext h').symm
    · rintro rfl; rfl
  have lkV' : ∀ k, lkV ω'.r.V k = if k = ka then some (neW ω.r) else lkV ω.r.V k := by
    intro k; rw [eV, lkV_cons]
    by_cases hk : k = ka
    · rw [if_pos ((hkv k).2 hk), if_pos hk]
    · rw [if_neg (fun h' => hk ((hkv k).1 h')), if_neg hk]
  have noU : ∀ Z, ¬ Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω Z ka := by
    intro Z hu
    cases hf : ω.r.fnd
    · exact (hNf hf).2.1 Z hu.1.choose hu.1.choose_spec
    · exact (hFd hf).2.1 Z hu
  have noW : ∀ v, ¬ Wait P A n M fu Tl Sim κ mU mν mG ω ka v := by
    intro v hw
    cases hf : ω.r.fnd
    · exact (hNf hf).2.2 v hw
    · exact (hFd hf).2.2 v hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k e he
    rw [lkV'] at he
    by_cases hk : k = ka
    · rw [if_pos hk] at he; cases he; rw [hk, Function.update_self]
    · rw [if_neg hk] at he; rw [Function.update_of_ne hk]; exact H.vV k e he
  · intro Z k v h1 h2
    by_cases hk : k = ka
    · subst hk; exact absurd ⟨⟨v, h1⟩, h2⟩ (noU Z)
    · rw [Function.update_of_ne hk]; exact H.vU Z k v h1 h2
  · intro k v h1
    by_cases hk : k = ka
    · subst hk; exact absurd ((eWait _ v).1 h1) (noW v)
    · rw [Function.update_of_ne hk]; exact H.vW k v ((eWait k v).1 h1)
  · intro Z k e he hu
    rw [lkV'] at he
    by_cases hk : k = ka
    · subst hk; exact noU Z hu
    · rw [if_neg hk] at he; exact H.uVU Z k e he hu
  · intro k e v he hw
    rw [lkV'] at he
    by_cases hk : k = ka
    · subst hk; exact noW v ((eWait _ v).1 hw)
    · rw [if_neg hk] at he; exact H.uVW k e v he ((eWait k v).1 hw)
  · intro Z Y k h1 h2; exact H.uUU Z Y k h1 h2
  · intro Z k v h1 h2; exact H.uUW Z k v h1 ((eWait k v).1 h2)
  · intro k hx' h1 h2 h3
    rw [lkV'] at h1
    by_cases hk : k = ka
    · rw [if_pos hk] at h1; cases h1
    · rw [if_neg hk] at h1
      rw [Function.update_of_ne hk]
      exact H.zr k (fun he => hk (hex k he hx')) h1 h2 (fun v hw => h3 v ((eWait k v).2 hw))
  · intro Y k hx' hY hg
    by_cases hk : k = ka
    · exact Or.inl ⟨neW ω.r, by rw [lkV', if_pos hk]⟩
    · rcases H.sS Y k (fun he => hk (hex k he hx')) hY hg with ⟨e, he⟩ | ⟨Z, hZ, hu⟩ | ⟨v, hw⟩
      · exact Or.inl ⟨e, by rw [lkV', if_neg hk]; exact he⟩
      · exact Or.inr (Or.inl ⟨Z, hZ, hu⟩)
      · exact Or.inr (Or.inr ⟨v, (eWait k v).2 hw⟩)
  · exact H.dk
  · exact H.rp
  · exact H.qg
  · intro X k hX hg
    rw [elg]; exact H.f6 X k hX hg
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem sem_ext (D : Word w → Word w) (ex : Word w → Prop) (k : ℕ) (O : Oracle w) (X : ℕ) (hX : X ≤ k)
    (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) (I : ℕ → Elem w) (L : List Trace) (h : LHist w)
    (Q : List (Option (Word w))) (hs : ω.sl X = .ideal I L h Q)
    (hF5 : ∀ k' v, Has (WPI P A n M fu Tl Sim κ mU mν mG) ω X k' v →
      (∃ q ∈ ω.r.lg, X * P.p0 ≤ q.1 ∧ q.2 = k'.val) → some k' ∈ ω.gl X)
    (hreal : ∀ k' v, Has (WPI P A n M fu Tl Sim κ mU mν mG) ω X k' v → k'.val < 2 ^ w - 1)
    (hoX : ∀ j, ω.out X j = none)
    (ex' : Word w → Prop) (hex : ∀ k', ex k' → ex' k') (hcov : X ∈ P.srcs ω.r.c ∨ ∀ k', ex' k')
    (H : Sem P A n M fu Tl Sim κ mU mν mG D ex ω)
    (ω' : (WPI P A n M fu Tl Sim κ mU mν mG).St)
    (hω : ω' ∈ (stepF (WPI P A n M fu Tl Sim κ mU mν mG) k O (.ext X) ω).support) :
    Sem P A n M fu Tl Sim κ mU mν mG D ex' ω' := by
  have hIX : IsI P A n M fu Tl Sim κ mU mν mG ω X := ⟨I, L, h, Q, hs⟩
  have hwsub : ∀ e ∈ ω.r.wt, e ∈ ω'.r.wt := by
    obtain ⟨f, σ₁, σ₂, σ, rfl⟩ := supp_ext P A n M fu Tl Sim κ mU mν mG k O X hX ω I L h Q hs ω' hω
    intro e he; exact List.mem_append_left _ he
  obtain ⟨-, -, eslX, esl, egl, -, eout, er, hW1, hW2, -⟩ := ext_step P A n M fu Tl Sim κ mU mν mG k O X hX ω I L h Q hs
    (H.dk X) (H.rp X hIX) (H.qg X I L h Q hs) hF5 (fun k' => H.f6 X k' hIX) hreal ω' hω
  have eV : ω'.r.V = ω.r.V := by rw [er]
  have elg : ω'.r.lg = ω.r.lg := by rw [er]
  have eHas : ∀ Z k' v, Has (WPI P A n M fu Tl Sim κ mU mν mG) ω' Z k' v ↔
      (Z ≠ X ∧ Has (WPI P A n M fu Tl Sim κ mU mν mG) ω Z k' v) := by
    intro Z k' v
    by_cases hZ : Z = X
    · subst hZ; simp only [Has, eslX, inpOf]; simp
    · simp only [Has, esl Z hZ, ne_eq, hZ, not_false_eq_true, true_and]
  have eUnv : ∀ Z k', Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω' Z k' ↔
      (Z ≠ X ∧ Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω Z k') := by
    intro Z k'
    simp only [Unv, eHas, egl]
    constructor
    · rintro ⟨⟨v, hZ, hv⟩, hg⟩; exact ⟨hZ, ⟨v, hv⟩, hg⟩
    · rintro ⟨hZ, ⟨v, hv⟩, hg⟩; exact ⟨⟨v, hZ, hv⟩, hg⟩
  have eIsI : ∀ Z, IsI P A n M fu Tl Sim κ mU mν mG ω' Z ↔ (Z ≠ X ∧ IsI P A n M fu Tl Sim κ mU mν mG ω Z) := by
    intro Z
    by_cases hZ : Z = X
    · subst hZ; simp only [IsI, eslX]; simp
    · simp only [IsI, esl Z hZ, ne_eq, hZ, not_false_eq_true, true_and]
  have hWold : ∀ k' v, Wait P A n M fu Tl Sim κ mU mν mG ω k' v → Wait P A n M fu Tl Sim κ mU mν mG ω' k' v := by
    rintro k' v (⟨Y, j, hY⟩ | ⟨e, he, hre, hk, hv⟩)
    · have hYX : Y ≠ X := by rintro rfl; rw [hoX j] at hY; cases hY
      exact Or.inl ⟨Y, j, by rw [eout Y hYX]; exact hY⟩
    · exact Or.inr ⟨e, hwsub e he, hre, hk, hv⟩
  have hWU : ∀ k', ¬ ex' k' → Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω X k' → ∃ v, Wait P A n M fu Tl Sim κ mU mν mG ω' k' v := by
    rintro k' hx ⟨⟨v, hv⟩, hg⟩; exact ⟨v, hW2 (hcov.resolve_right fun h => hx (h k')) k' v hv hg⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k' e he; rw [eV] at he; exact H.vV k' e he
  · intro Z k' v h1 h2; rw [egl] at h2; exact H.vU Z k' v ((eHas Z k' v).1 h1).2 h2
  · intro k' v h1
    rcases hW1 k' v h1 with h1 | ⟨hh, hg⟩
    · exact H.vW k' v h1
    · exact H.vU X k' v hh hg
  · intro Z k' e he hu; rw [eV] at he; exact H.uVU Z k' e he ((eUnv Z k').1 hu).2
  · intro k' e v he hw; rw [eV] at he
    rcases hW1 k' v hw with h1 | ⟨hh, hg⟩
    · exact H.uVW k' e v he h1
    · exact H.uVU X k' e he ⟨⟨v, hh⟩, hg⟩
  · intro Z Y k' h1 h2; exact H.uUU Z Y k' ((eUnv Z k').1 h1).2 ((eUnv Y k').1 h2).2
  · intro Z k' v h1 h2
    obtain ⟨hZ, hu⟩ := (eUnv Z k').1 h1
    rcases hW1 k' v h2 with h2 | ⟨hh, hg⟩
    · exact H.uUW Z k' v hu h2
    · exact hZ (H.uUU Z X k' hu ⟨⟨v, hh⟩, hg⟩)
  · intro k' hx h1 h2 h3
    rw [eV] at h1
    refine H.zr k' (fun h => hx (hex k' h)) h1 (fun Z hu => ?_) (fun v hw => h3 v (hWold k' v hw))
    by_cases hZ : Z = X
    · subst hZ; obtain ⟨v, hv⟩ := hWU k' hx hu; exact h3 v hv
    · exact h2 Z ((eUnv Z k').2 ⟨hZ, hu⟩)
  · intro Y k' hx hY hg
    obtain ⟨hYX, hY⟩ := (eIsI Y).1 hY
    rw [egl] at hg
    rcases H.sS Y k' (fun h => hx (hex k' h)) hY hg with ⟨e, he⟩ | ⟨Z, hZ, hu⟩ | ⟨v, hw⟩
    · exact Or.inl ⟨e, by rw [eV]; exact he⟩
    · by_cases hZX : Z = X
      · subst hZX; exact Or.inr (Or.inr (hWU k' hx hu))
      · exact Or.inr (Or.inl ⟨Z, hZ, (eUnv Z k').2 ⟨hZX, hu⟩⟩)
    · exact Or.inr (Or.inr ⟨v, hWold k' v hw⟩)
  · intro Z j j' k' v v' h1 h2 h3 h4
    by_cases hZ : Z = X
    · subst hZ; rw [eslX] at h3; cases h3
    · rw [esl Z hZ] at h3 h4; exact H.dk Z j j' k' v v' h1 h2 h3 h4
  · intro Z hZ; rw [egl]; exact H.rp Z ((eIsI Z).1 hZ).2
  · intro Z I' L' h' Q' hs' k'
    by_cases hZ : Z = X
    · subst hZ; rw [eslX] at hs'; cases hs'
    · rw [esl Z hZ] at hs'; rw [egl]; exact H.qg Z I' L' h' Q' hs' k'
  · intro Z k' hZ hg
    rw [egl] at hg; rw [elg]; exact H.f6 Z k' ((eIsI Z).1 hZ).2 hg
noncomputable def rebSt (c q : ℕ) (u : mU q) (Lq : List Trace) (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) :
    (WPI P A n M fu Tl Sim κ mU mν mG).St :=
  let ω2 := bldI (WPI P A n M fu Tl Sim κ mU mν mG) q
    (setInp (WPI P A n M fu Tl Sim κ mU mν mG) q ω (mG q ω.r ω.out u)) Lq
  { ω2 with r := stD P c ω2.r }
theorem gIn_eq {m : ℕ} (a : Fin m → Elem w) (h : DistinctKeys a) : gIn a = a := by
  classical
  unfold gIn; rw [if_pos h]
theorem badIn_eq {m : ℕ} (a : Fin m → Elem w) (h : DistinctKeys a) : badIn a = false := by
  classical
  unfold badIn; simp [h]
theorem lkV_find (V : List (Ent w)) (k : Word w) (e : Ent w) (h : lkV V k = some e) :
    key e = k.val ∧ V.find? (fun e' => decide (key e' = key e)) = some e := by
  have hk : key e = k.val := by
    have := List.find?_some h
    simpa [fk] using this
  refine ⟨hk, ?_⟩
  rw [hk]; exact h
theorem sem_reb (D : Word w → Word w) (c q : ℕ) (u : mU q) (Lq : List Trace)
    (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St)
    (hq : ω.sl q = .emp) (hlt : ∀ Y, IsI P A n M fu Tl Sim κ mU mν mG ω Y → Y < q)
    (hVr : ∀ e ∈ ω.r.V, realE e = true)
    (hMD : DistinctKeys (mG q ω.r ω.out u))
    (hMC : ∀ k v, (∃ j, mG q ω.r ω.out u j = some (k, v)) ↔
      (∃ e ∈ d1L ω.r.V ω.r.wt, e 0 = k ∧ e 2 = v) ∨ ∃ Y j, ω.out Y j = some (k, v))
    (H : Sem P A n M fu Tl Sim κ mU mν mG D (fun _ => False) ω) :
    Sem P A n M fu Tl Sim κ mU mν mG D (fun _ => False) (rebSt P A n M fu Tl Sim κ mU mν mG c q u Lq ω) ∧
      (rebSt P A n M fu Tl Sim κ mU mν mG c q u Lq ω).flag = ω.flag := by
  set a := mG q ω.r ω.out u with ha
  set ω3 := rebSt P A n M fu Tl Sim κ mU mν mG c q u Lq ω with hω3
  have eV : ω3.r.V = [] := rfl
  have ewt : ω3.r.wt = [] := rfl
  have elg : ω3.r.lg = ω.r.lg := rfl
  have eout : ω3.out = fun _ => zArr := rfl
  have eslq : ω3.sl q = .ideal (extA (rsA (n q) (extA (gIn a)))) Lq [] [] := by
    simp only [hω3, rebSt, bldI, setInp, Function.update_self]; rfl
  have esl : ∀ Z, Z ≠ q → ω3.sl Z = ω.sl Z := fun Z hZ => Function.update_of_ne hZ _ _
  have eglq : ω3.gl q = [] := Function.update_self _ _ _
  have egl : ∀ Z, Z ≠ q → ω3.gl Z = ω.gl Z := fun Z hZ => Function.update_of_ne hZ _ _
  have hga : gIn a = a := gIn_eq a hMD
  have hHq : ∀ k v, Has (WPI P A n M fu Tl Sim κ mU mν mG) ω3 q k v ↔ ∃ j, a j = some (k, v) := by
    intro k v
    simp only [Has, eslq, inpOf, rsA_extA, hga]
    constructor
    · rintro ⟨j, hj, h'⟩; simp only [extA] at h'; rw [dif_pos (show j < n q from hj)] at h'; exact ⟨_, h'⟩
    · rintro ⟨j, h'⟩; exact ⟨j, j.2, by simp only [extA]; rw [dif_pos (show (j : ℕ) < n q from j.2)]; exact h'⟩
  have eHas : ∀ Z k v, Z ≠ q → (Has (WPI P A n M fu Tl Sim κ mU mν mG) ω3 Z k v ↔
      Has (WPI P A n M fu Tl Sim κ mU mν mG) ω Z k v) := by
    intro Z k v hZ; simp only [Has, esl Z hZ]
  have hnq : ∀ k v, ¬ Has (WPI P A n M fu Tl Sim κ mU mν mG) ω q k v := by
    rintro k v ⟨j, -, h'⟩; rw [hq] at h'; cases h'
  have eUnv : ∀ Z k, Z ≠ q → (Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω3 Z k ↔
      Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω Z k) := by
    intro Z k hZ; simp only [Unv, eHas _ _ _ hZ, egl Z hZ]
  have hUq : ∀ k, Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω3 q k ↔ ∃ v, ∃ j, a j = some (k, v) := by
    intro k; simp only [Unv, hHq, eglq, List.not_mem_nil, not_false_eq_true, and_true]
  have noW : ∀ k v, ¬ Wait P A n M fu Tl Sim κ mU mν mG ω3 k v := by
    rintro k v (⟨Y, j, hY⟩ | ⟨e, he, -⟩)
    · rw [eout] at hY; cases hY
    · rw [ewt] at he; cases he
  have eIsI : ∀ Z, Z ≠ q → (IsI P A n M fu Tl Sim κ mU mν mG ω3 Z ↔ IsI P A n M fu Tl Sim κ mU mν mG ω Z) := by
    intro Z hZ; simp only [IsI, esl Z hZ]
  have hval : ∀ k v, (∃ j, a j = some (k, v)) → v = D k := by
    intro k v hj
    rcases (hMC k v).1 hj with ⟨e, he, rfl, rfl⟩ | ⟨Y, j, hY⟩
    · have hm := (WIInv.mem_d1L _ _ e).1 he
      rw [List.find?_append] at hm
      cases hfV : ω.r.V.find? (fun e' => decide (key e' = key e)) with
      | some e' =>
        rw [hfV] at hm
        simp only [Option.some_or, Option.some.injEq] at hm
        obtain ⟨-, rfl⟩ := hm
        exact H.vV (e' 0) e' (by
          show ω.r.V.find? (fk (e' 0).val) = some e'
          exact hfV)
      | none =>
        rw [hfV, Option.none_or] at hm
        have hw : e ∈ ω.r.wt := (List.mem_mergeSort).1 (List.mem_of_find?_eq_some hm.2)
        exact H.vW (e 0) (e 2) (Or.inr ⟨e, hw, hm.1, rfl, rfl⟩)
    · exact H.vW k v (Or.inl ⟨Y, j, hY⟩)
  have hcovV : ∀ k e, lkV ω.r.V k = some e → Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω3 q k := by
    intro k e he
    obtain ⟨hk, hf⟩ := lkV_find _ k e he
    have hd := d1L_of_V ω.r.V ω.r.wt e hf (hVr e (List.mem_of_find?_eq_some he))
    have hk' : e 0 = k := Fin.ext hk
    exact (hUq k).2 ⟨e 2, (hMC k (e 2)).2 (Or.inl ⟨e, hd, hk', rfl⟩)⟩
  have hcovW : ∀ k v, Wait P A n M fu Tl Sim κ mU mν mG ω k v → Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω3 q k := by
    rintro k v (⟨Y, j, hY⟩ | ⟨e, he, hre, rfl, rfl⟩)
    · exact (hUq k).2 ⟨v, (hMC k v).2 (Or.inr ⟨Y, j, hY⟩)⟩
    · cases hl : lkV ω.r.V (e 0) with
      | some e0 => exact hcovV _ e0 hl
      | none =>
        have hf : ω.r.V.find? (fun e' => decide (key e' = key e)) = none := hl
        obtain ⟨e', he', hke, hd⟩ := d1L_of_wt ω.r.V ω.r.wt e hf he hre
        have hk' : e' 0 = e 0 := Fin.ext hke
        exact (hUq _).2 ⟨e' 2, (hMC _ (e' 2)).2 (Or.inl ⟨e', hd, hk', rfl⟩)⟩
  have hUq_old : ∀ k, Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω3 q k →
      (∃ e, lkV ω.r.V k = some e) ∨ ∃ v, Wait P A n M fu Tl Sim κ mU mν mG ω k v := by
    intro k hu
    obtain ⟨v, hj⟩ := (hUq k).1 hu
    rcases (hMC k v).1 hj with ⟨e, he, rfl, rfl⟩ | ⟨Y, j, hY⟩
    · have hm := (WIInv.mem_d1L _ _ e).1 he
      rw [List.find?_append] at hm
      cases hfV : ω.r.V.find? (fun e' => decide (key e' = key e)) with
      | some e' =>
        refine Or.inl ⟨e', ?_⟩
        have hk : key e' = key e := by
          have := List.find?_some hfV; simpa using this
        show ω.r.V.find? (fk (e 0).val) = some e'
        exact hfV
      | none =>
        rw [hfV, Option.none_or] at hm
        have hw : e ∈ ω.r.wt := (List.mem_mergeSort).1 (List.mem_of_find?_eq_some hm.2)
        exact Or.inr ⟨e 2, Or.inr ⟨e, hw, hm.1, rfl, rfl⟩⟩
    · exact Or.inr ⟨v, Or.inl ⟨Y, j, hY⟩⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro k e he; rw [eV] at he; cases he
  · intro Z k v h1 h2
    by_cases hZ : Z = q
    · subst hZ; exact hval k v ((hHq k v).1 h1)
    · rw [egl Z hZ] at h2; exact H.vU Z k v ((eHas Z k v hZ).1 h1) h2
  · intro k v h1; exact absurd h1 (noW k v)
  · intro Z k e he; rw [eV] at he; cases he
  · intro k e v he; rw [eV] at he; cases he
  · intro Z Y k h1 h2
    have key : ∀ Z, Z ≠ q → Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω3 Z k →
        Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω3 q k → False := by
      intro Z hZ hz hq'
      have hz' := (eUnv Z k hZ).1 hz
      rcases hUq_old k hq' with ⟨e, he⟩ | ⟨v, hw⟩
      · exact H.uVU Z k e he hz'
      · exact H.uUW Z k v hz' hw
    by_cases hZ : Z = q
    · by_cases hY : Y = q
      · rw [hZ, hY]
      · subst hZ; exact (key Y hY h2 h1).elim
    · by_cases hY : Y = q
      · subst hY; exact (key Z hZ h1 h2).elim
      · exact H.uUU Z Y k ((eUnv Z k hZ).1 h1) ((eUnv Y k hY).1 h2)
  · intro Z k v _ h2; exact noW k v h2
  · intro k _ h1 h2 _
    refine H.zr k (fun h' => h') ?_ (fun Z hu => ?_) (fun v hw => h2 q (hcovW k v hw))
    · cases hl : lkV ω.r.V k with
      | none => rfl
      | some e => exact (h2 q (hcovV k e hl)).elim
    · by_cases hZ : Z = q
      · subst hZ; obtain ⟨⟨v, hv⟩, -⟩ := hu; exact hnq k v hv
      · exact h2 Z ((eUnv Z k hZ).2 hu)
  · intro Y k _ hY hg
    by_cases hYq : Y = q
    · subst hYq; rw [eglq] at hg; cases hg
    · rw [egl Y hYq] at hg
      have hY' := (eIsI Y hYq).1 hY
      rcases H.sS Y k (fun h' => h') hY' hg with ⟨e, he⟩ | ⟨Z, hZ, hu⟩ | ⟨v, hw⟩
      · exact Or.inr (Or.inl ⟨q, hlt Y hY', hcovV k e he⟩)
      · have hZq : Z ≠ q := by rintro rfl; obtain ⟨⟨v, hv⟩, -⟩ := hu; exact hnq k v hv
        exact Or.inr (Or.inl ⟨Z, hZ, (eUnv Z k hZq).2 hu⟩)
      · exact Or.inr (Or.inl ⟨q, hlt Y hY', hcovW k v hw⟩)
  · intro Z j j' k v v' h1 h2 h3 h4
    by_cases hZ : Z = q
    · subst hZ
      rw [eslq] at h3 h4
      simp only [inpOf, rsA_extA, hga, extA] at h3 h4
      rw [dif_pos (show j < n Z from h1)] at h3; rw [dif_pos (show j' < n Z from h2)] at h4
      exact congrArg Fin.val (hMD ⟨j, h1⟩ ⟨j', h2⟩ k v v' h3 h4)
    · rw [esl Z hZ] at h3 h4; exact H.dk Z j j' k v v' h1 h2 h3 h4
  · intro Z hZ
    by_cases hZq : Z = q
    · subst hZq; rw [eglq]; rfl
    · rw [egl Z hZq]; exact H.rp Z ((eIsI Z hZq).1 hZ)
  · intro Z I' L' h' Q' hs' k
    by_cases hZq : Z = q
    · subst hZq; rw [eslq] at hs'; cases hs'; rw [eglq]
    · rw [esl Z hZq] at hs'; rw [egl Z hZq]; exact H.qg Z I' L' h' Q' hs' k
  · intro Z k hZ hg
    by_cases hZq : Z = q
    · subst hZq; rw [eglq] at hg; cases hg
    · rw [egl Z hZq] at hg; rw [elg]; exact H.f6 Z k ((eIsI Z hZq).1 hZ) hg
  · show (ω.flag || badIn a) = ω.flag
    rw [badIn_eq a hMD, Bool.or_false]
structure TS (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) : Prop where
  t1 : ∀ Y j j' (k v v' : Word w), ω.out Y j = some (k, v) → ω.out Y j' = some (k, v') → j = j'
  t2 : ∀ Y Y' j j' (k v v' : Word w), ω.out Y j = some (k, v) → ω.out Y' j' = some (k, v') → Y = Y'
  t3 : ∀ Y j (k v : Word w), ω.out Y j = some (k, v) → ∀ e ∈ ω.r.wt, realE e = true → e 0 ≠ k
theorem tableOf_np {m : ℕ} (I : ℕ → Elem w) (f : (Fin m₁ → Option (Fin m)) × (Fin m₂ → Option (Fin m)))
    (Q : List (Option (Word w))) (i : Fin m) {k v : Word w} (h : tableOf (rsA m I) f Q i = some (k, v)) :
    ¬ (Placed f.1 i ∨ Placed f.2 i) := by
  classical
  intro hp
  unfold tableOf at h
  rw [if_pos hp] at h
  cases h
theorem ts_ext (D : Word w → Word w) (ex : Word w → Prop) (k : ℕ) (O : Oracle w) (X : ℕ) (hX : X ≤ k)
    (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) (I : ℕ → Elem w) (L : List Trace) (h : LHist w)
    (Q : List (Option (Word w))) (hs : ω.sl X = .ideal I L h Q)
    (hoX : ∀ j, ω.out X j = none)
    (H : Sem P A n M fu Tl Sim κ mU mν mG D ex ω) (HT : TS P A n M fu Tl Sim κ mU mν mG ω)
    (ω' : (WPI P A n M fu Tl Sim κ mU mν mG).St)
    (hω : ω' ∈ (stepF (WPI P A n M fu Tl Sim κ mU mν mG) k O (.ext X) ω).support) :
    TS P A n M fu Tl Sim κ mU mν mG ω' := by
  have hIX : IsI P A n M fu Tl Sim κ mU mν mG ω X := ⟨I, L, h, Q, hs⟩
  obtain ⟨f, σ₁, σ₂, σ, rfl⟩ := supp_ext P A n M fu Tl Sim κ mU mν mG k O X hX ω I L h Q hs ω' hω
  set ω' := finW (WPI P A n M fu Tl Sim κ mU mν mG) X ω (L.getD 0 [], placeArr (rsA (n X) I) f.1 ∘ ⇑σ₁,
    placeArr (rsA (n X) I) f.2 ∘ ⇑σ₂, h, tableOf (rsA (n X) I) f Q ∘ ⇑σ, L.getD (Tl X + 1) []) with hω'
  have eoutX : ω'.out X = extA (tableOf (rsA (n X) I) f Q ∘ ⇑σ) := Function.update_self _ _ _
  have eout : ∀ Y, Y ≠ X → ω'.out Y = ω.out Y := fun Y hY => Function.update_of_ne hY _ _
  have ewt0 : ω'.r.wt = ω.r.wt ++ (if X ∈ P.srcs ω.r.c then freshSt P X ω.r (placeArr (rsA (n X) I) f.1 ∘ ⇑σ₁)
      (placeArr (rsA (n X) I) f.2 ∘ ⇑σ₂) else []) := rfl
  have hwt' : ∀ e ∈ ω'.r.wt, e ∈ ω.r.wt ∨ e ∈ freshSt P X ω.r (placeArr (rsA (n X) I) f.1 ∘ ⇑σ₁)
      (placeArr (rsA (n X) I) f.2 ∘ ⇑σ₂) := by
    intro e he
    rw [ewt0] at he
    rcases List.mem_append.1 he with he | he
    · exact Or.inl he
    · split_ifs at he
      · exact Or.inr he
      · cases he
  have hDK : ∀ j j' (k v v' : Word w), j < n X → j' < n X → I j = some (k, v) → I j' = some (k, v') → j = j' :=
    fun j j' k v v' h1 h2 h3 h4 => H.dk X j j' k v v' h1 h2 (by rw [hs]; exact h3) (by rw [hs]; exact h4)
  have htab : ∀ j (k v : Word w), ω'.out X j = some (k, v) → ∃ hj : j < n X,
      I (σ ⟨j, hj⟩) = some (k, v) ∧ ¬ (Placed f.1 (σ ⟨j, hj⟩) ∨ Placed f.2 (σ ⟨j, hj⟩)) ∧
        Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω X k := by
    intro j k v hj
    rw [eoutX] at hj
    unfold extA at hj
    split_ifs at hj with hjn
    obtain ⟨h1, h2⟩ := tableOf_some I f Q _ hj
    refine ⟨hjn, h1, tableOf_np I f Q _ hj, ⟨v, _, (σ ⟨j, hjn⟩).2, by rw [hs]; exact h1⟩,
      fun hg => h2 ((H.qg X I L h Q hs k).2 hg)⟩
  have hfr : ∀ e ∈ freshSt P X ω.r (placeArr (rsA (n X) I) f.1 ∘ ⇑σ₁) (placeArr (rsA (n X) I) f.2 ∘ ⇑σ₂),
      ∃ i : Fin (n X), (Placed f.1 i ∨ Placed f.2 i) ∧ I i = some (e 0, e 2) ∧
        Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω X (e 0) := by
    intro e he
    obtain ⟨he, hns⟩ := (mem_freshSt P X ω.r _ _ e).1 he
    have hun : some (e 0) ∉ ω.gl X := fun hg => hns (by
      obtain ⟨q, hq, h1, h2⟩ := H.f6 X (e 0) hIX hg
      exact ⟨q, hq, h1, h2⟩)
    have hfin : ∀ (t m : ℕ) (g : Fin m → Option (Fin (n X))) (τ : Equiv.Perm (Fin m)),
        e ∈ tgE t (placeArr (rsA (n X) I) g ∘ ⇑τ) → ∃ i : Fin (n X), Placed g i ∧ I i = some (e 0, e 2) := by
      intro t m g τ hm
      obtain ⟨p, k', v', hp, rfl⟩ := (mem_tgE t _ e).1 hm
      obtain ⟨i, hgi, hi⟩ := placeArr_some I g _ hp
      exact ⟨i, ⟨_, hgi⟩, hi⟩
    have hU : ∀ i : Fin (n X), I i = some (e 0, e 2) → Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω X (e 0) :=
      fun i hi => ⟨⟨e 2, i, i.2, by rw [hs]; exact hi⟩, hun⟩
    rcases List.mem_append.1 he with h1 | h1
    · obtain ⟨i, hp, hi⟩ := hfin _ _ f.1 σ₁ h1; exact ⟨i, Or.inl hp, hi, hU i hi⟩
    · obtain ⟨i, hp, hi⟩ := hfin _ _ f.2 σ₂ h1; exact ⟨i, Or.inr hp, hi, hU i hi⟩
  have hold : ∀ Y j (k v : Word w), Y ≠ X → ω'.out Y j = some (k, v) → Wait P A n M fu Tl Sim κ mU mν mG ω k v :=
    fun Y j k v hY hj => Or.inl ⟨Y, j, by rw [← eout Y hY]; exact hj⟩
  refine ⟨?_, ?_, ?_⟩
  · intro Y j j' k v v' h1 h2
    by_cases hY : Y = X
    · subst hY
      obtain ⟨hj, i1, -, -⟩ := htab j k v h1
      obtain ⟨hj', i2, -, -⟩ := htab j' k v' h2
      have := hDK _ _ k v v' (σ ⟨j, hj⟩).2 (σ ⟨j', hj'⟩).2 i1 i2
      have := σ.injective (Fin.ext this)
      exact congrArg Fin.val this
    · rw [eout Y hY] at h1 h2; exact HT.t1 Y j j' k v v' h1 h2
  · intro Y Y' j j' k v v' h1 h2
    by_cases hY : Y = X
    · by_cases hY' : Y' = X
      · rw [hY, hY']
      · obtain ⟨-, -, -, hu⟩ := htab j k v (hY ▸ h1)
        exact (H.uUW X k v' hu (hold Y' j' k v' hY' h2)).elim
    · by_cases hY' : Y' = X
      · obtain ⟨-, -, -, hu⟩ := htab j' k v' (hY' ▸ h2)
        exact (H.uUW X k v hu (hold Y j k v hY h1)).elim
      · rw [eout Y hY] at h1; rw [eout Y' hY'] at h2; exact HT.t2 Y Y' j j' k v v' h1 h2
  · intro Y j k v h1 e he hre hek
    rcases hwt' e he with hw | hw
    · by_cases hY : Y = X
      · subst hY
        obtain ⟨-, -, -, hu⟩ := htab j k v h1
        exact H.uUW _ k (e 2) hu (Or.inr ⟨e, hw, hre, hek, rfl⟩)
      · rw [eout Y hY] at h1; exact HT.t3 Y j k v h1 e hw hre hek
    · obtain ⟨i, hp, hi, hu⟩ := hfr e hw
      by_cases hY : Y = X
      · subst hY
        obtain ⟨hj, i1, hnp, -⟩ := htab j k v h1
        rw [hek] at hi
        have := hDK _ _ k v (e 2) (σ ⟨j, hj⟩).2 i.2 i1 hi
        have e' : σ ⟨j, hj⟩ = i := Fin.ext this
        rw [e'] at hnp
        exact hnp hp
      · rw [hek] at hu
        exact H.uUW X k v hu (hold Y j k v hY h1)
theorem ts_frame (ω ω' : (WPI P A n M fu Tl Sim κ mU mν mG).St) (hout : ω'.out = ω.out) (hwt : ω'.r.wt = ω.r.wt)
    (HT : TS P A n M fu Tl Sim κ mU mν mG ω) : TS P A n M fu Tl Sim κ mU mν mG ω' := by
  refine ⟨?_, ?_, ?_⟩
  · intro Y j j' k v v' h1 h2; rw [hout] at h1 h2; exact HT.t1 Y j j' k v v' h1 h2
  · intro Y Y' j j' k v v' h1 h2; rw [hout] at h1 h2; exact HT.t2 Y Y' j j' k v v' h1 h2
  · intro Y j k v h1 e he; rw [hout] at h1; rw [hwt] at he; exact HT.t3 Y j k v h1 e he
theorem mrg_hyps (D : Word w → Word w) (ex : Word w → Prop) (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St)
    {m : ℕ} (sr : Fin m → ℕ) (hinj : Function.Injective sr)
    (H : Sem P A n M fu Tl Sim κ mU mν mG D ex ω) (HT : TS P A n M fu Tl Sim κ mU mν mG ω) :
    (∀ t, DistinctKeys (fun j : Fin (n (sr t)) => ω.out (sr t) j)) ∧
    (∀ t t' (j : Fin (n (sr t))) (j' : Fin (n (sr t'))) (k v v' : Word w),
      ω.out (sr t) j = some (k, v) → ω.out (sr t') j' = some (k, v') → t = t') ∧
    (∀ t (j : Fin (n (sr t))) (k v : Word w), ω.out (sr t) j = some (k, v) → ∀ e ∈ d1L ω.r.V ω.r.wt, e 0 ≠ k) := by
  refine ⟨fun t j j' k v v' h1 h2 => Fin.ext (HT.t1 _ j j' k v v' h1 h2),
    fun t t' j j' k v v' h1 h2 => hinj (HT.t2 _ _ j j' k v v' h1 h2), ?_⟩
  intro t j k v hj e he hek
  have hre : realE e = true := ((WIInv.mem_d1L _ _ e).1 he).1
  rcases WIInv.d1L_sub _ _ e he with hV | hw
  · cases hl : lkV ω.r.V k with
    | none =>
      have := List.find?_eq_none.1 hl e hV
      simp [fk, key, hek] at this
    | some e' => exact H.uVW k e' v hl (Or.inl ⟨_, j, hj⟩)
  · exact HT.t3 _ j k v hj e hw hre hek
end sem
end Headline.WIRun
end
section
set_option autoImplicit false
namespace Headline.WIMrg
open OblivRAM OblivRAMLib OblivHT OblivHT2 CombX.Call Headline.Dict Headline.DView Headline.Contr
open Headline.CircB Headline.CircBS OblivCircuit Equiv Headline.WMerge Headline.WOram
variable {w : ℕ}
def srcL {m n0 : ℕ} {ns : Fin m → ℕ} (d : Fin n0 → Elem w) (tabs : (t : Fin m) → Fin (ns t) → Elem w) :
    List (Σ n, Fin n → Elem w) :=
  ⟨n0, d⟩ :: List.ofFn fun t => (⟨ns t, tabs t⟩ : Σ n, Fin n → Elem w)
theorem bdisj_of {k : ℕ} {ns bs rz : Fin (k + 1) → ℕ} {W Q tb tSp nT : ℕ}
    (h : BSL (w := w) ns bs rz W Q tb tSp nT) : BDisj ns bs := fun i j hij => by
  have := h.hrz i; have := h.hrz j; rcases h.hRD i j hij with h1 | h1 <;> [left; right] <;> omega
def blkE {m n0 : ℕ} {ns : Fin m → ℕ} (d : Fin n0 → Elem w) (tabs : (t : Fin m) → Fin (ns t) → Elem w) :
    (i : Fin (m + 1)) → Fin (nsB n0 ns i) → Elem w := fun i r => decElem (yB d tabs i r)
theorem ofFn_blkE {m n0 : ℕ} {ns : Fin m → ℕ} (hw : 1 ≤ w) (d : Fin n0 → Elem w)
    (tabs : (t : Fin m) → Fin (ns t) → Elem w) :
    (List.ofFn fun i => (⟨nsB n0 ns i, blkE d tabs i⟩ : Σ n, Fin n → Elem w)) = srcL d tabs := by
  rw [List.ofFn_succ]
  unfold srcL
  congr 1
  · show (⟨n0, fun r => decElem (encElem (d r))⟩ : Σ n, Fin n → Elem w) = ⟨n0, d⟩
    congr 1; funext r; exact CircA1.decElem_encElem' hw _
  · congr 1; funext t
    show (⟨ns t, fun r => decElem (encElem (tabs t r))⟩ : Σ n, Fin n → Elem w) = ⟨ns t, tabs t⟩
    congr 1; funext r; exact CircA1.decElem_encElem' hw _
section gen
variable {m n0 nT : ℕ} {ns : Fin m → ℕ} (L : Lay w m n0 nT ns)
theorem srcB_wB (base : Mem w) (d : Fin n0 → Elem w) (tabs : (t : Fin m) → Fin (ns t) → Elem w) :
    srcB (nsB n0 ns) L.bs (wB (nsB n0 ns) L.bs base (yB d tabs)) = srcL d tabs := by
  have hD := bdisj_of L.hL
  rw [← ofFn_blkE L.hL.hw d tabs]
  unfold srcB
  congr 1; funext i
  congr 1; funext r
  simp only [readArrAt, blkE]
  congr 1; funext c
  exact wB_in _ _ _ _ hD i r c
theorem okR_of (hw : 1 ≤ w) (d : Fin n0 → Elem w) (tabs : (t : Fin m) → Fin (ns t) → Elem w)
    (hok : SrcOk (srcL d tabs) nT) : okR nT (yB d tabs) := by
  unfold okR Exch.nR
  have e1 : (Finset.univ.filter fun j => mkR (cat (nsB n0 ns) (fun i r => nrm (yB d tabs i r)) j) = true) =
      Finset.univ.filter fun j => (cat (nsB n0 ns) (blkE d tabs) j).isSome := by
    congr 1; funext j
    simp only [cat, blkE]
    rw [mkR_dec hw, dec_nrm hw]
  rw [e1, ← countP_ofFn, (cat_perm (nsB n0 ns) (blkE d tabs)).countP_eq, flatS_count, ofFn_blkE hw]
  exact hok.2.2
theorem rdT_of_view {tb tSp : ℕ} (hw : 1 ≤ w) (hT : 3 * nT ≤ tSp) (mem : Mem w) (I : Fin nT → Elem w)
    (hv : view tb tSp mem = loadArr I) : rdT tb nT mem = I := by
  funext j
  have hj := j.2
  have e : (fun c : Fin 3 => mem (tb + 3 * j + c)) = encElem (I j) := by
    funext c
    have hc := c.2
    have := congrFun hv (3 * j + c)
    unfold view loadArr at this
    rw [if_pos (by omega), dif_pos (by omega)] at this
    rw [show tb + 3 * (j : ℕ) + c = tb + (3 * j + c) by omega, this]
    congr 1
    · exact congrArg I (Fin.ext (by simp only; omega))
    · exact Fin.ext (by simp only; omega)
  show decElem (fun c => mem (tb + 3 * j + c)) = I j
  rw [e]; exact CircA1.decElem_encElem' hw _
theorem mOut_ok (hA : RInst.AccC) (base : Mem w) (d : Fin n0 → Elem w)
    (tabs : (t : Fin m) → Fin (ns t) → Elem w) (u : Circuit.Tape (circ hA L))
    (hok : SrcOk (srcL d tabs) nT) :
    DistinctKeys (mOut hA L base d tabs u) ∧
      ∀ k, findKey (mOut hA L base d tabs u) k = nwFind k (srcL d tabs) := by
  have hw := L.hL.hw
  unfold mOut
  rw [if_pos (okR_of hw d tabs hok)]
  obtain ⟨I, hv, hD, hf⟩ := cBs_load hA.orp hA.multi hA.cmp hA.rd L.hL
    (wB (nsB n0 ns) L.bs base (yB d tabs)) u (by rw [srcB_wB]; exact hok)
  have e : rdT L.tb nT (Circuit.run (circ hA L) u (wB (nsB n0 ns) L.bs base (yB d tabs))) = I :=
    rdT_of_view hw L.hL.hTs _ I hv
  rw [e]
  refine ⟨hD, fun k => ?_⟩
  rw [hf, srcB_wB]
theorem mOut_mem (hA : RInst.AccC) (base : Mem w) (d : Fin n0 → Elem w)
    (tabs : (t : Fin m) → Fin (ns t) → Elem w) (u : Circuit.Tape (circ hA L))
    (hok : SrcOk (srcL d tabs) nT) (k v : OblivRAM.Word w) :
    (∃ j, mOut hA L base d tabs u j = some (k, v)) ↔ ∃ A ∈ srcL d tabs, ∃ i, A.2 i = some (k, v) := by
  obtain ⟨hD, hf⟩ := mOut_ok L hA base d tabs u hok
  rw [← findKey_iff _ hD, hf]
  exact nwFind_iff k v _ ⟨hok.1, hok.2.1⟩
theorem mOutT_ok (hA : RInst.AccC) (base : Mem w) (d : Fin n0 → Elem w)
    (tabs : (t : Fin m) → Fin (ns t) → Elem w) (u : MT hA L) (hok : SrcOk (srcL d tabs) nT) :
    DistinctKeys (mOutT hA L base d tabs u) ∧
      ∀ k v, (∃ j, mOutT hA L base d tabs u j = some (k, v)) ↔ ∃ A ∈ srcL d tabs, ∃ i, A.2 i = some (k, v) :=
  ⟨(mOut_ok L hA base d tabs _ hok).1, mOut_mem L hA base d tabs _ hok⟩
end gen
section blk0
open Headline.WOL
theorem ofFn_getD {α : Type} (s : List α) (x : α) (n : ℕ) (h : s.length ≤ n) :
    (List.ofFn fun i : Fin n => s.getD i x) = s ++ List.replicate (n - s.length) x := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_ofFn]
    by_cases hi : i < s.length
    · rw [List.getElem_append_left hi, List.getD_eq_getElem _ _ hi]
    · rw [List.getElem_append_right (by omega), List.getD_eq_default _ _ (by omega)]; simp
def d1S (l : List (Ent w)) : List (Elem w) :=
  (l.mergeSort fun e e' => decide (key e ≤ key e')).map toElem
theorem d1S_perm (l : List (Ent w)) : (d1S l).Perm (l.map toElem) :=
  (List.mergeSort_perm _ _).map _
theorem d1A_eq (n : ℕ) (l : List (Ent w)) : d1A n l = fun i : Fin n => (d1S l).getD i none := rfl
theorem d1A_count (n : ℕ) (l : List (Ent w)) (hn : l.length ≤ n) :
    (Finset.univ.filter fun i => (d1A n l i).isSome).card = l.length := by
  rw [← countP_ofFn, d1A_eq, ofFn_getD _ _ _ (by rw [(d1S_perm l).length_eq]; simpa using hn),
    List.countP_append, (d1S_perm l).countP_eq]
  simp [List.countP_map, toElem, Function.comp_def]
theorem d1A_mem (n : ℕ) (l : List (Ent w)) (hn : l.length ≤ n) (k v : OblivRAM.Word w) :
    (∃ i, d1A n l i = some (k, v)) ↔ ∃ e ∈ l, e 0 = k ∧ e 2 = v := by
  have hlen : (d1S l).length ≤ n := by rw [(d1S_perm l).length_eq]; simpa using hn
  constructor
  · rintro ⟨i, hi⟩
    simp only [d1A_eq] at hi
    have hm : some (k, v) ∈ d1S l := by
      by_cases h : (i : ℕ) < (d1S l).length
      · rw [List.getD_eq_getElem _ _ h] at hi; rw [← hi]; exact List.getElem_mem h
      · rw [List.getD_eq_default _ _ (by omega)] at hi; cases hi
    obtain ⟨e, he, hk⟩ := List.mem_map.1 ((d1S_perm l).mem_iff.1 hm)
    simp only [toElem, Option.some.injEq, Prod.mk.injEq] at hk
    exact ⟨e, he, hk.1, hk.2⟩
  · rintro ⟨e, he, rfl, rfl⟩
    have hm : toElem e ∈ d1S l := (d1S_perm l).mem_iff.2 (List.mem_map_of_mem he)
    obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hm
    refine ⟨⟨i, by omega⟩, ?_⟩
    rw [d1A_eq]
    simp only [List.getD_eq_getElem _ _ hi, hie, toElem]
theorem d1A_dk (n : ℕ) (l : List (Ent w)) (hk : (l.map key).Nodup) : DistinctKeys (d1A n l) := by
  intro i j k v v' hi hj
  simp only [d1A_eq] at hi hj
  have hnd : ((l.mergeSort fun e e' => decide (key e ≤ key e')).map key).Nodup :=
    ((List.mergeSort_perm _ _).map key).nodup_iff.2 hk
  by_cases hi' : (i : ℕ) < (d1S l).length
  · by_cases hj' : (j : ℕ) < (d1S l).length
    · rw [List.getD_eq_getElem _ _ hi'] at hi
      rw [List.getD_eq_getElem _ _ hj'] at hj
      simp only [d1S, List.getElem_map, toElem, Option.some.injEq, Prod.mk.injEq] at hi hj
      have hl : (i : ℕ) < (l.mergeSort fun e e' => decide (key e ≤ key e')).length := by
        simpa [d1S] using hi'
      have hl' : (j : ℕ) < (l.mergeSort fun e e' => decide (key e ≤ key e')).length := by
        simpa [d1S] using hj'
      have := (List.Nodup.getElem_inj_iff hnd (i := i) (j := j) (hi := by simpa using hl)
        (hj := by simpa using hl')).1 (by rw [List.getElem_map, List.getElem_map]; exact congrArg (fun x : OblivRAM.Word w => x.val) (hi.1.trans hj.1.symm))
      exact Fin.ext this
    · rw [List.getD_eq_default _ _ (by omega)] at hj; cases hj
  · rw [List.getD_eq_default _ _ (by omega)] at hi; cases hi
end blk0
section trunc
open Headline.HSched Headline.HInst Headline.RInst Headline.HBud Headline.WInst Headline.WOL
theorem cDs_eq {P0 : ℕ} (hP : 0 < P0) : ∀ c, GRun.cDs (due P0) c = c % P0
  | 0 => by simp [GRun.cDs]
  | c + 1 => by
    show (if due P0 (c + 1) then 0 else GRun.cDs (due P0) c + 1) = _
    rw [cDs_eq hP c]
    have hr := Nat.mod_lt c hP
    have key : (c + 1) % P0 = if c % P0 + 1 = P0 then 0 else c % P0 + 1 := by
      rw [Nat.add_mod]
      rcases Nat.lt_or_ge 1 P0 with hp | hp
      · rw [Nat.one_mod_eq_one.2 (by omega)]
        split_ifs with he
        · rw [he, Nat.mod_self]
        · exact Nat.mod_eq_of_lt (by omega)
      · have : P0 = 1 := by omega
        subst this; simp [Nat.mod_one]
    simp only [due, key]
    by_cases he : c % P0 + 1 = P0
    · simp [he]
    · simp [he]
theorem nEs_eq {P0 : ℕ} (hP : 0 < P0) (E : ℕ) : ∀ c, GRun.nEs (due P0) (fun _ => E) c = if P0 ≤ c then E else 0
  | 0 => by simp [GRun.nEs]; omega
  | c + 1 => by
    simp only [GRun.nEs]
    rw [nEs_eq hP E c]
    by_cases h : due P0 (c + 1) = true
    · rw [if_pos h]
      simp only [due, decide_eq_true_eq] at h
      have : P0 ≤ c + 1 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h.2)
      rw [if_pos this]
    · rw [if_neg h]
      simp only [due, decide_eq_true_eq, not_and] at h
      by_cases hc : P0 ≤ c
      · rw [if_pos hc, if_pos (by omega)]
      · rw [if_neg hc, if_neg]
        intro hc'
        have : c + 1 = P0 := by omega
        exact h (by omega) (by rw [this, Nat.mod_self])
theorem vAdL_zero : ∀ n i, CircA1.vAdL n i 0 = []
  | 0, _ => rfl
  | n + 1, i => by simp [CircA1.vAdL, vAdL_zero n (i + 1)]
theorem vAdL_pow : ∀ n i j, j < n → (CircA1.vAdL n i (2 ^ j)).length = 2 ^ (i + j)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, 0, _ => by
    simp [CircA1.vAdL, vAdL_zero]
  | n + 1, i, j + 1, h => by
    simp only [CircA1.vAdL, List.length_append]
    have h2 : 2 ^ (j + 1) % 2 = 0 := by rw [pow_succ]; simp
    have h3 : 2 ^ (j + 1) / 2 = 2 ^ j := by rw [pow_succ]; simp
    rw [if_neg (by omega), h3, vAdL_pow n (i + 1) j (by omega)]
    simp only [List.length_nil, Nat.zero_add]
    ring_nf
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
theorem bI_P0 : (bI hX hC h).P0 = 2 ^ l0 lam := rfl
theorem bI_lv : (bI hX hC h).lv = l0 lam + 1 := rfl
theorem n1W_eq (X : ℕ) (hX1 : 1 ≤ X) :
    n1W hX hC h X = 2 ^ l0 lam + (if 2 ≤ X then n2v N lam + mS lam + mS lam else 0) := by
  have hP : 0 < 2 ^ l0 lam := pow_pos (by norm_num) _
  unfold n1W n1 vAI
  simp only [CircA1.vA, CircA1.vAd, List.length_map, List.length_append, List.length_range]
  unfold cD nEo
  rw [bI_P0, bI_lv, cDs_eq hP, nEs_eq hP]
  have h1 : (X * 2 ^ l0 lam - 1) % 2 ^ l0 lam + 1 = 2 ^ l0 lam := by
    obtain ⟨Y, rfl⟩ : ∃ Y, X = Y + 1 := ⟨X - 1, by omega⟩
    have e : (Y + 1) * 2 ^ l0 lam - 1 = (2 ^ l0 lam - 1) + Y * 2 ^ l0 lam := by
      rw [Nat.add_mul, one_mul]; omega
    rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
  rw [h1, vAdL_pow _ 0 _ (by omega), Nat.zero_add]
  by_cases h2 : 2 ≤ X
  · have : 2 * 2 ^ l0 lam ≤ X * 2 ^ l0 lam := Nat.mul_le_mul_right _ h2
    rw [if_pos h2, if_pos (by omega)]
  · have : X = 1 := by omega
    subst this
    rw [if_neg h2, if_neg (by omega)]
theorem dedup_length : ∀ l : List (Ent w), (dedup l).length ≤ l.length
  | [] => le_rfl
  | e :: l => by
    simp only [dedup, List.length_cons]
    exact Nat.succ_le_succ ((List.length_filter_le _ _).trans (dedup_length l))
theorem d1L_length (V wt : List (Ent w)) : (d1L V wt).length ≤ V.length + wt.length := by
  unfold d1L
  refine (List.length_filter_le _ _).trans ((dedup_length _).trans ?_)
  rw [List.length_append, List.length_mergeSort]
theorem d1L_fits (X : ℕ) (hX1 : 1 ≤ X) (V wt : List (Ent w)) (hV : V.length ≤ 2 ^ l0 lam)
    (hwt : wt.length ≤ if 2 ≤ X then n2v N lam + mS lam + mS lam else 0) :
    (d1L V wt).length ≤ n1W hX hC h X := by
  rw [n1W_eq hX hC h X hX1]
  have := d1L_length V wt
  split_ifs at hwt ⊢ <;> omega
end trunc
section conc
open Headline.WOL
theorem d1L_keys (V wt : List (Ent w)) : ((d1L V wt).map key).Nodup :=
  (dedup_nodup_keys _).sublist (List.filter_sublist.map _)
theorem mrg_gen {m n0 nT : ℕ} {ns : Fin m → ℕ} (L : Lay w m n0 nT ns) (hA : RInst.AccC) (base : Mem w)
    (V wt : List (Ent w)) (tabs : (t : Fin m) → Fin (ns t) → Elem w) (u : MT hA L)
    (hfit : (d1L V wt).length ≤ n0)
    (hT : ∀ t, DistinctKeys (tabs t))
    (hTT : ∀ t t' (j : Fin (ns t)) (j' : Fin (ns t')) (k v v' : OblivRAM.Word w),
      tabs t j = some (k, v) → tabs t' j' = some (k, v') → t = t')
    (hTD : ∀ t j (k v : OblivRAM.Word w), tabs t j = some (k, v) → ∀ e ∈ d1L V wt, e 0 ≠ k)
    (hcap : (d1L V wt).length + ∑ t, (Finset.univ.filter fun j => (tabs t j).isSome).card ≤ nT) :
    DistinctKeys (mOutT hA L base (d1A n0 (d1L V wt)) tabs u) ∧
      ∀ k v, (∃ j, mOutT hA L base (d1A n0 (d1L V wt)) tabs u j = some (k, v)) ↔
        (∃ e ∈ d1L V wt, e 0 = k ∧ e 2 = v) ∨ ∃ t j, tabs t j = some (k, v) := by
  have hok : SrcOk (srcL (d1A n0 (d1L V wt)) tabs) nT := by
    refine ⟨?_, ?_, ?_⟩
    · intro B hB
      rcases List.mem_cons.1 hB with rfl | hB
      · exact d1A_dk _ _ (d1L_keys _ _)
      · obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hB
        exact hT t
    · refine List.pairwise_cons.2 ⟨?_, List.pairwise_ofFn.2 ?_⟩
      · intro B hB i j k v v' h1 h2
        obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hB
        obtain ⟨e, he, hk, -⟩ := (d1A_mem _ _ hfit k v).1 ⟨i, h1⟩
        exact hTD t j k v' h2 e he hk
      · intro t t' htt' i j k v v' h1 h2
        exact (ne_of_lt htt') (hTT t t' i j k v v' h1 h2)
    · simp only [srcL, List.map_cons, List.sum_cons, List.map_ofFn, List.sum_ofFn]
      rw [d1A_count _ _ hfit]
      exact hcap
  obtain ⟨hD, hm⟩ := mOutT_ok L hA base _ _ u hok
  refine ⟨hD, fun k v => ?_⟩
  rw [hm]
  constructor
  · rintro ⟨B, hB, i, hi⟩
    rcases List.mem_cons.1 hB with rfl | hB
    · exact Or.inl ((d1A_mem _ _ hfit k v).1 ⟨i, hi⟩)
    · obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hB
      exact Or.inr ⟨t, i, hi⟩
  · rintro (h1 | ⟨t, j, hj⟩)
    · obtain ⟨i, hi⟩ := (d1A_mem _ _ hfit k v).2 h1
      exact ⟨_, List.mem_cons_self, i, hi⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨t, rfl⟩), j, hj⟩
end conc
end Headline.WIMrg
end
section
set_option autoImplicit false
namespace Headline.WIStep
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.WOram Headline.WSched Headline.WOL Headline.WIPub Headline.WIInv Headline.WIRun Headline.Access Headline.DView Headline.CCall Headline.HSched CombX.Call Headline.Lazy Headline.Dict
section look
variable {w K m₁ m₂ N : ℕ} (P : Pub w) (A : OblivRAM.Adversary w N)
  (n : ℕ → ℕ) (M : ℕ → Machine w K) (fu Tl : ℕ → ℕ) (Sim : ℕ → ℕ → PMF (List Trace))
  (κ : (i : ℕ) → StashKernel w (n i) m₁ m₂) (mU : ℕ → Type) (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WR w → (ℕ → ℕ → Elem w) → mU i → Fin (n i) → Elem w)
theorem lk_step' (X : ℕ) (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) (I : ℕ → Elem w) (L : List Trace) (h : LHist w)
    (Q : List (Option (Word w))) (hs : ω.sl X = .ideal I L h Q) (D : Word w → Word w)
    (hDK : DKs (WPI P A n M fu Tl Sim κ mU mν mG) ω X)
    (hS : ω.r.fnd = false → some (ω.r.rq 1) ∈ ω.gl X → (∃ e, lkV ω.r.V (ω.r.rq 1) = some e) ∨
      (∃ Z, X < Z ∧ Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω Z (ω.r.rq 1)) ∨ ∃ v, Wait P A n M fu Tl Sim κ mU mν mG ω (ω.r.rq 1) v)
    (hHv : ∀ v, Has (WPI P A n M fu Tl Sim κ mU mν mG) ω X (ω.r.rq 1) v → some (ω.r.rq 1) ∉ ω.gl X → v = D (ω.r.rq 1))
    (hNf : ω.r.fnd = false → lkV ω.r.V (ω.r.rq 1) = none ∧ (∀ Z, X < Z → ∀ v, ¬ Has (WPI P A n M fu Tl Sim κ mU mν mG) ω Z (ω.r.rq 1) v) ∧
      ∀ v, ¬ Wait P A n M fu Tl Sim κ mU mν mG ω (ω.r.rq 1) v)
    (hFd : ω.r.fnd = true → ω.r.an = D (ω.r.rq 1) ∧ (∀ Z, ¬ Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω Z (ω.r.rq 1)) ∧
      ∀ v, ¬ Wait P A n M fu Tl Sim κ mU mν mG ω (ω.r.rq 1) v)
    (hU2 : ∀ Z Z', Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω Z (ω.r.rq 1) → Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω Z' (ω.r.rq 1) → Z = Z')
    (hR : rep (ω.gl X) = false) (hQ : ∀ k', some k' ∈ Q ↔ some k' ∈ ω.gl X) :
    let ω' := lkI (WPI P A n M fu Tl Sim κ mU mν mG) X ω I L h Q
    (ω'.r.fnd = false → lkV ω'.r.V (ω'.r.rq 1) = none ∧ (∀ Z, X ≤ Z → ∀ v, ¬ Has (WPI P A n M fu Tl Sim κ mU mν mG) ω' Z (ω'.r.rq 1) v) ∧
      ∀ v, ¬ Wait P A n M fu Tl Sim κ mU mν mG ω' (ω'.r.rq 1) v) ∧
    (ω'.r.fnd = true → ω'.r.an = D (ω'.r.rq 1) ∧ (∀ Z, ¬ Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω' Z (ω'.r.rq 1)) ∧
      ∀ v, ¬ Wait P A n M fu Tl Sim κ mU mν mG ω' (ω'.r.rq 1) v) ∧
    rep (ω'.gl X) = false ∧
    ((∃ v, Has (WPI P A n M fu Tl Sim κ mU mν mG) ω' X (ω'.r.rq 1) v) → some (ω'.r.rq 1) ∈ ω'.gl X) ∧
    (∀ k', some k' ∈ ω'.gl X ↔ some k' ∈ ω.gl X ∨ (ω.r.fnd = false ∧ k' = ω.r.rq 1)) ∧
    ω'.sl X = .ideal I L (h ++ [(idealAnswer (rsA (n X) I) (gq (WPI P A n M fu Tl Sim κ mU mν mG) X ω), L.getD (h.length + 1) [])])
      (Q ++ [gq (WPI P A n M fu Tl Sim κ mU mν mG) X ω]) ∧
    (∀ k', some k' ∈ Q ++ [gq (WPI P A n M fu Tl Sim κ mU mν mG) X ω] ↔ some k' ∈ ω'.gl X) := by
  intro ω'
  have eV : ω'.r.V = ω.r.V := rfl
  have erq : ω'.r.rq = ω.r.rq := rfl
  have ewt : ω'.r.wt = ω.r.wt := rfl
  have eout : ω'.out = ω.out := rfl
  have esl : ∀ Z, Z ≠ X → ω'.sl Z = ω.sl Z := fun Z hZ => Function.update_of_ne hZ _ _
  have eslX : ω'.sl X = .ideal I L (h ++ [(idealAnswer (rsA (n X) I) (gq (WPI P A n M fu Tl Sim κ mU mν mG) X ω), L.getD (h.length + 1) [])])
      (Q ++ [gq (WPI P A n M fu Tl Sim κ mU mν mG) X ω]) := Function.update_self _ _ _
  have egl : ∀ Z, Z ≠ X → ω'.gl Z = ω.gl Z := fun Z hZ => Function.update_of_ne hZ _ _
  have eglX : ω'.gl X = ω.gl X ++ [WOL.qry X ω.r] := Function.update_self _ _ _
  have eHas : ∀ Z k v, Has (WPI P A n M fu Tl Sim κ mU mν mG) ω' Z k v ↔ Has (WPI P A n M fu Tl Sim κ mU mν mG) ω Z k v := by
    intro Z k v
    by_cases hZ : Z = X
    · subst hZ; simp only [Has, eslX, hs, inpOf]
    · simp only [Has, esl Z hZ]
  have eWait : ∀ k v, Wait P A n M fu Tl Sim κ mU mν mG ω' k v ↔ Wait P A n M fu Tl Sim κ mU mν mG ω k v := by
    intro k v; simp only [Wait, InO, eout, ewt]
  have eUnv : ∀ Z k, Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω' Z k → Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω Z k := by
    intro Z k ⟨⟨v, hh⟩, hn⟩
    refine ⟨⟨v, (eHas Z k v).1 hh⟩, fun hm => hn ?_⟩
    by_cases hZ : Z = X
    · subst hZ; rw [eglX]; exact List.mem_append_left _ hm
    · rw [egl Z hZ]; exact hm
  have egq : gq (WPI P A n M fu Tl Sim κ mU mν mG) X ω = guardQ (WOL.qry X ω.r) (ω.gl X) := rfl
  have er : ω'.r = WOL.rcv P X ω.r (idealAnswer (rsA (n X) I) (gq (WPI P A n M fu Tl Sim κ mU mν mG) X ω), L.getD (h.length + 1) []) := rfl
  set ka := ω.r.rq 1 with hka
  rw [erq]
  cases hf : ω.r.fnd with
  | true =>
    obtain ⟨han, hnu, hnw⟩ := hFd hf
    have hq : WOL.qry X ω.r = none := by simp [WOL.qry, hf]
    have hg : gq (WPI P A n M fu Tl Sim κ mU mν mG) X ω = none := by rw [egq, hq]; rfl
    have hf' : ω'.r.fnd = true := by rw [er]; simp [WOL.rcv, hf]
    have ha' : ω'.r.an = ω.r.an := by rw [er]; simp [WOL.rcv, hf]
    refine ⟨(fun h' => by rw [hf'] at h'; cases h'), fun _ => ⟨by rw [ha', han], fun Z hZ => hnu Z (eUnv Z _ hZ),
      fun v hv => hnw v ((eWait _ v).1 hv)⟩, ?_, ?_, ?_, eslX, ?_⟩
    · rw [eglX, hq, rep_snoc_none]; exact hR
    · rintro ⟨v, hv⟩
      rw [eglX]
      refine List.mem_append_left _ ?_
      by_contra hc
      exact hnu X ⟨⟨v, (eHas X ka v).1 hv⟩, hc⟩
    · intro k'
      rw [eglX, hq]; simp
    · intro k'
      rw [eglX, hq, hg]; simp [hQ k']
  | false =>
    obtain ⟨hV, hZ, hW⟩ := hNf hf
    have hq : WOL.qry X ω.r = some ka := by simp [WOL.qry, hf, hka]
    have hnin : some ka ∉ ω.gl X := by
      intro hm
      rcases hS hf hm with ⟨e, he⟩ | ⟨Z, hXZ, ⟨v, hv⟩, -⟩ | ⟨v, hv⟩
      · rw [hV] at he; cases he
      · exact hZ Z hXZ v hv
      · exact hW v hv
    have hg : gq (WPI P A n M fu Tl Sim κ mU mν mG) X ω = some ka := by
      rw [egq, hq]; simp [guardQ, hnin]
    have hrep : rep (ω'.gl X) = false := by rw [eglX, hq]; exact rep_snoc_some _ ka hnin hR
    have hgl' : ∀ k', some k' ∈ ω'.gl X ↔ some k' ∈ ω.gl X ∨ (false = false ∧ k' = ka) := by
      intro k'; rw [eglX, hq]; simp
    have hQ' : ∀ k', some k' ∈ Q ++ [gq (WPI P A n M fu Tl Sim κ mU mν mG) X ω] ↔ some k' ∈ ω'.gl X := by
      intro k'; rw [eglX, hq, hg]; simp [hQ k']
    by_cases hX : ∃ v, Has (WPI P A n M fu Tl Sim κ mU mν mG) ω X ka v
    · obtain ⟨v, j, hj, hIj⟩ := hX
      rw [hs] at hIj
      have hans : idealAnswer (rsA (n X) I) (gq (WPI P A n M fu Tl Sim κ mU mν mG) X ω) = some v := by
        rw [hg]
        exact idealAnswer_has I (fun j j' k v v' h1 h2 h3 h4 => hDK j j' k v v' h1 h2 (by rw [hs]; exact h3)
          (by rw [hs]; exact h4)) hj hIj
      have hvD : v = D ka := hHv v ⟨j, hj, by rw [hs]; exact hIj⟩ hnin
      have hf' : ω'.r.fnd = true := by rw [er, hans]; simp [WOL.rcv]
      have ha' : ω'.r.an = v := by rw [er, hans]; simp [WOL.rcv, hf]
      refine ⟨(fun h' => by rw [hf'] at h'; cases h'), fun _ => ⟨by rw [ha', hvD], ?_,
        fun v' hv' => hW v' ((eWait _ v').1 hv')⟩, hrep, ?_, hgl', eslX, hQ'⟩
      · intro Z hZu
        have hu := eUnv Z ka hZu
        have hXu : Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω X ka := ⟨⟨v, j, hj, by rw [hs]; exact hIj⟩, hnin⟩
        have := hU2 Z X hu hXu
        subst this
        exact hZu.2 ((hgl' ka).2 (Or.inr ⟨rfl, rfl⟩))
      · intro _; exact (hgl' ka).2 (Or.inr ⟨rfl, rfl⟩)
    · have hn : ∀ j v, j < n X → I j ≠ some (ka, v) := fun j v hj hI =>
        hX ⟨v, j, hj, by rw [hs]; exact hI⟩
      have hans : idealAnswer (rsA (n X) I) (gq (WPI P A n M fu Tl Sim κ mU mν mG) X ω) = none := by
        rw [hg]; exact idealAnswer_nhas I hn
      have hf' : ω'.r.fnd = false := by rw [er, hans]; simp [WOL.rcv, hf]
      refine ⟨fun _ => ⟨by rw [eV]; exact hV, fun Z hXZ v hv => ?_, fun v hv => hW v ((eWait _ v).1 hv)⟩,
        (fun h' => by rw [hf'] at h'; cases h'), hrep, ?_, hgl', eslX, hQ'⟩
      · rcases Nat.eq_or_lt_of_le hXZ with rfl | hlt
        · exact hX ⟨v, (eHas _ ka v).1 hv⟩
        · exact hZ Z hlt v ((eHas Z ka v).1 hv)
      · rintro ⟨v, hv⟩; exact absurd ⟨v, (eHas X ka v).1 hv⟩ hX
end look
def Dd (Kl P0 T c b : ℕ) : Prop := c + 1 = T ∨ aliveB Kl b ((c + 1) / P0) = false
def capL (Kl P0 N j : ℕ) : ℕ := if j + 1 < Kl then P0 * 2 ^ j else N
def ExS (Kl P0 c j : ℕ) : Prop :=
  fullR Kl (c / P0) j = true ∧ aliveB Kl (bt Kl (c / P0) j) ((c + 1) / P0) = false
instance instDecidableExS (Kl P0 c j : ℕ) : Decidable (ExS Kl P0 c j) := by unfold ExS; infer_instance
noncomputable def sumE (Kl P0 _T c i : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, if ExS Kl P0 c j then f j else 0
theorem sumE_succ (Kl P0 T c i : ℕ) (f : ℕ → ℕ) :
    sumE Kl P0 T c (i + 1) f = sumE Kl P0 T c i f + (if ExS Kl P0 c i then f i else 0) := by
  unfold sumE; rw [Finset.sum_range_succ]
theorem sumE_of_not (Kl P0 T c i : ℕ) (f : ℕ → ℕ) (h : ¬ ExS Kl P0 c i) :
    sumE Kl P0 T c (i + 1) f = sumE Kl P0 T c i f := by
  rw [sumE_succ, if_neg h, Nat.add_zero]
theorem sumE_of_ex (Kl P0 T c i : ℕ) (f : ℕ → ℕ) (h : ExS Kl P0 c i) :
    sumE Kl P0 T c (i + 1) f = sumE Kl P0 T c i f + f i := by
  rw [sumE_succ, if_pos h]
theorem sumE_zero (Kl P0 T c i : ℕ) (f : ℕ → ℕ) (h : ∀ j, ¬ ExS Kl P0 c j) : sumE Kl P0 T c i f = 0 := by
  classical
  unfold sumE
  exact Finset.sum_eq_zero fun j _ => if_neg (h j)
theorem card_lt_N {w N : ℕ} (S : Finset (Word w)) (h : ∀ k ∈ S, k.val < N) : S.card ≤ N := by
  have hs : S.map ⟨Fin.val, Fin.val_injective⟩ ⊆ Finset.range N := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hx
    exact Finset.mem_range.2 (h k hk)
  have := Finset.card_le_card hs
  rwa [Finset.card_map, Finset.card_range] at this
theorem alive_bt {Kl X r : ℕ} (h : aliveB Kl X r = true) : bt Kl r (tgt Kl X) = X :=
  ((alive_iff Kl X r).1 h).2
theorem alive_full {Kl X r : ℕ} (h : aliveB Kl X r = true) : fullR Kl r (tgt Kl X) = true :=
  ((alive_iff Kl X r).1 h).1
theorem alive_uniq {Kl X Y r : ℕ} (hX : aliveB Kl X r = true) (hY : aliveB Kl Y r = true)
    (h : tgt Kl X = tgt Kl Y) : X = Y := by
  rw [← alive_bt hX, ← alive_bt hY, h]
theorem mul_le_of_alive {Kl P0 X c : ℕ} (h : aliveB Kl X (c / P0) = true) : X * P0 ≤ c :=
  (Nat.mul_le_mul_right _ (alive_le Kl h).2).trans (Nat.div_mul_le_self c P0)
section rel
variable {w K m₁ m₂ N : ℕ} (P : Pub w) (A : OblivRAM.Adversary w N)
  (n : ℕ → ℕ) (M : ℕ → Machine w K) (fu Tl : ℕ → ℕ) (Sim : ℕ → ℕ → PMF (List Trace))
  (κ : (i : ℕ) → StashKernel w (n i) m₁ m₂) (mU : ℕ → Type) (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WR w → (ℕ → ℕ → Elem w) → mU i → Fin (n i) → Elem w)
theorem has_isI (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) (X : ℕ) (k v : Word w) (h : Has (WPI P A n M fu Tl Sim κ mU mν mG) ω X k v) : IsI P A n M fu Tl Sim κ mU mν mG ω X := by
  obtain ⟨j, -, hj⟩ := h
  revert hj
  cases hs : ω.sl X with
  | emp => intro hj; cases hj
  | real x => intro hj; cases hj
  | ideal I L h Q => intro _; exact ⟨I, L, h, Q, hs⟩
theorem sem_mono (D : Word w → Word w) (ex ex' : Word w → Prop) (hex : ∀ k, ex k → ex' k)
    (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) (H : Sem P A n M fu Tl Sim κ mU mν mG D ex ω) : Sem P A n M fu Tl Sim κ mU mν mG D ex' ω := by
  refine ⟨H.vV, H.vU, H.vW, H.uVU, H.uVW, H.uUU, H.uUW, fun k hk => H.zr k (fun h => hk (hex k h)),
    fun Y k hk => H.sS Y k (fun h => hk (hex k h)), H.dk, H.rp, H.qg, H.f6⟩
open Classical in
noncomputable def keysOf (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) (X : ℕ) : Finset (Word w) :=
  Finset.univ.filter fun k => ∃ v, Has (WPI P A n M fu Tl Sim κ mU mν mG) ω X k v
def WaitS (Kl P0 c : ℕ) (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) (k v : Word w) : Prop :=
  (∃ Y j, ω.out Y j = some (k, v) ∧ aliveB Kl Y ((c + 1) / P0) = false) ∨
    ∃ e ∈ ω.r.wt, realE e = true ∧ e 0 = k ∧ e 2 = v
theorem waitS_wait (Kl P0 c : ℕ) (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) (k v : Word w)
    (h : WaitS P A n M fu Tl Sim κ mU mν mG Kl P0 c ω k v) : Wait P A n M fu Tl Sim κ mU mν mG ω k v := by
  rcases h with ⟨Y, j, h1, -⟩ | h
  · exact Or.inl ⟨Y, j, h1⟩
  · exact Or.inr h
open Classical in
noncomputable def WK (Kl P0 c : ℕ) (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) : Finset (Word w) :=
  Finset.univ.filter fun k => ∃ v, WaitS P A n M fu Tl Sim κ mU mν mG Kl P0 c ω k v
theorem mem_keysOf (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) (X : ℕ) (k : Word w) : k ∈ keysOf P A n M fu Tl Sim κ mU mν mG ω X ↔ ∃ v, Has (WPI P A n M fu Tl Sim κ mU mν mG) ω X k v := by
  classical
  unfold keysOf; simp
theorem mem_WK (Kl P0 c : ℕ) (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) (k : Word w) : k ∈ WK P A n M fu Tl Sim κ mU mν mG Kl P0 c ω ↔ ∃ v, WaitS P A n M fu Tl Sim κ mU mν mG Kl P0 c ω k v := by
  classical
  unfold WK; simp
variable (Kl P0 T : ℕ) (L : List Trace)
structure PubR (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) (a : (ℕ → List Trace) × PS) : Prop where
  rL : ω.r.L = L
  ip : ω.r.ip = a.2.ip
  tr : ω.r.tr = a.2.tr
  pd : ω.r.pend = a.2.pend
  ht : ω.r.h.map Prod.snd = a.2.htr
  sl : ∀ X I L' h Q, ω.sl X = .ideal I L' h Q → L' = a.1 X ∧ h.length = a.2.cnt X
  se : ∀ X, ω.sl X = .emp ∨ IsI P A n M fu Tl Sim κ mU mν mG ω X
structure Core (c : ℕ) (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) (a : (ℕ → List Trace) × PS) : Prop where
  pub : PubR P A n M fu Tl Sim κ mU mν mG L ω a
  hl : ω.r.h.length = c
  ih : IdealH A ω.r.h
  fl : ω.flag = false
  dd : ω.dead = false
structure BFull (c : ℕ) (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) : Prop where
  rc : ω.r.c = c
  sem : Sem P A n M fu Tl Sim κ mU mν mG (Dw (memOf A ω.r.h)) (fun _ => False) ω
  wt0 : ω.r.wt = []
  out0 : ∀ Y j, ω.out Y j = none
  sl : ∀ X, IsI P A n M fu Tl Sim κ mU mν mG ω X ↔ 1 ≤ X ∧ aliveB Kl X (c / P0) = true
  vr : ∀ e ∈ ω.r.V, realE e = true ∧ (e 0).val < N
  vl : ω.r.V.length = c % P0
  kN : ∀ X k v, Has (WPI P A n M fu Tl Sim κ mU mν mG) ω X k v → k.val < N
  lg1 : ∀ q ∈ ω.r.lg, q.1 < c ∧ q.2 < N
  f5 : ∀ X k v, Has (WPI P A n M fu Tl Sim κ mU mν mG) ω X k v → (∃ q ∈ ω.r.lg, X * P.p0 ≤ q.1 ∧ q.2 = k.val) → some k ∈ ω.gl X
  cap : ∀ X, IsI P A n M fu Tl Sim κ mU mν mG ω X → tgt Kl X + 1 < Kl → (keysOf P A n M fu Tl Sim κ mU mν mG ω X).card ≤ P0 * 2 ^ tgt Kl X
def BR (c : ℕ) (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) (a : (ℕ → List Trace) × PS) : Prop :=
  Core P A n M fu Tl Sim κ mU mν mG L c ω a ∧ (c < T → BFull P A n M fu Tl Sim κ mU mν mG Kl P0 c ω)
structure LpR (c i₁ i₂ : ℕ) (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) (a : (ℕ → List Trace) × PS) : Prop where
  core : Core P A n M fu Tl Sim κ mU mν mG L c ω a
  rc : ω.r.c = c
  rq : ω.r.rq = (A ω.r.h).encode
  sem : Sem P A n M fu Tl Sim κ mU mν mG (Dw (memOf A ω.r.h)) (fun k => k = ω.r.rq 1 ∨ c + 1 = T) ω
  ts : TS P A n M fu Tl Sim κ mU mν mG ω
  sl : ∀ X, IsI P A n M fu Tl Sim κ mU mν mG ω X ↔ 1 ≤ X ∧ aliveB Kl X (c / P0) = true ∧ ¬ (tgt Kl X < i₂ ∧ Dd Kl P0 T c X)
  ot : ∀ Y j k v, ω.out Y j = some (k, v) →
    1 ≤ Y ∧ aliveB Kl Y (c / P0) = true ∧ tgt Kl Y < i₂ ∧ Dd Kl P0 T c Y ∧ j < n Y
  vr : ∀ e ∈ ω.r.V, realE e = true ∧ (e 0).val < N
  vl : ω.r.V.length = c % P0
  kN : ∀ X k v, Has (WPI P A n M fu Tl Sim κ mU mν mG) ω X k v → k.val < N
  wN : ∀ k v, Wait P A n M fu Tl Sim κ mU mν mG ω k v → k.val < N
  kaN : (ω.r.rq 1).val < N
  lg1 : ∀ q ∈ ω.r.lg, q.1 ≤ c ∧ q.2 < N
  lg2 : (c, (ω.r.rq 1).val) ∈ ω.r.lg
  f5 : ∀ X k v, Has (WPI P A n M fu Tl Sim κ mU mν mG) ω X k v → (∃ q ∈ ω.r.lg, X * P.p0 ≤ q.1 ∧ q.2 = k.val) →
    some k ∈ ω.gl X ∨ (i₁ ≤ tgt Kl X ∧ k = ω.r.rq 1)
  cap : ∀ X, IsI P A n M fu Tl Sim κ mU mν mG ω X → tgt Kl X + 1 < Kl → (keysOf P A n M fu Tl Sim κ mU mν mG ω X).card ≤ P0 * 2 ^ tgt Kl X
  wk : (WK P A n M fu Tl Sim κ mU mν mG Kl P0 c ω).card ≤ sumE Kl P0 T c i₂ (capL Kl P0 N)
  wl : ω.r.wt.length ≤ sumE Kl P0 T c i₂ (fun _ => m₁ + m₂)
  nf : ω.r.fnd = false → lkV ω.r.V (ω.r.rq 1) = none ∧
    (∀ Z, tgt Kl Z < i₁ → ∀ v, ¬ Has (WPI P A n M fu Tl Sim κ mU mν mG) ω Z (ω.r.rq 1) v) ∧
    (∀ v, ¬ Wait P A n M fu Tl Sim κ mU mν mG ω (ω.r.rq 1) v) ∧ ω.r.an = Word.zero w ∧
    (Dw (memOf A ω.r.h) (ω.r.rq 1) = Word.zero w ∨ ∃ Z, Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω Z (ω.r.rq 1)) ∧
    (∀ Y, IsI P A n M fu Tl Sim κ mU mν mG ω Y → i₁ ≤ tgt Kl Y → some (ω.r.rq 1) ∈ ω.gl Y → ∃ Z, Y < Z ∧ Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω Z (ω.r.rq 1))
  fd : ω.r.fnd = true → ω.r.an = Dw (memOf A ω.r.h) (ω.r.rq 1) ∧ (∀ Z, ¬ Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω Z (ω.r.rq 1)) ∧
    ∀ v, ¬ Wait P A n M fu Tl Sim κ mU mν mG ω (ω.r.rq 1) v
theorem lkV_none_of {V : List (Ent w)} {k : Word w} (h : (lkV V k).isSome = false) : lkV V k = none := by
  cases h' : lkV V k with
  | none => rfl
  | some e => rw [h'] at h; cases h
theorem ga_step (hN : N + 1 < 2 ^ w) (k : ℕ) (O : Oracle w) (c : ℕ) (hc : c < T) (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St)
    (a : (ℕ → List Trace) × PS) (H : BR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c ω a) :
    ∀ ω' ∈ (stepF (WPI P A n M fu Tl Sim κ mU mν mG) k O (.env (.ga c)) ω).support,
      LpR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c 0 0 ω' (a.1, psStep P L Tl a.1 (.env (.ga c)) a.2) := by
  intro ω' hω'
  rw [stepF_env, PMF.support_pure, Set.mem_singleton_iff] at hω'
  subst hω'
  obtain ⟨C, F⟩ := H
  have F := F hc
  have hN' : N < 2 ^ w := by omega
  have noW : ∀ k v, ¬ Wait P A n M fu Tl Sim κ mU mν mG ω k v := by
    rintro k v (⟨Y, j, hY⟩ | ⟨e, he, -⟩)
    · exact (Option.some_ne_none _ (hY.symm.trans (F.out0 Y j))).elim
    · rw [show ω.r.wt = [] from F.wt0] at he; cases he
  have hWK : WK P A n M fu Tl Sim κ mU mν mG Kl P0 c ω = ∅ :=
    Finset.eq_empty_of_forall_notMem fun k hk => by
      obtain ⟨v, hv⟩ := (mem_WK P A n M fu Tl Sim κ mU mν mG Kl P0 c _ k).1 hk
      exact noW k v (waitS_wait P A n M fu Tl Sim κ mU mν mG Kl P0 c ω k v hv)
  have hkaN : ((A ω.r.h).encode 1).val < N := by rw [enc1_val hN']; exact (A ω.r.h).addr.2
  refine
    { core := ⟨⟨C.pub.rL, ?_, ?_, C.pub.pd, C.pub.ht, C.pub.sl, C.pub.se⟩, C.hl, C.ih, C.fl, C.dd⟩
      rc := F.rc
      rq := rfl
      sem := ?_
      ts := ⟨fun Y j _ k v _ h1 => (Option.some_ne_none _ (h1.symm.trans (F.out0 Y j))).elim,
        fun Y _ j _ k v _ h1 => (Option.some_ne_none _ (h1.symm.trans (F.out0 Y j))).elim,
        fun Y j k v h1 => (Option.some_ne_none _ (h1.symm.trans (F.out0 Y j))).elim⟩
      sl := fun X => (F.sl X).trans (by simp)
      ot := fun Y j k v h1 => (Option.some_ne_none _ (h1.symm.trans (F.out0 Y j))).elim
      vr := F.vr
      vl := F.vl
      kN := F.kN
      wN := fun k v h => absurd h (noW k v)
      kaN := hkaN
      lg1 := ?_
      lg2 := List.mem_append_right _ (List.mem_singleton.2 rfl)
      f5 := ?_
      cap := F.cap
      wk := by show (WK P A n M fu Tl Sim κ mU mν mG Kl P0 c ω).card ≤ _; rw [hWK]; simp
      wl := by show ω.r.wt.length ≤ _; rw [F.wt0]; simp
      nf := ?_
      fd := ?_ }
  · show ω.r.ip + P.nL c = a.2.ip + P.nL c; rw [C.pub.ip]
  · show relT P.baseP (simSeg ω.r.L ω.r.ip (P.nL c)) ++ svTr P.sbP 990 =
      relT P.baseP (simSeg L a.2.ip (P.nL c)) ++ svTr P.sbP 990
    rw [C.pub.rL, C.pub.ip]
  · exact sem_frame P A n M fu Tl Sim κ mU mν mG _ _ ω _ rfl rfl rfl rfl rfl (fun q hq => List.mem_append_left _ hq)
      (sem_mono P A n M fu Tl Sim κ mU mν mG _ _ _ (fun _ h => h.elim) ω F.sem)
  · intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact ⟨(F.lg1 q hq).1.le, (F.lg1 q hq).2⟩
    · rw [List.mem_singleton.1 hq]; exact ⟨le_refl _, hkaN⟩
  · rintro X k v hH ⟨q, hq, h1, h2⟩
    rcases List.mem_append.1 hq with hq | hq
    · exact Or.inl (F.f5 X k v hH ⟨q, hq, h1, h2⟩)
    · rw [List.mem_singleton.1 hq] at h2
      exact Or.inr ⟨Nat.zero_le _, Fin.ext h2.symm⟩
  · intro hf
    have hl : lkV ω.r.V ((A ω.r.h).encode 1) = none := lkV_none_of hf
    refine ⟨hl, fun Z h _ => absurd h (Nat.not_lt_zero _), fun v => noW _ v, ?_, ?_, ?_⟩
    · show ((lkV ω.r.V ((A ω.r.h).encode 1)).map fun e => e 2).getD (Word.zero w) = Word.zero w
      rw [hl]; rfl
    · by_cases hU : ∃ Z, Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω Z ((A ω.r.h).encode 1)
      · exact Or.inr hU
      · exact Or.inl (F.sem.zr _ id hl (fun Z hz => hU ⟨Z, hz⟩) (fun v hw => noW _ v hw))
    · intro Y hY _ hg
      rcases F.sem.sS Y _ id hY hg with ⟨e, he⟩ | h | ⟨v, hv⟩
      · exact (Option.some_ne_none _ (he.symm.trans hl)).elim
      · exact h
      · exact absurd hv (noW _ v)
  · intro hf
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hf
    refine ⟨?_, fun Z hu => F.sem.uVU Z _ e he hu, fun v hw => F.sem.uVW _ e v he hw⟩
    show ((lkV ω.r.V ((A ω.r.h).encode 1)).map fun e => e 2).getD (Word.zero w) = _
    rw [he]; exact F.sem.vV _ e he
theorem gl_step (k : ℕ) (O : Oracle w) (c i i₁ i₂ : ℕ) (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) (a : (ℕ → List Trace) × PS)
    (H : LpR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c i₁ i₂ ω a) :
    ∀ ω' ∈ (stepF (WPI P A n M fu Tl Sim κ mU mν mG) k O (.env (.gl c i)) ω).support,
      LpR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c i₁ i₂ ω' (a.1, psStep P L Tl a.1 (.env (.gl c i)) a.2) := by
  intro ω' hω'
  rw [stepF_env, PMF.support_pure, Set.mem_singleton_iff] at hω'
  subst hω'
  exact H
theorem skip_step (c i : ℕ) (hf : fullR Kl (c / P0) i = false) (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) (a : (ℕ → List Trace) × PS)
    (H : LpR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c i i ω a) : LpR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c (i + 1) (i + 1) ω a := by
  have nE : ¬ ExS Kl P0 c i := fun h => by rw [h.1] at hf; cases hf
  have hlev : ∀ X, IsI P A n M fu Tl Sim κ mU mν mG ω X → tgt Kl X ≠ i := by
    intro X hX he
    have := ((H.sl X).1 hX).2.1
    rw [← he, alive_full this] at hf; cases hf
  refine { H with sl := ?_, ot := ?_, f5 := ?_, wk := ?_, wl := ?_, nf := ?_ }
  · intro X
    rw [H.sl X]
    constructor
    · rintro ⟨h1, h2, h3⟩; refine ⟨h1, h2, fun ⟨h4, h5⟩ => h3 ⟨?_, h5⟩⟩
      have : tgt Kl X ≠ i := by intro he; rw [← he, alive_full h2] at hf; cases hf
      omega
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun ⟨h4, h5⟩ => h3 ⟨by omega, h5⟩⟩
  · intro Y j k v h1
    obtain ⟨a1, a2, a3, a4, a5⟩ := H.ot Y j k v h1
    exact ⟨a1, a2, by omega, a4, a5⟩
  · intro X k v hH hq
    rcases H.f5 X k v hH hq with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨by have := hlev X (has_isI P A n M fu Tl Sim κ mU mν mG ω X k v hH); omega, h2⟩
  · rw [sumE_of_not _ _ _ _ _ _ nE]; exact H.wk
  · rw [sumE_of_not _ _ _ _ _ _ nE]; exact H.wl
  · intro hfd
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H.nf hfd
    refine ⟨h1, fun Z hZ v hv => ?_, h3, h4, h5, fun Y hY hi hg => h6 Y hY (by omega) hg⟩
    have := hlev Z (has_isI P A n M fu Tl Sim κ mU mν mG ω Z _ v hv)
    exact h2 Z (by omega) v hv
theorem lk_stepR (hp0 : P.p0 = P0) (k : ℕ) (O : Oracle w) (c i : ℕ) (hck : c / P0 ≤ k)
    (hf : fullR Kl (c / P0) i = true) (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) (a : (ℕ → List Trace) × PS)
    (H : LpR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c i i ω a) :
    ∀ ω' ∈ (stepF (WPI P A n M fu Tl Sim κ mU mν mG) k O (.lk (bt Kl (c / P0) i)) ω).support,
      LpR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c (i + 1) i ω' (a.1, psStep P L Tl a.1 (.lk (bt Kl (c / P0) i)) a.2) := by
  set b := bt Kl (c / P0) i with hbdef
  obtain ⟨hb1, htb, hbr⟩ := fullR_bt Kl (c / P0) i hf
  replace hb1 : 1 ≤ b := hb1
  replace htb : tgt Kl b = i := htb
  replace hbr : b ≤ c / P0 := hbr
  have hal : aliveB Kl b (c / P0) = true := (alive_iff Kl b _).2 ⟨by rw [htb]; exact hf, by rw [htb]⟩
  have hIb : IsI P A n M fu Tl Sim κ mU mν mG ω b := (H.sl b).2 ⟨hb1, hal, fun h => by omega⟩
  obtain ⟨I, L', h, Q, hs⟩ := hIb
  have hbk : b ≤ k := hbr.trans hck
  intro ω' hω'
  rw [stepF_lk P A n M fu Tl Sim κ mU mν mG k O b hbk ω I L' h Q hs, PMF.support_pure,
    Set.mem_singleton_iff] at hω'
  subst hω'
  set ka := ω.r.rq 1 with hka
  have hlev : ∀ Z, IsI P A n M fu Tl Sim κ mU mν mG ω Z → tgt Kl Z = i → Z = b := fun Z hZ he =>
    alive_uniq ((H.sl Z).1 hZ).2.1 hal (by rw [he, htb])
  have hNf : ω.r.fnd = false → lkV ω.r.V ka = none ∧ (∀ Z, b < Z → ∀ v, ¬ Has (WPI P A n M fu Tl Sim κ mU mν mG) ω Z ka v) ∧
      ∀ v, ¬ Wait P A n M fu Tl Sim κ mU mν mG ω ka v := by
    intro hfd
    obtain ⟨h1, h2, h3, -⟩ := H.nf hfd
    refine ⟨h1, fun Z hZ v hv => h2 Z ?_ v hv, h3⟩
    have hZa := ((H.sl Z).1 (has_isI P A n M fu Tl Sim κ mU mν mG ω Z ka v hv)).2.1
    have := alive_lvl Kl hal hZa hZ
    omega
  have hS : ω.r.fnd = false → some ka ∈ ω.gl b → (∃ e, lkV ω.r.V ka = some e) ∨
      (∃ Z, b < Z ∧ Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω Z ka) ∨ ∃ v, Wait P A n M fu Tl Sim κ mU mν mG ω ka v := by
    intro hfd hg
    obtain ⟨-, -, -, -, -, h6⟩ := H.nf hfd
    exact Or.inr (Or.inl (h6 b ⟨I, L', h, Q, hs⟩ (by omega) hg))
  obtain ⟨hN1, hF1, hrep, hHk, hgl, hslb, hQb⟩ := lk_step' P A n M fu Tl Sim κ mU mν mG b ω I L' h Q hs (Dw (memOf A ω.r.h))
    (H.sem.dk b) hS (fun v hv hg => H.sem.vU b ka v hv hg) hNf H.fd (fun Z Z' h1 h2 => H.sem.uUU Z Z' ka h1 h2)
    (H.sem.rp b ⟨I, L', h, Q, hs⟩) (H.sem.qg b I L' h Q hs)
  have hsem := sem_lk P A n M fu Tl Sim κ mU mν mG (Dw (memOf A ω.r.h)) (fun k => k = ω.r.rq 1 ∨ c + 1 = T) b ω I L' h Q hs (Or.inl rfl)
    ⟨(c, ka.val), H.lg2, by rw [hp0]; exact mul_le_of_alive hal, rfl⟩ hrep hQb H.sem
  set ω' := lkI (WPI P A n M fu Tl Sim κ mU mν mG) b ω I L' h Q with hω'
  have esl : ∀ Z, Z ≠ b → ω'.sl Z = ω.sl Z := fun Z hZ => Function.update_of_ne hZ _ _
  have egl : ∀ Z, Z ≠ b → ω'.gl Z = ω.gl Z := fun Z hZ => Function.update_of_ne hZ _ _
  have eglX : ω'.gl b = ω.gl b ++ [WOL.qry b ω.r] := Function.update_self _ _ _
  have eHas : ∀ Z k v, Has (WPI P A n M fu Tl Sim κ mU mν mG) ω' Z k v ↔ Has (WPI P A n M fu Tl Sim κ mU mν mG) ω Z k v := by
    intro Z k v
    by_cases hZ : Z = b
    · subst hZ; simp only [Has, hslb, hs, inpOf]
    · simp only [Has, esl Z hZ]
  have eIsI : ∀ Z, IsI P A n M fu Tl Sim κ mU mν mG ω' Z ↔ IsI P A n M fu Tl Sim κ mU mν mG ω Z := by
    intro Z
    by_cases hZ : Z = b
    · subst hZ; simp only [IsI, hslb, hs]; exact ⟨fun _ => ⟨_, _, _, _, rfl⟩, fun _ => ⟨_, _, _, _, rfl⟩⟩
    · simp only [IsI, esl Z hZ]
  have glsub : ∀ Z k, some k ∈ ω.gl Z → some k ∈ ω'.gl Z := by
    intro Z k hk
    by_cases hZ : Z = b
    · subst hZ; rw [eglX]; exact List.mem_append_left _ hk
    · rw [egl Z hZ]; exact hk
  have eUnv : ∀ Z k, Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω' Z k → Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω Z k := by
    rintro Z k ⟨⟨v, hh⟩, hn⟩
    exact ⟨⟨v, (eHas Z k v).1 hh⟩, fun hm => hn (glsub Z k hm)⟩
  have eUnv' : ∀ Z k, Z ≠ b → Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω Z k → Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω' Z k := by
    rintro Z k hZ ⟨⟨v, hh⟩, hn⟩
    exact ⟨⟨v, (eHas Z k v).2 hh⟩, by rw [egl Z hZ]; exact hn⟩
  have eWK : WK P A n M fu Tl Sim κ mU mν mG Kl P0 c ω' = WK P A n M fu Tl Sim κ mU mν mG Kl P0 c ω := Finset.ext fun k => by rw [mem_WK, mem_WK]; rfl
  have eKO : ∀ X, keysOf P A n M fu Tl Sim κ mU mν mG ω' X = keysOf P A n M fu Tl Sim κ mU mν mG ω X := fun X =>
    Finset.ext fun k => by rw [mem_keysOf, mem_keysOf]; exact exists_congr fun v => eHas X k v
  have erf : ω'.r.fnd = (ω.r.fnd || (idealAnswer (rsA (n b) I) (gq (WPI P A n M fu Tl Sim κ mU mν mG) b ω)).isSome) := rfl
  have ern : ω'.r.an = if ω.r.fnd then ω.r.an else (idealAnswer (rsA (n b) I) (gq (WPI P A n M fu Tl Sim κ mU mν mG) b ω)).getD ω.r.an := rfl
  have hLs := H.core.pub.sl b I L' h Q hs
  refine
    { core := ⟨⟨H.core.pub.rL, H.core.pub.ip, ?_, H.core.pub.pd, H.core.pub.ht, ?_, ?_⟩, H.core.hl, H.core.ih,
        H.core.fl, H.core.dd⟩
      rc := H.rc
      rq := H.rq
      sem := hsem
      ts := ts_frame P A n M fu Tl Sim κ mU mν mG ω ω' rfl rfl H.ts
      sl := fun X => (eIsI X).trans (H.sl X)
      ot := H.ot
      vr := H.vr
      vl := H.vl
      kN := fun X k v hh => H.kN X k v ((eHas X k v).1 hh)
      wN := H.wN
      kaN := H.kaN
      lg1 := H.lg1
      lg2 := H.lg2
      f5 := ?_
      cap := fun X hX ht => by rw [eKO]; exact H.cap X ((eIsI X).1 hX) ht
      wk := by rw [eWK]; exact H.wk
      wl := H.wl
      nf := ?_
      fd := fun hfd => hF1 hfd }
  · show ω.r.tr ++ (ldTr (P.csb (P.lvl b)) 990 ++ (relT (P.cbase (P.lvl b)) (L'.getD (h.length + 1) []) ++
      svTr (P.csb (P.lvl b)) 990)) = a.2.tr ++ (ldTr (P.csb (P.lvl b)) 990 ++
      (relT (P.cbase (P.lvl b)) ((a.1 b).getD (a.2.cnt b + 1) []) ++ svTr (P.csb (P.lvl b)) 990))
    rw [H.core.pub.tr, hLs.1, hLs.2]
  · intro X I' L'' h' Q' hX
    by_cases hXb : X = b
    · subst hXb
      rw [hslb] at hX
      cases hX
      refine ⟨hLs.1, ?_⟩
      show (h ++ _).length = Function.update a.2.cnt b (a.2.cnt b + 1) b
      rw [Function.update_self, List.length_append, hLs.2]; rfl
    · rw [esl X hXb] at hX
      obtain ⟨e1, e2⟩ := H.core.pub.sl X I' L'' h' Q' hX
      exact ⟨e1, by rw [e2]; exact (Function.update_of_ne hXb _ _).symm⟩
  · intro X
    by_cases hXb : X = b
    · subst hXb; exact Or.inr ⟨_, _, _, _, hslb⟩
    · rw [esl X hXb]
      rcases H.core.pub.se X with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ((eIsI X).2 h1)
  · intro X k v hH hq
    have hH0 := (eHas X k v).1 hH
    rcases H.f5 X k v hH0 hq with hg | ⟨hi, hk⟩
    · exact Or.inl (glsub X k hg)
    · by_cases hXb : X = b
      · subst hXb hk; exact Or.inl (hHk ⟨v, hH⟩)
      · have : tgt Kl X ≠ i := fun he => hXb (hlev X (has_isI P A n M fu Tl Sim κ mU mν mG ω X k v hH0) he)
        exact Or.inr ⟨by omega, hk⟩
  · intro hf'
    rw [erf, Bool.or_eq_false_iff] at hf'
    obtain ⟨hfd, hz⟩ := hf'
    obtain ⟨hV', hZ', hW'⟩ := hN1 (by rw [erf, hfd, hz]; rfl)
    obtain ⟨-, hZ, -, han, hD, hYc⟩ := H.nf hfd
    have nob : ∀ v, ¬ Has (WPI P A n M fu Tl Sim κ mU mν mG) ω b ka v := fun v hv => hZ' b le_rfl v ((eHas b ka v).2 hv)
    refine ⟨hV', fun Z hZt v hv => ?_, hW', ?_, ?_, ?_⟩
    · by_cases hZb : Z = b
      · subst hZb; exact hZ' _ le_rfl v hv
      · have hv0 := (eHas Z ka v).1 hv
        have : tgt Kl Z ≠ i := fun he => hZb (hlev Z (has_isI P A n M fu Tl Sim κ mU mν mG ω Z ka v hv0) he)
        exact hZ Z (by omega) v hv0
    · rw [ern, hfd]
      cases hzz : idealAnswer (rsA (n b) I) (gq (WPI P A n M fu Tl Sim κ mU mν mG) b ω) with
      | none => exact han
      | some x => rw [hzz] at hz; cases hz
    · rcases hD with hD | ⟨Z, hu⟩
      · exact Or.inl hD
      · have hZb : Z ≠ b := by rintro rfl; exact nob _ hu.1.choose_spec
        exact Or.inr ⟨Z, eUnv' Z ka hZb hu⟩
    · intro Y hY hi hg
      have hYb : Y ≠ b := by rintro rfl; omega
      rw [egl Y hYb] at hg
      obtain ⟨Z, hYZ, hu⟩ := hYc Y ((eIsI Y).1 hY) (by omega) hg
      have hZb : Z ≠ b := by rintro rfl; exact nob _ hu.1.choose_spec
      exact ⟨Z, hYZ, eUnv' Z ka hZb hu⟩
theorem tgE_len {m : ℕ} (t : ℕ) (S : Fin m → Elem w) : (tgE t S).length ≤ m := by
  unfold tgE
  exact (List.length_filterMap_le _ _).trans (by simp)
theorem noext_step (c i : ℕ) (hf : fullR Kl (c / P0) i = true) (hD : ¬ Dd Kl P0 T c (bt Kl (c / P0) i))
    (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) (a : (ℕ → List Trace) × PS)
    (H : LpR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c (i + 1) i ω a) : LpR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c (i + 1) (i + 1) ω a := by
  obtain ⟨-, htb, -⟩ := fullR_bt Kl (c / P0) i hf
  have hal : aliveB Kl (bt Kl (c / P0) i) (c / P0) = true :=
    (alive_iff Kl _ _).2 ⟨by rw [htb]; exact hf, by rw [htb]⟩
  have nE : ¬ ExS Kl P0 c i := fun h => hD (Or.inr h.2)
  refine { H with sl := ?_, ot := ?_, wk := ?_, wl := ?_ }
  · intro X
    rw [H.sl X]
    constructor
    · rintro ⟨h1, h2, h3⟩; refine ⟨h1, h2, fun ⟨h4, h5⟩ => ?_⟩
      by_cases hXi : tgt Kl X = i
      · have := alive_uniq h2 hal (by rw [hXi, htb]); subst this; exact hD h5
      · exact h3 ⟨by omega, h5⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun ⟨h4, h5⟩ => h3 ⟨by omega, h5⟩⟩
  · intro Y j k v h1
    obtain ⟨a1, a2, a3, a4, a5⟩ := H.ot Y j k v h1
    exact ⟨a1, a2, by omega, a4, a5⟩
  · rw [sumE_of_not _ _ _ _ _ _ nE]; exact H.wk
  · rw [sumE_of_not _ _ _ _ _ _ nE]; exact H.wl
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem ext_stepR (hN : N + 1 < 2 ^ w)
    (hsrcs : ∀ c b, aliveB Kl b (c / P0) = true → (b ∈ P.srcs c ↔ aliveB Kl b ((c + 1) / P0) = false))
    (k : ℕ) (O : Oracle w) (c i : ℕ) (hck : c / P0 ≤ k)
    (hf : fullR Kl (c / P0) i = true) (hD : Dd Kl P0 T c (bt Kl (c / P0) i))
    (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) (a : (ℕ → List Trace) × PS) (H : LpR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c (i + 1) i ω a) :
    ∀ ω' ∈ (stepF (WPI P A n M fu Tl Sim κ mU mν mG) k O (.ext (bt Kl (c / P0) i)) ω).support,
      LpR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c (i + 1) (i + 1) ω' (a.1, psStep P L Tl a.1 (.ext (bt Kl (c / P0) i)) a.2) := by
  set b := bt Kl (c / P0) i with hbdef
  obtain ⟨hb1, htb, hbr⟩ := fullR_bt Kl (c / P0) i hf
  replace hb1 : 1 ≤ b := hb1
  replace htb : tgt Kl b = i := htb
  replace hbr : b ≤ c / P0 := hbr
  have hal : aliveB Kl b (c / P0) = true := (alive_iff Kl b _).2 ⟨by rw [htb]; exact hf, by rw [htb]⟩
  have hIb : IsI P A n M fu Tl Sim κ mU mν mG ω b := (H.sl b).2 ⟨hb1, hal, fun h => by omega⟩
  obtain ⟨I, L', h, Q, hs⟩ := hIb
  have hIb : IsI P A n M fu Tl Sim κ mU mν mG ω b := ⟨I, L', h, Q, hs⟩
  have hbk : b ≤ k := hbr.trans hck
  have hsb : b ∈ P.srcs ω.r.c ↔ aliveB Kl b ((c + 1) / P0) = false := by rw [H.rc]; exact hsrcs c b hal
  intro ω' hω
  have hF5 : ∀ k' v, Has (WPI P A n M fu Tl Sim κ mU mν mG) ω b k' v → (∃ q ∈ ω.r.lg, b * P.p0 ≤ q.1 ∧ q.2 = k'.val) → some k' ∈ ω.gl b :=
    fun k' v hH hq => (H.f5 b k' v hH hq).resolve_right (by omega)
  have hreal : ∀ k' v, Has (WPI P A n M fu Tl Sim κ mU mν mG) ω b k' v → k'.val < 2 ^ w - 1 := fun k' v hH => by
    have := H.kN b k' v hH; omega
  have hoX : ∀ j, ω.out b j = none := by
    intro j
    cases hj : ω.out b j with
    | none => rfl
    | some kv => obtain ⟨-, -, h3, -⟩ := H.ot b j kv.1 kv.2 hj; omega
  have hob : ∀ j kv, ω'.out b j = some kv → j < n b := by
    obtain ⟨f, σ₁, σ₂, σ, rfl⟩ := supp_ext P A n M fu Tl Sim κ mU mν mG k O b hbk ω I L' h Q hs ω' hω
    intro j kv hj
    have e : (finW (WPI P A n M fu Tl Sim κ mU mν mG) b ω (L'.getD 0 [], placeArr (rsA (n b) I) f.1 ∘ ⇑σ₁, placeArr (rsA (n b) I) f.2 ∘ ⇑σ₂, h,
        tableOf (rsA (n b) I) f Q ∘ ⇑σ, L'.getD (Tl b + 1) [])).out b = extA (tableOf (rsA (n b) I) f Q ∘ ⇑σ) :=
      Function.update_self _ _ _
    rw [e] at hj
    unfold extA at hj
    split_ifs at hj with hjn
    exact hjn
  obtain ⟨hfl, hdd, eslX, esl, egl, -, eout, er, hW1, -, hWT, hWN, hOX⟩ := ext_step P A n M fu Tl Sim κ mU mν mG k O b hbk ω I L' h Q hs (H.sem.dk b)
    (H.sem.rp b hIb) (H.sem.qg b I L' h Q hs) hF5 (fun k' hg => H.sem.f6 b k' hIb hg) hreal ω' hω
  have hcov : b ∈ P.srcs ω.r.c ∨ ∀ k', k' = ω.r.rq 1 ∨ c + 1 = T := by
    by_cases hdead : aliveB Kl b ((c + 1) / P0) = false
    · exact Or.inl (hsb.2 hdead)
    · exact Or.inr fun _ => Or.inr (hD.resolve_right hdead)
  have hsem := sem_ext P A n M fu Tl Sim κ mU mν mG _ _ k O b hbk ω I L' h Q hs hF5 hreal hoX _ (fun _ h => h) hcov H.sem ω' hω
  have hts := ts_ext P A n M fu Tl Sim κ mU mν mG _ _ k O b hbk ω I L' h Q hs hoX H.sem H.ts ω' hω
  have hwl : ω'.r.wt.length ≤ ω.r.wt.length + (m₁ + m₂) := by
    obtain ⟨f, σ₁, σ₂, σ, rfl⟩ := supp_ext P A n M fu Tl Sim κ mU mν mG k O b hbk ω I L' h Q hs ω' hω
    have e : (finW (WPI P A n M fu Tl Sim κ mU mν mG) b ω (L'.getD 0 [], placeArr (rsA (n b) I) f.1 ∘ ⇑σ₁, placeArr (rsA (n b) I) f.2 ∘ ⇑σ₂, h,
        tableOf (rsA (n b) I) f Q ∘ ⇑σ, L'.getD (Tl b + 1) [])).r.wt = ω.r.wt ++ (if b ∈ P.srcs ω.r.c then freshSt P b ω.r
        (placeArr (rsA (n b) I) f.1 ∘ ⇑σ₁) (placeArr (rsA (n b) I) f.2 ∘ ⇑σ₂) else []) := rfl
    rw [e, List.length_append]
    split_ifs
    swap; · simp
    have h1 : (lvE (P.lvl b) (placeArr (rsA (n b) I) f.1 ∘ ⇑σ₁)
      (placeArr (rsA (n b) I) f.2 ∘ ⇑σ₂)).length ≤ m₁ + m₂ := by
        unfold lvE; rw [List.length_append]; exact Nat.add_le_add (tgE_len _ _) (tgE_len _ _)
    have h2 := List.length_filter_le (fun e => !staleW P b ω.r e) (lvE (P.lvl b) (placeArr (rsA (n b) I) f.1 ∘ ⇑σ₁)
      (placeArr (rsA (n b) I) f.2 ∘ ⇑σ₂))
    unfold freshSt; omega
  have eh : ω'.r.h = ω.r.h := by rw [er]
  have erq : ω'.r.rq = ω.r.rq := by rw [er]
  have eV : ω'.r.V = ω.r.V := by rw [er]
  have elg : ω'.r.lg = ω.r.lg := by rw [er]
  have efnd : ω'.r.fnd = ω.r.fnd := by rw [er]
  have ean : ω'.r.an = ω.r.an := by rw [er]
  have eHas : ∀ Z k' v, Has (WPI P A n M fu Tl Sim κ mU mν mG) ω' Z k' v ↔ (Z ≠ b ∧ Has (WPI P A n M fu Tl Sim κ mU mν mG) ω Z k' v) := by
    intro Z k' v
    by_cases hZ : Z = b
    · subst hZ; simp only [Has, eslX, inpOf]; simp
    · simp only [Has, esl Z hZ, ne_eq, hZ, not_false_eq_true, true_and]
  have eIsI : ∀ Z, IsI P A n M fu Tl Sim κ mU mν mG ω' Z ↔ (Z ≠ b ∧ IsI P A n M fu Tl Sim κ mU mν mG ω Z) := by
    intro Z
    by_cases hZ : Z = b
    · subst hZ; simp only [IsI, eslX]; simp
    · simp only [IsI, esl Z hZ, ne_eq, hZ, not_false_eq_true, true_and]
  have eUnv : ∀ Z k', Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω' Z k' ↔ (Z ≠ b ∧ Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω Z k') := by
    intro Z k'
    simp only [Unv, eHas, egl]
    constructor
    · rintro ⟨⟨v, hZ, hv⟩, hg⟩; exact ⟨hZ, ⟨v, hv⟩, hg⟩
    · rintro ⟨hZ, ⟨v, hv⟩, hg⟩; exact ⟨⟨v, hZ, hv⟩, hg⟩
  have hLs := H.core.pub.sl b I L' h Q hs
  have hWK0 : ∀ k' v, WaitS P A n M fu Tl Sim κ mU mν mG Kl P0 c ω' k' v →
      WaitS P A n M fu Tl Sim κ mU mν mG Kl P0 c ω k' v ∨
        (aliveB Kl b ((c + 1) / P0) = false ∧ ∃ v', Has (WPI P A n M fu Tl Sim κ mU mν mG) ω b k' v') := by
    rintro k' v (⟨Y, j, h1, hY⟩ | ⟨e, he, hre, hk, hv⟩)
    · by_cases hYb : Y = b
      · subst hYb; exact Or.inr ⟨hY, v, hOX j k' v h1⟩
      · exact Or.inl (Or.inl ⟨Y, j, by rw [← eout Y hYb]; exact h1, hY⟩)
    · by_cases hdead : aliveB Kl b ((c + 1) / P0) = false
      · rcases hWT e he with he' | ⟨k'', v'', hH, -, he'⟩
        · exact Or.inl (Or.inr ⟨e, he', hre, hk, hv⟩)
        · refine Or.inr ⟨hdead, v'', ?_⟩
          have : e 0 = k'' := by rcases he' with rfl | rfl <;> rfl
          rw [← hk, this]; exact hH
      · rw [hWN (fun hm => hdead (hsb.1 hm))] at he
        exact Or.inl (Or.inr ⟨e, he, hre, hk, hv⟩)
  have hWK : WK P A n M fu Tl Sim κ mU mν mG Kl P0 c ω' ⊆ WK P A n M fu Tl Sim κ mU mν mG Kl P0 c ω ∪
      (if aliveB Kl b ((c + 1) / P0) = false then keysOf P A n M fu Tl Sim κ mU mν mG ω b else ∅) := by
    intro k' hk
    obtain ⟨v, hv⟩ := (mem_WK P A n M fu Tl Sim κ mU mν mG Kl P0 c _ k').1 hk
    rcases hWK0 k' v hv with h1 | ⟨hdead, v', h1⟩
    · exact Finset.mem_union_left _ ((mem_WK P A n M fu Tl Sim κ mU mν mG Kl P0 c _ k').2 ⟨v, h1⟩)
    · rw [if_pos hdead]
      exact Finset.mem_union_right _ ((mem_keysOf P A n M fu Tl Sim κ mU mν mG _ _ k').2 ⟨v', h1⟩)
  have hcapb : (keysOf P A n M fu Tl Sim κ mU mν mG ω b).card ≤ capL Kl P0 N i := by
    unfold capL
    split_ifs with hi
    · have := H.cap b hIb (by rw [htb]; exact hi); rwa [htb] at this
    · exact card_lt_N _ fun k' hk => by
        obtain ⟨v, hv⟩ := (mem_keysOf P A n M fu Tl Sim κ mU mν mG _ _ k').1 hk; exact H.kN b k' v hv
  have noKa : ∀ v, ¬ Has (WPI P A n M fu Tl Sim κ mU mν mG) ω b (ω.r.rq 1) v → ¬ Wait P A n M fu Tl Sim κ mU mν mG ω (ω.r.rq 1) v → ¬ Wait P A n M fu Tl Sim κ mU mν mG ω' (ω'.r.rq 1) v := by
    intro v h1 h2 hw
    rw [erq] at hw
    rcases hW1 _ v hw with hw | ⟨hw, -⟩
    · exact h2 hw
    · exact h1 hw
  refine
    { core := ⟨⟨by rw [er]; exact H.core.pub.rL, by rw [er]; exact H.core.pub.ip, by rw [er]; exact H.core.pub.tr,
        ?_, by rw [er]; exact H.core.pub.ht, ?_, ?_⟩, by rw [eh]; exact H.core.hl, by rw [eh]; exact H.core.ih,
        by rw [hfl]; exact H.core.fl, by rw [hdd]; exact H.core.dd⟩
      rc := by rw [er]; exact H.rc
      rq := by rw [erq, eh]; exact H.rq
      sem := by rw [eh, erq]; exact hsem
      ts := hts
      sl := ?_
      ot := ?_
      vr := by rw [eV]; exact H.vr
      vl := by rw [eV]; exact H.vl
      kN := fun X k' v hh => H.kN X k' v ((eHas X k' v).1 hh).2
      wN := fun k' v hw => by
        rcases hW1 k' v hw with h1 | ⟨h1, -⟩
        · exact H.wN k' v h1
        · exact H.kN b k' v h1
      kaN := by rw [erq]; exact H.kaN
      lg1 := by rw [elg]; exact H.lg1
      lg2 := by rw [elg, erq]; exact H.lg2
      f5 := ?_
      cap := ?_
      wk := ?_
      wl := ?_
      nf := ?_
      fd := ?_ }
  · rw [er]
    show Function.update ω.r.pend b (L'.getD (Tl b + 1) []) = Function.update a.2.pend b ((a.1 b).getD (Tl b + 1) [])
    rw [H.core.pub.pd, hLs.1]
  · intro X I' L'' h' Q' hX
    by_cases hXb : X = b
    · subst hXb; rw [eslX] at hX; cases hX
    · rw [esl X hXb] at hX; exact H.core.pub.sl X I' L'' h' Q' hX
  · intro X
    by_cases hXb : X = b
    · subst hXb; exact Or.inl eslX
    · rw [esl X hXb]
      rcases H.core.pub.se X with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ((eIsI X).2 ⟨hXb, h1⟩)
  · intro X
    rw [eIsI X, H.sl X]
    constructor
    · rintro ⟨hXb, h1, h2, h3⟩
      refine ⟨h1, h2, fun ⟨h4, h5⟩ => ?_⟩
      have : tgt Kl X ≠ i := fun he => hXb (alive_uniq h2 hal (by rw [he, htb]))
      exact h3 ⟨by omega, h5⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun hXb => ?_, h1, h2, fun ⟨h4, h5⟩ => h3 ⟨by omega, h5⟩⟩
      subst hXb; exact h3 ⟨by omega, hD⟩
  · intro Y j k' v h1
    by_cases hYb : Y = b
    · subst hYb; exact ⟨hb1, hal, by omega, hD, hob j _ h1⟩
    · rw [eout Y hYb] at h1
      obtain ⟨a1, a2, a3, a4, a5⟩ := H.ot Y j k' v h1
      exact ⟨a1, a2, by omega, a4, a5⟩
  · intro X k' v hH hq
    rw [elg] at hq; rw [egl, erq]
    exact H.f5 X k' v ((eHas X k' v).1 hH).2 hq
  · intro X hX ht
    obtain ⟨hXb, hX⟩ := (eIsI X).1 hX
    have : keysOf P A n M fu Tl Sim κ mU mν mG ω' X = keysOf P A n M fu Tl Sim κ mU mν mG ω X := Finset.ext fun k' => by
      rw [mem_keysOf, mem_keysOf]
      exact exists_congr fun v => by rw [eHas]; exact ⟨fun h => h.2, fun h => ⟨hXb, h⟩⟩
    rw [this]; exact H.cap X hX ht
  · refine (Finset.card_le_card hWK).trans ((Finset.card_union_le _ _).trans ?_)
    by_cases hdead : aliveB Kl b ((c + 1) / P0) = false
    · rw [if_pos hdead, sumE_of_ex _ _ _ _ _ _ ⟨hf, hdead⟩]; exact Nat.add_le_add H.wk hcapb
    · rw [if_neg hdead, sumE_of_not _ _ _ _ _ _ (fun h' => hdead h'.2)]; simpa using H.wk
  · by_cases hdead : aliveB Kl b ((c + 1) / P0) = false
    · rw [sumE_of_ex _ _ _ _ _ _ ⟨hf, hdead⟩]; exact hwl.trans (Nat.add_le_add_right H.wl _)
    · rw [sumE_of_not _ _ _ _ _ _ (fun h' => hdead h'.2), hWN (fun hm => hdead (hsb.1 hm))]; exact H.wl
  · intro hfd
    rw [efnd] at hfd
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H.nf hfd
    have nob : ∀ v, ¬ Has (WPI P A n M fu Tl Sim κ mU mν mG) ω b (ω.r.rq 1) v := fun v => h2 b (by omega) v
    refine ⟨by rw [eV, erq]; exact h1, fun Z hZ v hv => h2 Z hZ v (by rw [erq] at hv; exact ((eHas Z _ v).1 hv).2),
      fun v => noKa v (nob v) (h3 v), by rw [ean]; exact h4, ?_, ?_⟩
    · rw [eh, erq]
      rcases h5 with h5 | ⟨Z, hu⟩
      · exact Or.inl h5
      · have hZb : Z ≠ b := by rintro rfl; exact nob _ hu.1.choose_spec
        exact Or.inr ⟨Z, (eUnv Z _).2 ⟨hZb, hu⟩⟩
    · intro Y hY hi hg
      rw [erq] at hg ⊢
      rw [egl] at hg
      obtain ⟨hYb, hY⟩ := (eIsI Y).1 hY
      obtain ⟨Z, hYZ, hu⟩ := h6 Y hY hi hg
      have hZb : Z ≠ b := by rintro rfl; exact nob _ hu.1.choose_spec
      exact ⟨Z, hYZ, (eUnv Z _).2 ⟨hZb, hu⟩⟩
  · intro hfd
    rw [efnd] at hfd
    obtain ⟨h1, h2, h3⟩ := H.fd hfd
    refine ⟨by rw [ean, eh, erq]; exact h1, fun Z hu => ?_, fun v hw => ?_⟩
    · rw [erq] at hu; exact h2 Z ((eUnv Z _).1 hu).2
    · rw [erq] at hw
      rcases hW1 _ v hw with hw | ⟨hw, hg⟩
      · exact h3 v hw
      · exact h2 b ⟨⟨v, hw⟩, hg⟩
end rel
end Headline.WIStep
end
section
set_option autoImplicit false
namespace Headline.WIReb
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.WOram Headline.WSched Headline.WOL Headline.WIPub Headline.WIInv Headline.WIRun Headline.WIStep Headline.Access Headline.DView Headline.CCall Headline.HSched CombX.Call Headline.Lazy Headline.Dict
theorem mod_succ_of {P0 c : ℕ} (hP : 0 < P0) (hd : due P0 (c + 1) = false) : (c + 1) % P0 = c % P0 + 1 := by
  have h1 := Nat.mod_add_div (c + 1) P0
  have h2 := Nat.mod_add_div c P0
  have h3 := div_acc hP hd
  rw [h3] at h1
  omega
theorem mod_succ_due {P0 c : ℕ} (hP : 0 < P0) (hd : due P0 (c + 1) = true) : c % P0 + 1 = P0 := by
  simp only [due, decide_eq_true_eq] at hd
  have h1 := Nat.mod_add_div (c + 1) P0
  have h2 := Nat.mod_add_div c P0
  have h4 := div_pred hP (show due P0 (c + 1) = true by simp [due, hd])
  simp only [Nat.add_sub_cancel] at h4
  rw [← h4, hd.2, Nat.mul_add, Nat.mul_one] at h1
  have := Nat.mod_lt c hP
  omega
section rel
variable {w K m₁ m₂ N : ℕ} (P : Pub w) (A : OblivRAM.Adversary w N)
  (n : ℕ → ℕ) (M : ℕ → Machine w K) (fu Tl : ℕ → ℕ) (Sim : ℕ → ℕ → PMF (List Trace))
  (κ : (i : ℕ) → StashKernel w (n i) m₁ m₂) (mU : ℕ → Type) (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WR w → (ℕ → ℕ → Elem w) → mU i → Fin (n i) → Elem w)
  (Kl P0 T : ℕ) (L : List Trace)
structure PreR (c : ℕ) (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) (a : (ℕ → List Trace) × PS) : Prop where
  core : Core P A n M fu Tl Sim κ mU mν mG L c ω a
  rc : ω.r.c = c + 1
  rq : ω.r.rq = (A ω.r.h).encode
  an : ω.r.an = Dw (memOf A ω.r.h) (ω.r.rq 1)
  sem : Sem P A n M fu Tl Sim κ mU mν mG (Function.update (Dw (memOf A ω.r.h)) (ω.r.rq 1) (neW ω.r 2)) (fun _ => c + 1 = T) ω
  ts : TS P A n M fu Tl Sim κ mU mν mG ω
  sl : ∀ X, IsI P A n M fu Tl Sim κ mU mν mG ω X ↔ 1 ≤ X ∧ aliveB Kl X (c / P0) = true ∧ ¬ Dd Kl P0 T c X
  ot : ∀ Y j k v, ω.out Y j = some (k, v) → 1 ≤ Y ∧ aliveB Kl Y (c / P0) = true ∧ Dd Kl P0 T c Y ∧ j < n Y
  vr : ∀ e ∈ ω.r.V, realE e = true ∧ (e 0).val < N
  vl : ω.r.V.length = c % P0 + 1
  kN : ∀ X k v, Has (WPI P A n M fu Tl Sim κ mU mν mG) ω X k v → k.val < N
  wN : ∀ k v, Wait P A n M fu Tl Sim κ mU mν mG ω k v → k.val < N
  lg1 : ∀ q ∈ ω.r.lg, q.1 ≤ c ∧ q.2 < N
  f5 : ∀ X k v, Has (WPI P A n M fu Tl Sim κ mU mν mG) ω X k v → (∃ q ∈ ω.r.lg, X * P.p0 ≤ q.1 ∧ q.2 = k.val) → some k ∈ ω.gl X
  cap : ∀ X, IsI P A n M fu Tl Sim κ mU mν mG ω X → tgt Kl X + 1 < Kl → (keysOf P A n M fu Tl Sim κ mU mν mG ω X).card ≤ P0 * 2 ^ tgt Kl X
  wk : (WK P A n M fu Tl Sim κ mU mν mG Kl P0 c ω).card ≤ sumE Kl P0 T c Kl (capL Kl P0 N)
  wl : ω.r.wt.length ≤ sumE Kl P0 T c Kl (fun _ => m₁ + m₂)
def QR (c : ℕ) (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) (a : (ℕ → List Trace) × PS) : Prop :=
  (due P0 (c + 1) = true → PreR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c ω a) ∧ (due P0 (c + 1) = false → BR P A n M fu Tl Sim κ mU mν mG Kl P0 T L (c + 1) ω a)
theorem neW_real (hN : N + 1 < 2 ^ w) (r : WR w) (h : (r.rq 1).val < N) :
    realE (neW r) = true ∧ (neW r 0).val < N := by
  refine ⟨decide_eq_true (show (neW r 0).val < 2 ^ w - 1 from ?_), h⟩
  show (r.rq 1).val < 2 ^ w - 1
  omega
theorem fr_eq (ω ω' : (WPI P A n M fu Tl Sim κ mU mν mG).St) (hsl : ω'.sl = ω.sl) (hgl : ω'.gl = ω.gl) (hout : ω'.out = ω.out)
    (hwt : ω'.r.wt = ω.r.wt) :
    (∀ X k v, Has (WPI P A n M fu Tl Sim κ mU mν mG) ω' X k v ↔ Has (WPI P A n M fu Tl Sim κ mU mν mG) ω X k v) ∧ (∀ X, IsI P A n M fu Tl Sim κ mU mν mG ω' X ↔ IsI P A n M fu Tl Sim κ mU mν mG ω X) ∧
    (∀ k v, Wait P A n M fu Tl Sim κ mU mν mG ω' k v ↔ Wait P A n M fu Tl Sim κ mU mν mG ω k v) ∧ (∀ X, keysOf P A n M fu Tl Sim κ mU mν mG ω' X = keysOf P A n M fu Tl Sim κ mU mν mG ω X) ∧
    (∀ Kl P0 c, WK P A n M fu Tl Sim κ mU mν mG Kl P0 c ω' = WK P A n M fu Tl Sim κ mU mν mG Kl P0 c ω) ∧ (∀ X k, Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω' X k ↔ Unv (WPI P A n M fu Tl Sim κ mU mν mG) ω X k) := by
  have h1 : ∀ X k v, Has (WPI P A n M fu Tl Sim κ mU mν mG) ω' X k v ↔ Has (WPI P A n M fu Tl Sim κ mU mν mG) ω X k v := fun X k v => by simp only [Has, hsl]
  have h3 : ∀ k v, Wait P A n M fu Tl Sim κ mU mν mG ω' k v ↔ Wait P A n M fu Tl Sim κ mU mν mG ω k v := fun k v => by simp only [Wait, InO, hout, hwt]
  refine ⟨h1, fun X => by simp only [IsI, hsl], h3, fun X => Finset.ext fun k => by
    rw [mem_keysOf, mem_keysOf]; exact exists_congr fun v => h1 X k v, fun Kl P0 c => Finset.ext fun k => by
    rw [mem_WK, mem_WK]; simp only [WaitS, hout, hwt], fun X k => by simp only [Unv, h1, hgl]⟩
theorem gb_step (hN : N + 1 < 2 ^ w) (hw : 1 ≤ w) (hP : 0 < P0) (hK : 0 < Kl)
    (hdue : ∀ c, P.due c = due P0 c) (k : ℕ) (O : Oracle w) (c : ℕ) (hc : c < T)
    (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) (a : (ℕ → List Trace) × PS) (H : LpR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c Kl Kl ω a) :
    ∀ ω' ∈ (stepF (WPI P A n M fu Tl Sim κ mU mν mG) k O (.env (.gb c)) ω).support,
      QR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c ω' (a.1, psStep P L Tl a.1 (.env (.gb c)) a.2) := by
  intro ω' hω'
  rw [stepF_env, PMF.support_pure, Set.mem_singleton_iff] at hω'
  have er : ω'.r = stB P c ω.r := by rw [hω']; rfl
  obtain ⟨eHas, eIsI, eWait, eKO, eWK, -⟩ := fr_eq P A n M fu Tl Sim κ mU mν mG ω ω' (by rw [hω']) (by rw [hω']) (by rw [hω'])
    (by rw [er]; exact stB_wt P c ω.r)
  have esl : ω'.sl = ω.sl := by rw [hω']
  have hN' : N < 2 ^ w := by omega
  set ka := ω.r.rq 1 with hka
  have hnoH : ω.r.fnd = false → ∀ Z v, ¬ Has (WPI P A n M fu Tl Sim κ mU mν mG) ω Z ka v := fun hf Z v =>
    (H.nf hf).2.1 Z (tgt_lt hK Z) v
  have hNf : ω.r.fnd = false → lkV ω.r.V ka = none ∧ (∀ Z v, ¬ Has (WPI P A n M fu Tl Sim κ mU mν mG) ω Z ka v) ∧ ∀ v, ¬ Wait P A n M fu Tl Sim κ mU mν mG ω ka v :=
    fun hf => ⟨(H.nf hf).1, hnoH hf, (H.nf hf).2.2.1⟩
  have han : ω.r.an = Dw (memOf A ω.r.h) ka := by
    cases hf : ω.r.fnd
    · obtain ⟨-, -, -, h4, h5, -⟩ := H.nf hf
      rcases h5 with h5 | ⟨Z, hu⟩
      · rw [h4, h5]
      · exact absurd hu.1.choose_spec (hnoH hf Z _)
    · exact (H.fd hf).1
  have hsem : Sem P A n M fu Tl Sim κ mU mν mG (Function.update (Dw (memOf A ω.r.h)) (ω.r.rq 1) (neW ω.r 2)) (fun _ => c + 1 = T) ω' := by
    rw [hω']; exact sem_commit P A n M fu Tl Sim κ mU mν mG (Dw (memOf A ω.r.h)) _ ω c _
      (fun k h hn => h.resolve_right hn) H.fd hNf H.sem
  have hrq := H.rq
  have hans : ω.r.an = memOf A ω.r.h (A ω.r.h).addr := by rw [han, ans_dw A (by omega), hka, hrq]
  have hvr : ∀ e ∈ neW ω.r :: ω.r.V, realE e = true ∧ (e 0).val < N := by
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact neW_real hN ω.r H.kaN
    · exact H.vr e he
  have hsl' : ∀ X, IsI P A n M fu Tl Sim κ mU mν mG ω X ↔ 1 ≤ X ∧ aliveB Kl X (c / P0) = true ∧ ¬ Dd Kl P0 T c X := by
    intro X; rw [H.sl X]
    exact and_congr_right fun _ => and_congr_right fun _ => not_congr ⟨fun h => h.2, fun h => ⟨tgt_lt hK X, h⟩⟩
  have hf5 : ∀ X k v, Has (WPI P A n M fu Tl Sim κ mU mν mG) ω X k v → (∃ q ∈ ω.r.lg, X * P.p0 ≤ q.1 ∧ q.2 = k.val) → some k ∈ ω.gl X :=
    fun X k v hH hq => (H.f5 X k v hH hq).resolve_right fun h => by have := tgt_lt hK X; omega
  have hts : TS P A n M fu Tl Sim κ mU mν mG ω' := ts_frame P A n M fu Tl Sim κ mU mν mG ω ω' (by rw [hω']) (by rw [er]; exact stB_wt P c ω.r) H.ts
  have egl : ω'.gl = ω.gl := by rw [hω']
  have eout : ω'.out = ω.out := by rw [hω']
  by_cases hd : due P0 (c + 1) = true
  · have est : stB P c ω.r =
        { ω.r with
          V := neW ω.r :: ω.r.V
          ip := ω.r.ip + P.nI c
          c := c + 1
          tr := ω.r.tr ++ ldTr P.sbP 990 ++ relT P.baseP (simSeg ω.r.L ω.r.ip (P.nI c)) } := by
      unfold stB; rw [hdue, if_pos hd]
    rw [est] at er
    refine ⟨fun _ => ?_, fun h => by rw [hd] at h; cases h⟩
    refine
      { core := ⟨⟨by rw [er]; exact H.core.pub.rL, ?_, ?_,
          by rw [er]; simp only [psStep, hdue, hd, if_true]; exact H.core.pub.pd,
          by rw [er]; simp only [psStep, hdue, hd, if_true]; exact H.core.pub.ht,
          by simp only [psStep, hdue, hd, if_true]; rw [esl]; exact H.core.pub.sl,
          fun X => by rw [esl, eIsI]; exact H.core.pub.se X⟩,
          by rw [er]; exact H.core.hl, by rw [er]; exact H.core.ih, by rw [hω']; exact H.core.fl,
          by rw [hω']; exact H.core.dd⟩
        rc := by rw [er]
        rq := by rw [er]; exact H.rq
        an := by rw [er]; exact han
        sem := by rw [er]; exact hsem
        ts := hts
        sl := fun X => (eIsI X).trans (hsl' X)
        ot := fun Y j k v h1 => by
          rw [eout] at h1; obtain ⟨a1, a2, -, a4, a5⟩ := H.ot Y j k v h1; exact ⟨a1, a2, a4, a5⟩
        vr := by rw [er]; exact hvr
        vl := by rw [er]; show (neW ω.r :: ω.r.V).length = _; rw [List.length_cons, H.vl]
        kN := fun X k v hh => H.kN X k v ((eHas X k v).1 hh)
        wN := fun k v hh => H.wN k v ((eWait k v).1 hh)
        lg1 := by rw [er]; exact H.lg1
        f5 := fun X k v hH hq => by
          rw [egl]; rw [er] at hq; exact hf5 X k v ((eHas X k v).1 hH) hq
        cap := fun X hX ht => by rw [eKO]; exact H.cap X ((eIsI X).1 hX) ht
        wk := by rw [eWK]; exact H.wk
        wl := by rw [er]; exact H.wl }
    · rw [er]
      show ω.r.ip + P.nI c = (psStep P L Tl a.1 (.env (.gb c)) a.2).ip
      simp only [psStep, hdue, hd, if_true]; rw [H.core.pub.ip]
    · rw [er]
      show ω.r.tr ++ ldTr P.sbP 990 ++ relT P.baseP (simSeg ω.r.L ω.r.ip (P.nI c)) =
        (psStep P L Tl a.1 (.env (.gb c)) a.2).tr
      simp only [psStep, hdue, hd, if_true]; rw [H.core.pub.tr, H.core.pub.rL, H.core.pub.ip]
  · have hd' : due P0 (c + 1) = false := by simpa using hd
    refine ⟨fun h => absurd h hd, fun _ => ?_⟩
    set t' := ω.r.tr ++ ldTr P.sbP 990 ++ relT P.baseP (simSeg ω.r.L ω.r.ip (P.nI c)) with ht'
    have est : stB P c ω.r =
        { ω.r with
          V := neW ω.r :: ω.r.V
          ip := ω.r.ip + P.nI c
          c := c + 1
          tr := []
          h := ω.r.h ++ [(ω.r.an, t')] } := by
      unfold stB; rw [hdue, if_neg hd]
    rw [est] at er
    have hdw := dw_snoc A hw hN' ω.r.h (ω.r.an, t') ω.r hrq han
    have hrr : (c + 1) / P0 = c / P0 := div_acc hP hd'
    refine ⟨⟨⟨by rw [er]; exact H.core.pub.rL, ?_, ?_,
      by rw [er]; simp only [psStep, hdue, hd', Bool.false_eq_true, if_false]; exact H.core.pub.pd, ?_,
      by simp only [psStep, hdue, hd', Bool.false_eq_true, if_false]; rw [esl]; exact H.core.pub.sl,
      fun X => by rw [esl, eIsI]; exact H.core.pub.se X⟩, ?_, ?_,
      by rw [hω']; exact H.core.fl, by rw [hω']; exact H.core.dd⟩, fun hc1 => ?_⟩
    · rw [er]
      show ω.r.ip + P.nI c = (psStep P L Tl a.1 (.env (.gb c)) a.2).ip
      simp only [psStep, hdue, hd', Bool.false_eq_true, if_false]; rw [H.core.pub.ip]
    · rw [er]
      show ([] : Trace) = (psStep P L Tl a.1 (.env (.gb c)) a.2).tr
      simp only [psStep, hdue, hd', Bool.false_eq_true, if_false]
    · rw [er]
      show (ω.r.h ++ [(ω.r.an, t')]).map Prod.snd = (psStep P L Tl a.1 (.env (.gb c)) a.2).htr
      simp only [psStep, hdue, hd', Bool.false_eq_true, if_false]
      rw [List.map_append, H.core.pub.ht, ht', H.core.pub.tr, H.core.pub.rL, H.core.pub.ip]; rfl
    · rw [er]
      show (ω.r.h ++ [(ω.r.an, t')]).length = c + 1
      rw [List.length_append, H.core.hl]; rfl
    · rw [er]
      show IdealH A (ω.r.h ++ [(ω.r.an, t')])
      exact (idealH_snoc A _ _).2 ⟨H.core.ih, hans⟩
    · have hnD : ∀ X, aliveB Kl X (c / P0) = true → ¬ Dd Kl P0 T c X := by
        rintro X hX (h | h)
        · omega
        · rw [hrr, hX] at h; cases h
      have nEx : ∀ j, ¬ ExS Kl P0 c j := fun j ⟨hf, hD⟩ => by
        obtain ⟨-, htb, -⟩ := fullR_bt Kl (c / P0) j hf
        exact hnD _ ((alive_iff Kl _ _).2 ⟨by rw [htb]; exact hf, by rw [htb]⟩) (Or.inr hD)
      have hwt0 : ω.r.wt = [] := by
        have := H.wl; rw [sumE_zero _ _ _ _ _ _ nEx] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      refine
        { rc := by rw [er]
          sem := by
            rw [er]; show Sem P A n M fu Tl Sim κ mU mν mG (Dw (memOf A (ω.r.h ++ [(ω.r.an, t')]))) _ ω'; rw [hdw]
            exact sem_mono P A n M fu Tl Sim κ mU mν mG _ _ _ (fun _ h => by omega) _ hsem
          wt0 := by rw [er]; exact hwt0
          out0 := fun Y j => by
            rw [eout]
            cases h1 : ω.out Y j with
            | none => rfl
            | some kv => obtain ⟨-, a2, -, a4, -⟩ := H.ot Y j kv.1 kv.2 h1; exact (hnD Y a2 a4).elim
          sl := fun X => by
            rw [eIsI, hsl' X, hrr]
            constructor
            · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
            · rintro ⟨h1, h2⟩; exact ⟨h1, h2, hnD X h2⟩
          vr := by rw [er]; exact hvr
          vl := by
            rw [er]; show (neW ω.r :: ω.r.V).length = _; rw [List.length_cons, H.vl, mod_succ_of hP hd']
          kN := fun X k v hh => H.kN X k v ((eHas X k v).1 hh)
          lg1 := fun q hq => by
            rw [er] at hq; exact ⟨Nat.lt_succ_of_le (H.lg1 q hq).1, (H.lg1 q hq).2⟩
          f5 := fun X k v hH hq => by
            rw [egl]; rw [er] at hq; exact hf5 X k v ((eHas X k v).1 hH) hq
          cap := fun X hX ht => by rw [eKO]; exact H.cap X ((eIsI X).1 hX) ht }
end rel
section count
variable {w : ℕ}
theorem count_le {m : ℕ} {ns : Fin m → ℕ} (d : List (Ent w)) (tabs : (t : Fin m) → Fin (ns t) → Elem w)
    (S : Finset (Word w)) (hd : (d.map key).Nodup) (hT : ∀ t, DistinctKeys (tabs t))
    (hTT : ∀ t t' (j : Fin (ns t)) (j' : Fin (ns t')) (k v v' : Word w),
      tabs t j = some (k, v) → tabs t' j' = some (k, v') → t = t')
    (hTD : ∀ t j (k v : Word w), tabs t j = some (k, v) → ∀ e ∈ d, e 0 ≠ k)
    (hdS : ∀ e ∈ d, e 0 ∈ S) (hTS : ∀ t j (k v : Word w), tabs t j = some (k, v) → k ∈ S) :
    d.length + ∑ t, (Finset.univ.filter fun j => (tabs t j).isSome).card ≤ S.card := by
  classical
  let kf : (t : Fin m) → Fin (ns t) → Word w := fun t j => ((tabs t j).getD (Word.zero w, Word.zero w)).1
  have hkf : ∀ t j, (tabs t j).isSome = true → tabs t j = some (kf t j, ((tabs t j).getD (Word.zero w, Word.zero w)).2) := by
    intro t j h
    obtain ⟨⟨k, v⟩, hkv⟩ := Option.isSome_iff_exists.1 h
    simp [kf, hkv]
  let B : Fin m → Finset (Word w) := fun t => (Finset.univ.filter fun j => (tabs t j).isSome).image (kf t)
  have hB : ∀ t, (B t).card = (Finset.univ.filter fun j => (tabs t j).isSome).card := by
    intro t
    refine Finset.card_image_of_injOn fun j hj j' hj' he => ?_
    have h1 := hkf t j (Finset.mem_filter.1 hj).2
    have h2 := hkf t j' (Finset.mem_filter.1 hj').2
    rw [he] at h1
    exact hT t j j' _ _ _ h1 h2
  have hmemB : ∀ t k, k ∈ B t → ∃ j v, tabs t j = some (k, v) := by
    intro t k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
    exact ⟨j, _, hkf t j (Finset.mem_filter.1 hj).2⟩
  let D0 : Finset (Word w) := (d.map fun e => e 0).toFinset
  have hD0 : D0.card = d.length := by
    rw [List.toFinset_card_of_nodup, List.length_map]
    refine List.Nodup.of_map Fin.val ?_
    rw [List.map_map]; exact hd
  have hdisj : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint B := by
    intro t _ t' _ htt'
    refine Finset.disjoint_left.2 fun k hk hk' => htt' ?_
    obtain ⟨j, v, h1⟩ := hmemB t k hk
    obtain ⟨j', v', h2⟩ := hmemB t' k hk'
    exact hTT t t' j j' k v v' h1 h2
  have hdisj2 : Disjoint D0 (Finset.univ.biUnion B) := by
    refine Finset.disjoint_left.2 fun k hk hk' => ?_
    obtain ⟨t, -, hkt⟩ := Finset.mem_biUnion.1 hk'
    obtain ⟨j, v, h1⟩ := hmemB t k hkt
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hk)
    exact hTD t j _ v h1 e he rfl
  have hsub : D0 ∪ Finset.univ.biUnion B ⊆ S := by
    intro k hk
    rcases Finset.mem_union.1 hk with hk | hk
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hk); exact hdS e he
    · obtain ⟨t, -, hkt⟩ := Finset.mem_biUnion.1 hk
      obtain ⟨j, v, h1⟩ := hmemB t k hkt
      exact hTS t j k v h1
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj2, Finset.card_biUnion hdisj, hD0] at this
  simpa only [hB] using this
theorem geom_P (P0 : ℕ) : ∀ t, P0 + ∑ j ∈ Finset.range t, P0 * 2 ^ j = P0 * 2 ^ t
  | 0 => by simp
  | t + 1 => by rw [Finset.sum_range_succ, ← Nat.add_assoc, geom_P P0 t, pow_succ]; ring
theorem sumE_le_range (Kl P0 T c t : ℕ) (f : ℕ → ℕ) (h : ∀ j, j < Kl → ExS Kl P0 c j → j < t) :
    sumE Kl P0 T c Kl f ≤ ∑ j ∈ Finset.range t, f j := by
  unfold sumE
  rw [← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset fun j hj => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
    exact Finset.mem_range.2 (h j (Finset.mem_range.1 h1) h2)
theorem sumE_le_const (Kl P0 T c : ℕ) (x : ℕ) : sumE Kl P0 T c Kl (fun _ => x) ≤ Kl * x := by
  unfold sumE
  calc (∑ j ∈ Finset.range Kl, if ExS Kl P0 c j then x else 0) ≤ ∑ j ∈ Finset.range Kl, (x : ℕ) :=
        Finset.sum_le_sum fun j _ => by split_ifs <;> omega
    _ = Kl * x := by simp
end count
section reb
variable {w K m₁ m₂ N : ℕ} (P : Pub w) (A : OblivRAM.Adversary w N)
  (n : ℕ → ℕ) (M : ℕ → Machine w K) (fu Tl : ℕ → ℕ) (Sim : ℕ → ℕ → PMF (List Trace))
  (κ : (i : ℕ) → StashKernel w (n i) m₁ m₂) (mU : ℕ → Type) (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WR w → (ℕ → ℕ → Elem w) → mU i → Fin (n i) → Elem w)
  (Kl P0 T : ℕ) (L : List Trace)
theorem preR_frame (c : ℕ) (ω ω' : (WPI P A n M fu Tl Sim κ mU mν mG).St) (a a' : (ℕ → List Trace) × PS) (H : PreR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c ω a)
    (hsl : ω'.sl = ω.sl) (hgl : ω'.gl = ω.gl) (hout : ω'.out = ω.out) (hfl : ω'.flag = ω.flag)
    (hdd : ω'.dead = ω.dead) (hh : ω'.r.h = ω.r.h) (hrq : ω'.r.rq = ω.r.rq) (han : ω'.r.an = ω.r.an)
    (hV : ω'.r.V = ω.r.V) (hwt : ω'.r.wt = ω.r.wt) (hlg : ω'.r.lg = ω.r.lg) (hrc : ω'.r.c = ω.r.c) (hpub : PubR P A n M fu Tl Sim κ mU mν mG L ω' a') :
    PreR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c ω' a' := by
  obtain ⟨eHas, eIsI, eWait, eKO, eWK, -⟩ := fr_eq P A n M fu Tl Sim κ mU mν mG ω ω' hsl hgl hout hwt
  have hnew : neW ω'.r = neW ω.r := by simp only [neW, hrq, han]
  refine
    { core := ⟨hpub, by rw [hh]; exact H.core.hl, by rw [hh]; exact H.core.ih, by rw [hfl]; exact H.core.fl,
        by rw [hdd]; exact H.core.dd⟩
      rc := by rw [hrc]; exact H.rc
      rq := by rw [hrq, hh]; exact H.rq
      an := by rw [han, hh, hrq]; exact H.an
      sem := by
        rw [hh, hrq, hnew]
        exact sem_frame P A n M fu Tl Sim κ mU mν mG _ _ ω ω' hV hwt hsl hgl hout (fun q hq => by rw [hlg]; exact hq) H.sem
      ts := ts_frame P A n M fu Tl Sim κ mU mν mG ω ω' hout hwt H.ts
      sl := fun X => (eIsI X).trans (H.sl X)
      ot := fun Y j k v h1 => by rw [hout] at h1; exact H.ot Y j k v h1
      vr := by rw [hV]; exact H.vr
      vl := by rw [hV]; exact H.vl
      kN := fun X k v hh' => H.kN X k v ((eHas X k v).1 hh')
      wN := fun k v hw => H.wN k v ((eWait k v).1 hw)
      lg1 := by rw [hlg]; exact H.lg1
      f5 := fun X k v hH hq => by rw [hgl]; rw [hlg] at hq; exact H.f5 X k v ((eHas X k v).1 hH) hq
      cap := fun X hX ht => by rw [eKO]; exact H.cap X ((eIsI X).1 hX) ht
      wk := by rw [eWK]; exact H.wk
      wl := by rw [hwt]; exact H.wl }
theorem gc_step (k : ℕ) (O : Oracle w) (c : ℕ) (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) (a : (ℕ → List Trace) × PS)
    (H : PreR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c ω a) :
    ∀ ω' ∈ (stepF (WPI P A n M fu Tl Sim κ mU mν mG) k O (.env (.gc c)) ω).support,
      PreR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c ω' (a.1, psStep P L Tl a.1 (.env (.gc c)) a.2) := by
  intro ω' hω'
  rw [stepF_env, PMF.support_pure, Set.mem_singleton_iff] at hω'
  refine preR_frame P A n M fu Tl Sim κ mU mν mG Kl P0 T L c ω ω' a _ H (by rw [hω']) (by rw [hω']) (by rw [hω']) (by rw [hω'])
    (by rw [hω']) (by rw [hω']; rfl) (by rw [hω']; rfl) (by rw [hω']; rfl) (by rw [hω']; rfl) (by rw [hω']; rfl)
    (by rw [hω']; rfl) (by rw [hω']; rfl) ⟨by rw [hω']; exact H.core.pub.rL, ?_, ?_, by rw [hω']; exact H.core.pub.pd,
      by rw [hω']; exact H.core.pub.ht, by rw [hω']; exact H.core.pub.sl, by rw [hω']; exact H.core.pub.se⟩
  · rw [hω']; show ω.r.ip + P.nA c = a.2.ip + P.nA c; rw [H.core.pub.ip]
  · rw [hω']
    show ω.r.tr ++ P.trA c (fun j => ω.r.L.getD (ω.r.ip + j) []) ((P.srcs c).map ω.r.pend) =
      a.2.tr ++ P.trA c (fun j => L.getD (a.2.ip + j) []) ((P.srcs c).map a.2.pend)
    rw [H.core.pub.tr, H.core.pub.rL, H.core.pub.ip, H.core.pub.pd]
def MSpec (ms : ℕ → ℕ) (sr : (q : ℕ) → Fin (ms q) → ℕ) (n0 : ℕ → ℕ) : Prop :=
  ∀ q (r : WR w) (out : ℕ → ℕ → Elem w) (u : mU q),
    (d1L r.V r.wt).length ≤ n0 q →
    (∀ t, DistinctKeys (fun j : Fin (n (sr q t)) => out (sr q t) j)) →
    (∀ t t' (j : Fin (n (sr q t))) (j' : Fin (n (sr q t'))) (k v v' : Word w),
      out (sr q t) j = some (k, v) → out (sr q t') j' = some (k, v') → t = t') →
    (∀ t (j : Fin (n (sr q t))) (k v : Word w), out (sr q t) j = some (k, v) → ∀ e ∈ d1L r.V r.wt, e 0 ≠ k) →
    (d1L r.V r.wt).length + ∑ t, (Finset.univ.filter fun j : Fin (n (sr q t)) => (out (sr q t) j).isSome).card
      ≤ n q →
    DistinctKeys (mG q r out u) ∧ ∀ k v, (∃ j, mG q r out u j = some (k, v)) ↔
      (∃ e ∈ d1L r.V r.wt, e 0 = k ∧ e 2 = v) ∨ ∃ t, ∃ j : Fin (n (sr q t)), out (sr q t) j = some (k, v)
theorem mrg_ok (hP : 0 < P0) (hK : 0 < Kl)
    (ms : ℕ → ℕ) (sr : (q : ℕ) → Fin (ms q) → ℕ) (n0 : ℕ → ℕ)
    (hM : MSpec n mU mG ms sr n0) (hinj : ∀ q, Function.Injective (sr q))
    (hsd : ∀ q t, aliveB Kl (sr q t) q = false)
    (hn1 : ∀ q, tgt Kl q + 1 < Kl → P0 * 2 ^ tgt Kl q ≤ n q)
    (hn2 : ∀ q, ¬ tgt Kl q + 1 < Kl → N ≤ n q)
    (hfit0 : ∀ q (V wt : List (Ent w)), 1 ≤ q → V.length ≤ P0 →
      wt.length ≤ (if 2 ≤ q then Kl * (m₁ + m₂) else 0) → (d1L V wt).length ≤ n0 q)
    (c : ℕ) (hd : due P0 (c + 1) = true)
    (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) (a : (ℕ → List Trace) × PS) (H : PreR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c ω a)
    (q : ℕ) (hqdef : q = (c + 1) / P0) (u : mU q) :
    DistinctKeys (mG q ω.r ω.out u) ∧
    (∀ k v, (∃ j, mG q ω.r ω.out u j = some (k, v)) ↔
      (∃ e ∈ d1L ω.r.V ω.r.wt, e 0 = k ∧ e 2 = v) ∨ ∃ t, ∃ j : Fin (n (sr q t)), ω.out (sr q t) j = some (k, v)) ∧
    ∃ S : Finset (Word w), (∀ k v, (∃ j, mG q ω.r ω.out u j = some (k, v)) → k ∈ S) ∧ (∀ k ∈ S, k.val < N) ∧
      (tgt Kl q + 1 < Kl → S.card ≤ P0 * 2 ^ tgt Kl q) := by
  obtain ⟨r, hrdef⟩ : ∃ r, r = c / P0 := ⟨_, rfl⟩
  have hq1 : q = r + 1 := by
    have := div_pred hP hd; simp only [Nat.add_sub_cancel] at this; rw [hqdef, hrdef]; omega
  have hVl : ω.r.V.length = P0 := by rw [H.vl]; exact mod_succ_due hP hd
  obtain ⟨hT1, hTT1, hTD1⟩ := mrg_hyps P A n M fu Tl Sim κ mU mν mG _ _ ω (sr q) (hinj q) H.sem H.ts
  set S : Finset (Word w) := (ω.r.V.map fun e => e 0).toFinset ∪ WK P A n M fu Tl Sim κ mU mν mG Kl P0 c ω with hS
  have hdS : ∀ e ∈ d1L ω.r.V ω.r.wt, e 0 ∈ S := by
    intro e he
    have hre := ((WIInv.mem_d1L _ _ e).1 he).1
    rcases WIInv.d1L_sub _ _ e he with hV | hw'
    · exact Finset.mem_union_left _ (List.mem_toFinset.2 (List.mem_map.2 ⟨e, hV, rfl⟩))
    · exact Finset.mem_union_right _ ((mem_WK P A n M fu Tl Sim κ mU mν mG Kl P0 c ω _).2 ⟨e 2, Or.inr ⟨e, hw', hre, rfl, rfl⟩⟩)
  have hTS : ∀ t (j : Fin (n (sr q t))) (k v : Word w), ω.out (sr q t) j = some (k, v) → k ∈ S :=
    fun t j k v h => Finset.mem_union_right _ ((mem_WK P A n M fu Tl Sim κ mU mν mG Kl P0 c ω k).2
      ⟨v, Or.inl ⟨_, _, h, by rw [← hqdef]; exact hsd q t⟩⟩)
  have hcnt := count_le (d1L ω.r.V ω.r.wt) (fun t (j : Fin (n (sr q t))) => ω.out (sr q t) j) S
    (WIMrg.d1L_keys _ _) hT1 hTT1 hTD1 hdS hTS
  have hSN' : ∀ k ∈ S, k.val < N := fun k hk => by
    rcases Finset.mem_union.1 hk with hk | hk
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hk); exact (H.vr e he).2
    · obtain ⟨v, hv⟩ := (mem_WK P A n M fu Tl Sim κ mU mν mG Kl P0 c ω k).1 hk
      exact H.wN k v (waitS_wait P A n M fu Tl Sim κ mU mν mG Kl P0 c ω k v hv)
  have hSN : S.card ≤ N := card_lt_N S hSN'
  have hSP : tgt Kl q + 1 < Kl → S.card ≤ P0 * 2 ^ tgt Kl q := by
    intro ht
    have h1 : S.card ≤ ω.r.V.length + (WK P A n M fu Tl Sim κ mU mν mG Kl P0 c ω).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right ((List.toFinset_card_le _).trans (by simp)) _)
    have h2 : sumE Kl P0 T c Kl (capL Kl P0 N) ≤ ∑ j ∈ Finset.range (tgt Kl q), P0 * 2 ^ j := by
      refine (sumE_le_range Kl P0 T c (tgt Kl q) _ ?_).trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_))
      · rintro j - ⟨hf, hD⟩
        rw [← hrdef] at hf hD
        obtain ⟨-, htb, -⟩ := fullR_bt Kl r j hf
        have hal : aliveB Kl (bt Kl r j) r = true := (alive_iff Kl _ _).2 ⟨by rw [htb]; exact hf, by rw [htb]⟩
        have hdead : aliveB Kl (bt Kl r j) (r + 1) = false := by rw [← hq1, hqdef]; exact hD
        have hx := (WNoOv.alive_xl Kl hK hal).1 hdead
        rw [htb] at hx
        have hx2 : xlR Kl (r + 1) j = true := by first | (rw [hq1] at hx; exact hx) | exact hx
        have ht2 : tgt Kl (r + 1) + 1 < Kl := by rw [← hq1]; exact ht
        simp only [xlR, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hx2
        rw [← hq1] at hx2
        omega
      · unfold capL; rw [if_pos (by have := Finset.mem_range.1 hj; omega)]
    have := geom_P P0 (tgt Kl q)
    have := H.wk
    omega
  have hcap : (d1L ω.r.V ω.r.wt).length + ∑ t, (Finset.univ.filter fun j : Fin (n (sr q t)) =>
      (ω.out (sr q t) j).isSome).card ≤ n q := by
    refine hcnt.trans ?_
    by_cases ht : tgt Kl q + 1 < Kl
    · exact (hSP ht).trans (hn1 q ht)
    · exact hSN.trans (hn2 q ht)
  have hfit : (d1L ω.r.V ω.r.wt).length ≤ n0 q := by
    refine hfit0 q _ _ (by rw [hq1]; exact Nat.succ_pos _) hVl.le ?_
    split_ifs with h2
    · exact H.wl.trans (sumE_le_const _ _ _ _ _)
    · have hr0 : r = 0 := by omega
      have nEx : ∀ j, ¬ ExS Kl P0 c j := fun j h => by
        have := h.1; rw [← hrdef, hr0] at this; simp [fullR] at this
      have := H.wl; rw [sumE_zero _ _ _ _ _ _ nEx] at this; exact this
  obtain ⟨hMD, hMC'⟩ := hM q ω.r ω.out u hfit hT1 hTT1 hTD1 hcap
  refine ⟨hMD, hMC', S, fun k v hj => ?_, hSN', hSP⟩
  rcases (hMC' k v).1 hj with ⟨e, he, rfl, -⟩ | ⟨t, j, hY⟩
  · exact hdS e he
  · exact hTS t j k v hY
theorem reb_final (hN : N + 1 < 2 ^ w) (hw : 1 ≤ w) (hP : 0 < P0) (hK : 0 < Kl) (hp0 : P.p0 = P0)
    (ms : ℕ → ℕ) (sr : (q : ℕ) → Fin (ms q) → ℕ) (n0 : ℕ → ℕ)
    (hM : MSpec n mU mG ms sr n0) (hinj : ∀ q, Function.Injective (sr q))
    (hsrc : ∀ q Y, 1 ≤ q → aliveB Kl Y (q - 1) = true → aliveB Kl Y q = false → ∃ t, sr q t = Y)
    (hsd : ∀ q t, aliveB Kl (sr q t) q = false)
    (hn1 : ∀ q, tgt Kl q + 1 < Kl → P0 * 2 ^ tgt Kl q ≤ n q)
    (hn2 : ∀ q, ¬ tgt Kl q + 1 < Kl → N ≤ n q)
    (hfit0 : ∀ q (V wt : List (Ent w)), 1 ≤ q → V.length ≤ P0 →
      wt.length ≤ (if 2 ≤ q then Kl * (m₁ + m₂) else 0) → (d1L V wt).length ≤ n0 q)
    (c : ℕ) (hc1 : c + 1 < T) (hd : due P0 (c + 1) = true)
    (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) (Ls : ℕ → List Trace) (s : PS) (H : PreR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c ω (Ls, s))
    (q : ℕ) (hqdef : q = (c + 1) / P0) (u : mU q) (Lq : List Trace) :
    BR P A n M fu Tl Sim κ mU mν mG Kl P0 T L (c + 1) (rebSt P A n M fu Tl Sim κ mU mν mG c q u Lq ω)
      (Function.update Ls q Lq, psStep P L Tl (Function.update Ls q Lq) (.env (.gd c))
        (psStep P L Tl (Function.update Ls q Lq) (.bld q) s)) := by
  have hN' : N < 2 ^ w := by omega
  obtain ⟨hMD, hMC', S, hqS0, hSN', hSP⟩ := mrg_ok P A n M fu Tl Sim κ mU mν mG Kl P0 T L hP hK ms sr n0 hM hinj hsd
    hn1 hn2 hfit0 c hd ω _ H q hqdef u
  obtain ⟨r, hrdef⟩ : ∃ r, r = c / P0 := ⟨_, rfl⟩
  have hq1 : q = r + 1 := by
    have := div_pred hP hd; simp only [Nat.add_sub_cancel] at this; rw [hqdef, hrdef]; omega
  have hqP : q * P0 = c + 1 := by
    simp only [due, decide_eq_true_eq] at hd
    rw [hqdef]; exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hd.2)
  have hcT : c + 1 ≠ T := by omega
  have hDd : ∀ X, Dd Kl P0 T c X ↔ aliveB Kl X q = false := by
    intro X; unfold Dd
    rw [hqdef]; exact ⟨fun h => h.resolve_left hcT, Or.inr⟩
  have Hsem : Sem P A n M fu Tl Sim κ mU mν mG (Function.update (Dw (memOf A ω.r.h)) (ω.r.rq 1) (neW ω.r 2)) (fun _ => False) ω :=
    sem_mono P A n M fu Tl Sim κ mU mν mG _ _ _ (fun _ h => hcT h) ω H.sem
  have hMC : ∀ k v, (∃ j, mG q ω.r ω.out u j = some (k, v)) ↔
      (∃ e ∈ d1L ω.r.V ω.r.wt, e 0 = k ∧ e 2 = v) ∨ ∃ Y j, ω.out Y j = some (k, v) := by
    intro k v; rw [hMC']; apply or_congr_right; constructor
    · rintro ⟨t, j, h⟩; exact ⟨_, _, h⟩
    · rintro ⟨Y, j, h⟩
      obtain ⟨hY1, hYa, hYD, hjn⟩ := H.ot Y j k v h
      obtain ⟨t, rfl⟩ := hsrc q Y (by omega) (by rw [hq1, Nat.add_sub_cancel, hrdef]; exact hYa) ((hDd Y).1 hYD)
      exact ⟨t, ⟨j, hjn⟩, h⟩
  have hq0 : ω.sl q = .emp := by
    rcases H.core.pub.se q with h | h
    · exact h
    · exfalso; have := (alive_le Kl ((H.sl q).1 h).2.1).2; omega
  have hlt : ∀ Y, IsI P A n M fu Tl Sim κ mU mν mG ω Y → Y < q := fun Y hY => by
    have := (alive_le Kl ((H.sl Y).1 hY).2.1).2; omega
  obtain ⟨hsem, hflag⟩ := sem_reb P A n M fu Tl Sim κ mU mν mG _ c q u Lq ω hq0 hlt (fun e he => (H.vr e he).1) hMD hMC Hsem
  set a := mG q ω.r ω.out u with ha
  set ω3 := rebSt P A n M fu Tl Sim κ mU mν mG c q u Lq ω with hω3
  have eslq : ω3.sl q = .ideal (extA (rsA (n q) (extA (gIn a)))) Lq [] [] := by
    simp only [hω3, rebSt, bldI, setInp, Function.update_self]; rfl
  have esl : ∀ Z, Z ≠ q → ω3.sl Z = ω.sl Z := fun Z hZ => Function.update_of_ne hZ _ _
  have egl : ∀ Z, Z ≠ q → ω3.gl Z = ω.gl Z := fun Z hZ => Function.update_of_ne hZ _ _
  have hga : gIn a = a := gIn_eq a hMD
  have hHq : ∀ k v, Has (WPI P A n M fu Tl Sim κ mU mν mG) ω3 q k v ↔ ∃ j, a j = some (k, v) := by
    intro k v
    simp only [Has, eslq, inpOf, rsA_extA, hga]
    constructor
    · rintro ⟨j, hj, h'⟩; simp only [extA] at h'; rw [dif_pos (show j < n q from hj)] at h'; exact ⟨_, h'⟩
    · rintro ⟨j, h'⟩; exact ⟨j, j.2, by simp only [extA]; rw [dif_pos (show (j : ℕ) < n q from j.2)]; exact h'⟩
  have eHas : ∀ Z k v, Z ≠ q → (Has (WPI P A n M fu Tl Sim κ mU mν mG) ω3 Z k v ↔ Has (WPI P A n M fu Tl Sim κ mU mν mG) ω Z k v) := by
    intro Z k v hZ; simp only [Has, esl Z hZ]
  have eIsI : ∀ Z, Z ≠ q → (IsI P A n M fu Tl Sim κ mU mν mG ω3 Z ↔ IsI P A n M fu Tl Sim κ mU mν mG ω Z) := by
    intro Z hZ; simp only [IsI, esl Z hZ]
  have hIq : IsI P A n M fu Tl Sim κ mU mν mG ω3 q := ⟨_, _, _, _, eslq⟩
  have hqS : ∀ k v, Has (WPI P A n M fu Tl Sim κ mU mν mG) ω3 q k v → k ∈ S :=
    fun k v hH => hqS0 k v ((hHq k v).1 hH)
  have eh : ω3.r.h = ω.r.h ++ [(ω.r.an, (rcvB P q ω.r (Lq.getD 0 [])).tr ++
      P.trD c (fun j => ω.r.L.getD (ω.r.ip + j) []))] := rfl
  have hqc : ∀ p ∈ ω.r.lg, p.1 < q * P.p0 := fun p hp => by
    rw [hp0, hqP]; exact Nat.lt_succ_of_le (H.lg1 p hp).1
  refine ⟨⟨⟨H.core.pub.rL, ?_, rfl, H.core.pub.pd, ?_, ?_, ?_⟩, ?_, ?_, ?_, H.core.dd⟩, fun _ => ?_⟩
  · show ω.r.ip + P.nB c = s.ip + P.nB c; rw [H.core.pub.ip]
  · rw [eh, List.map_append, H.core.pub.ht]
    show s.htr ++ [_] = s.htr ++ [_]
    simp only [rcvB, Function.update_self, H.core.pub.tr, H.core.pub.rL, H.core.pub.ip, List.map_cons,
      List.map_nil]
    simp only [psStep, Function.update_self]
  · intro X I L' h Q hX
    by_cases hXq : X = q
    · rw [hXq, eslq] at hX; cases hX
      show Lq = Function.update Ls q Lq X ∧ ([] : LHist w).length = Function.update s.cnt q 0 X
      rw [hXq, Function.update_self, Function.update_self]; simp
    · rw [esl X hXq] at hX
      show L' = Function.update Ls q Lq X ∧ h.length = Function.update s.cnt q 0 X
      rw [Function.update_of_ne hXq, Function.update_of_ne hXq]
      exact H.core.pub.sl X I L' h Q hX
  · intro X
    by_cases hXq : X = q
    · rw [hXq]; exact Or.inr hIq
    · rw [esl X hXq]; rcases H.core.pub.se X with h | h
      · exact Or.inl h
      · exact Or.inr ((eIsI X hXq).2 h)
  · rw [eh, List.length_append, H.core.hl]; rfl
  · rw [eh, idealH_snoc]
    refine ⟨H.core.ih, ?_⟩
    show ω.r.an = _
    rw [H.an, ans_dw A hN', H.rq]
  · rw [hflag]; exact H.core.fl
  refine
    { rc := H.rc
      sem := ?_
      wt0 := rfl
      out0 := fun _ _ => rfl
      sl := ?_
      vr := fun e he => by cases he
      vl := ?_
      kN := ?_
      lg1 := fun p hp => by have := H.lg1 p hp; omega
      f5 := ?_
      cap := ?_ }
  · have e : Dw (memOf A ω3.r.h) = Function.update (Dw (memOf A ω.r.h)) (ω.r.rq 1) (neW ω.r 2) := by
      rw [eh]; exact dw_snoc A hw hN' ω.r.h _ ω.r H.rq H.an
    rw [e]; exact hsem
  · intro X
    by_cases hXq : X = q
    · rw [hXq]
      refine iff_of_true hIq ⟨by omega, ?_⟩
      rw [← hqdef]; exact alive_self Kl (by omega)
    · rw [eIsI X hXq, H.sl X, ← hqdef, hDd]
      constructor
      · rintro ⟨h1, -, h3⟩; exact ⟨h1, by simpa using h3⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_, by simp [h2]⟩
        rw [hq1] at h2
        rcases alive_succ Kl h2 with h | h
        · exact absurd (by rw [hq1]; exact h.symm) hXq
        · rw [← hrdef]; exact h
  · show 0 = (c + 1) % P0
    simp only [due, decide_eq_true_eq] at hd; omega
  · intro X k v hH
    by_cases hXq : X = q
    · rw [hXq] at hH; exact hSN' k (hqS k v hH)
    · exact H.kN X k v ((eHas X k v hXq).1 hH)
  · rintro X k v hH ⟨p, hp, hp1, hp2⟩
    by_cases hXq : X = q
    · rw [hXq] at hp1; exact absurd hp1 (Nat.not_le.2 (hqc p hp))
    · rw [egl X hXq]; exact H.f5 X k v ((eHas X k v hXq).1 hH) ⟨p, hp, hp1, hp2⟩
  · intro X hX ht
    by_cases hXq : X = q
    · rw [hXq] at ht ⊢
      refine le_trans (Finset.card_le_card fun k hk => ?_) (hSP ht)
      obtain ⟨v, hv⟩ := (mem_keysOf P A n M fu Tl Sim κ mU mν mG ω3 _ k).1 hk
      exact hqS k v hv
    · have e : keysOf P A n M fu Tl Sim κ mU mν mG ω3 X = keysOf P A n M fu Tl Sim κ mU mν mG ω X := by
        ext k; simp only [mem_keysOf, eHas X k _ hXq]
      rw [e]; exact H.cap X ((eIsI X hXq).1 hX) ht
theorem reb_hor (hN : N + 1 < 2 ^ w) (hP : 0 < P0) (hK : 0 < Kl)
    (ms : ℕ → ℕ) (sr : (q : ℕ) → Fin (ms q) → ℕ) (n0 : ℕ → ℕ)
    (hM : MSpec n mU mG ms sr n0) (hinj : ∀ q, Function.Injective (sr q))
    (hsd : ∀ q t, aliveB Kl (sr q t) q = false)
    (hn1 : ∀ q, tgt Kl q + 1 < Kl → P0 * 2 ^ tgt Kl q ≤ n q)
    (hn2 : ∀ q, ¬ tgt Kl q + 1 < Kl → N ≤ n q)
    (hfit0 : ∀ q (V wt : List (Ent w)), 1 ≤ q → V.length ≤ P0 →
      wt.length ≤ (if 2 ≤ q then Kl * (m₁ + m₂) else 0) → (d1L V wt).length ≤ n0 q)
    (k : ℕ) (O : Oracle w) (c : ℕ) (hcT : c + 1 = T) (hd : due P0 (c + 1) = true)
    (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) (Ls : ℕ → List Trace) (s : PS) (H : PreR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c ω (Ls, s))
    (q : ℕ) (hqdef : q = (c + 1) / P0) (hqk : q ≤ k) (u : mU q) (Lq : List Trace) :
    ∀ ω' ∈ (stepF (WPI P A n M fu Tl Sim κ mU mν mG) k O (.ext q) (bldI (WPI P A n M fu Tl Sim κ mU mν mG) q
        (setInp (WPI P A n M fu Tl Sim κ mU mν mG) q ω (mG q ω.r ω.out u)) Lq)).support,
      BR P A n M fu Tl Sim κ mU mν mG Kl P0 T L (c + 1) { ω' with r := stD P c ω'.r }
        (Function.update Ls q Lq, psStep P L Tl (Function.update Ls q Lq) (.env (.gd c))
          (psStep P L Tl (Function.update Ls q Lq) (.ext q) (psStep P L Tl (Function.update Ls q Lq) (.bld q) s))) := by
  intro ω' hω'
  have hN' : N < 2 ^ w := by omega
  obtain ⟨hMD, -⟩ := mrg_ok P A n M fu Tl Sim κ mU mν mG Kl P0 T L hP hK ms sr n0 hM hinj hsd hn1 hn2 hfit0 c hd ω _ H q hqdef u
  set a := mG q ω.r ω.out u with ha
  set ω1 := bldI (WPI P A n M fu Tl Sim κ mU mν mG) q (setInp (WPI P A n M fu Tl Sim κ mU mν mG) q ω a) Lq with hω1
  have eslq : ω1.sl q = .ideal (extA (rsA (n q) (extA (gIn a)))) Lq [] [] := by
    simp only [hω1, bldI, setInp, Function.update_self]; rfl
  have hga : gIn a = a := gIn_eq a hMD
  have hDK : DKs (WPI P A n M fu Tl Sim κ mU mν mG) ω1 q := by
    intro j j' k v v' h1 h2 h3 h4
    rw [eslq] at h3 h4
    simp only [inpOf, rsA_extA, hga, extA] at h3 h4
    rw [dif_pos (show j < n q from h1)] at h3; rw [dif_pos (show j' < n q from h2)] at h4
    exact congrArg Fin.val (hMD ⟨j, h1⟩ ⟨j', h2⟩ k v v' h3 h4)
  have hR : rep (ω1.gl q) = false := by
    have : ω1.gl q = [] := Function.update_self _ _ _
    rw [this]; rfl
  obtain ⟨hfl, hdd, eslX, esl, er⟩ := ext_flag P A n M fu Tl Sim κ mU mν mG k O q hqk ω1 _ Lq [] [] eslq hDK hR ω' hω'
  have hfl1 : ω1.flag = ω.flag := by
    show (ω.flag || badIn a) = ω.flag; rw [badIn_eq a hMD, Bool.or_false]
  have esl1 : ∀ Z, Z ≠ q → ω1.sl Z = ω.sl Z := fun Z hZ => Function.update_of_ne hZ _ _
  have eh : ω'.r.h = ω.r.h := by rw [er]; rfl
  have ean : ω'.r.an = ω.r.an := by rw [er]; rfl
  have eL : ω'.r.L = ω.r.L := by rw [er]; rfl
  have eip : ω'.r.ip = ω.r.ip := by rw [er]; rfl
  have etr : ω'.r.tr = (rcvB P q ω.r (Lq.getD 0 [])).tr := by rw [er]; rfl
  have epd : ω'.r.pend = Function.update ω.r.pend q (Lq.getD (Tl q + 1) []) := by rw [er]; rfl
  refine ⟨⟨⟨?_, ?_, rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, fun h => absurd h (by omega)⟩
  · show ω'.r.L = L; rw [eL]; exact H.core.pub.rL
  · show ω'.r.ip + P.nB c = s.ip + P.nB c; rw [eip, H.core.pub.ip]
  · show ω'.r.pend = Function.update s.pend q ((Function.update Ls q Lq q).getD (Tl q + 1) [])
    rw [epd, Function.update_self, H.core.pub.pd]
  · show (ω'.r.h ++ [(ω'.r.an, ω'.r.tr ++ P.trD c (fun j => ω'.r.L.getD (ω'.r.ip + j) []))]).map Prod.snd = _
    rw [eh, ean, etr, eL, eip, List.map_append, H.core.pub.ht]
    show s.htr ++ [_] = s.htr ++ [_]
    simp only [rcvB, Function.update_self, H.core.pub.tr, H.core.pub.rL, H.core.pub.ip, List.map_cons,
      List.map_nil]
    simp only [psStep, Function.update_self]
  · intro X I L' h Q hX
    show L' = Function.update Ls q Lq X ∧ h.length = Function.update s.cnt q 0 X
    by_cases hXq : X = q
    · subst hXq
      have : ω'.sl X = .emp := eslX
      rw [show ({ ω' with r := stD P c ω'.r } : (WPI P A n M fu Tl Sim κ mU mν mG).St).sl X = ω'.sl X from rfl, this] at hX
      cases hX
    · have e : ω'.sl X = ω.sl X := by rw [esl X hXq, esl1 X hXq]
      rw [show ({ ω' with r := stD P c ω'.r } : (WPI P A n M fu Tl Sim κ mU mν mG).St).sl X = ω'.sl X from rfl, e] at hX
      rw [Function.update_of_ne hXq, Function.update_of_ne hXq]
      exact H.core.pub.sl X I L' h Q hX
  · intro X
    by_cases hXq : X = q
    · subst hXq; exact Or.inl eslX
    · have e : ω'.sl X = ω.sl X := by rw [esl X hXq, esl1 X hXq]
      rcases H.core.pub.se X with h | ⟨I, L', h', Q, hX⟩
      · exact Or.inl (by show ω'.sl X = _; rw [e]; exact h)
      · exact Or.inr ⟨I, L', h', Q, by show ω'.sl X = _; rw [e]; exact hX⟩
  · show (ω'.r.h ++ [_]).length = c + 1
    rw [List.length_append, eh, H.core.hl]; rfl
  · show IdealH A (ω'.r.h ++ [(ω'.r.an, _)])
    rw [eh, ean, idealH_snoc]
    refine ⟨H.core.ih, ?_⟩
    show ω.r.an = _
    rw [H.an, ans_dw A hN', H.rq]
  · show ω'.flag = false; rw [hfl, hfl1]; exact H.core.fl
  · show ω'.dead = false; rw [hdd]; exact H.core.dd
end reb
end Headline.WIReb
end
section
set_option autoImplicit false
namespace Headline.WIFinal
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.WOL Headline.WIPub Headline.WIInv Headline.WIRun Headline.WIStep Headline.WIReb Headline.Access Headline.DView Headline.CCall Headline.HSched CombX.Call Headline.Lazy Headline.Dict OblivHT OblivHT2
section comp
variable {w K m₁ m₂ N : ℕ} (P : Pub w) (A : OblivRAM.Adversary w N)
  (n : ℕ → ℕ) (M : ℕ → Machine w K) (fu Tl : ℕ → ℕ) (Sim : ℕ → ℕ → PMF (List Trace))
  (κ : (i : ℕ) → StashKernel w (n i) m₁ m₂) (mU : ℕ → Type) (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WR w → (ℕ → ℕ → Elem w) → mU i → Fin (n i) → Elem w)
  (Kl P0 T : ℕ) (L : List Trace) (k : ℕ) (O : Oracle w)
theorem cpl_ps (e : Ev WLab) (he : ∀ i, e ≠ .bld i) (R₁ R₂ : (WPI P A n M fu Tl Sim κ mU mν mG).St → (ℕ → List Trace) × PS → Prop)
    (h : ∀ ω a, R₁ ω a → ∀ ω' ∈ (stepF (WPI P A n M fu Tl Sim κ mU mν mG) k O e ω).support, R₂ ω' (a.1, psStep P L Tl a.1 e a.2)) :
    Cpl (WPI P A n M fu Tl Sim κ mU mν mG) k O (stepAbs P L Tl Sim) [e] R₁ R₂ := by
  refine cpl_det (WPI P A n M fu Tl Sim κ mU mν mG) k O _ e R₁ R₂ (fun a => (a.1, psStep P L Tl a.1 e a.2)) (fun a => ?_) h
  cases e with
  | bld i => exact absurd rfl (he i)
  | _ => rfl
theorem cpl_imp (R₁ R₂ : (WPI P A n M fu Tl Sim κ mU mν mG).St → (ℕ → List Trace) × PS → Prop) (h : ∀ ω a, R₁ ω a → R₂ ω a) :
    Cpl (WPI P A n M fu Tl Sim κ mU mν mG) k O (stepAbs P L Tl Sim) [] R₁ R₂ :=
  cpl_mono (WPI P A n M fu Tl Sim κ mU mν mG) k O _ (cpl_nil (WPI P A n M fu Tl Sim κ mU mν mG) k O _ R₁) (fun _ _ x => x) h
theorem cpl_lvl (hN : N + 1 < 2 ^ w) (hp0 : P.p0 = P0)
    (hsrcs : ∀ c b, aliveB Kl b (c / P0) = true → (b ∈ P.srcs c ↔ aliveB Kl b ((c + 1) / P0) = false))
    (c i : ℕ) (hck : c / P0 ≤ k) :
    Cpl (WPI P A n M fu Tl Sim κ mU mν mG) k O (stepAbs P L Tl Sim) (lvl P0 Kl glue T c i)
      (LpR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c i i) (LpR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c (i + 1) (i + 1)) := by
  unfold lvl
  refine cpl_append (WPI P A n M fu Tl Sim κ mU mν mG) k O _ (l₁ := [Ev.env (WLab.gl c i)]) (cpl_ps P A n M fu Tl Sim κ mU mν mG L k O _ (fun _ h => by cases h) _ _
    fun ω a H => gl_step P A n M fu Tl Sim κ mU mν mG Kl P0 T L k O c i i i ω a H) ?_
  split_ifs with hf
  · refine cpl_append (WPI P A n M fu Tl Sim κ mU mν mG) k O _ (l₁ := [Ev.lk (bt Kl (c / P0) i)])
      (l₂ := extIf P0 Kl T c (bt Kl (c / P0) i)) (cpl_ps P A n M fu Tl Sim κ mU mν mG L k O _ (fun _ h => by cases h) _ _
      fun ω a H => lk_stepR P A n M fu Tl Sim κ mU mν mG Kl P0 T L hp0 k O c i hck hf ω a H) ?_
    unfold extIf
    split_ifs with hD
    · exact cpl_ps P A n M fu Tl Sim κ mU mν mG L k O _ (fun _ h => by cases h) _ _
        fun ω a H => ext_stepR P A n M fu Tl Sim κ mU mν mG Kl P0 T L hN hsrcs k O c i hck hf hD ω a H
    · exact cpl_imp P A n M fu Tl Sim κ mU mν mG L k O _ _ fun ω a H => noext_step P A n M fu Tl Sim κ mU mν mG Kl P0 T L c i hf hD ω a H
  · exact cpl_imp P A n M fu Tl Sim κ mU mν mG L k O _ _ fun ω a H =>
      skip_step P A n M fu Tl Sim κ mU mν mG Kl P0 T L c i (by simpa using hf) ω a H
theorem cpl_lks (hN : N + 1 < 2 ^ w) (hp0 : P.p0 = P0)
    (hsrcs : ∀ c b, aliveB Kl b (c / P0) = true → (b ∈ P.srcs c ↔ aliveB Kl b ((c + 1) / P0) = false))
    (c : ℕ) (hck : c / P0 ≤ k) :
    ∀ i, Cpl (WPI P A n M fu Tl Sim κ mU mν mG) k O (stepAbs P L Tl Sim) ((List.range i).flatMap (lvl P0 Kl glue T c))
      (LpR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c 0 0) (LpR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c i i)
  | 0 => cpl_nil (WPI P A n M fu Tl Sim κ mU mν mG) k O _ _
  | i + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact cpl_append (WPI P A n M fu Tl Sim κ mU mν mG) k O _ (cpl_lks hN hp0 hsrcs c hck i) (cpl_lvl P A n M fu Tl Sim κ mU mν mG Kl P0 T L k O hN hp0 hsrcs c i hck)
def MR (c q : ℕ) (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) (a : (ℕ → List Trace) × PS) : Prop :=
  ∃ ω0 u, PreR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c ω0 a ∧ ω = setInp (WPI P A n M fu Tl Sim κ mU mν mG) q ω0 (mG q ω0.r ω0.out u)
def BdR (c q : ℕ) (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) (a : (ℕ → List Trace) × PS) : Prop :=
  ∃ ω0 u Lq Ls s, PreR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c ω0 (Ls, s) ∧
    ω = bldI (WPI P A n M fu Tl Sim κ mU mν mG) q (setInp (WPI P A n M fu Tl Sim κ mU mν mG) q ω0 (mG q ω0.r ω0.out u)) Lq ∧
    a = (Function.update Ls q Lq, psStep P L Tl (Function.update Ls q Lq) (.bld q) s)
def ER (c q : ℕ) (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) (a : (ℕ → List Trace) × PS) : Prop :=
  ∃ ω0 u Lq Ls s, PreR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c ω0 (Ls, s) ∧
    ω ∈ (stepF (WPI P A n M fu Tl Sim κ mU mν mG) k O (.ext q) (bldI (WPI P A n M fu Tl Sim κ mU mν mG) q
      (setInp (WPI P A n M fu Tl Sim κ mU mν mG) q ω0 (mG q ω0.r ω0.out u)) Lq)).support ∧
    a = (Function.update Ls q Lq, psStep P L Tl (Function.update Ls q Lq) (.ext q)
      (psStep P L Tl (Function.update Ls q Lq) (.bld q) s))
theorem cpl_rbd (hN : N + 1 < 2 ^ w) (hw : 1 ≤ w) (hP : 0 < P0) (hK : 0 < Kl) (hp0 : P.p0 = P0)
    (ms : ℕ → ℕ) (sr : (q : ℕ) → Fin (ms q) → ℕ) (n0 : ℕ → ℕ)
    (hM : MSpec n mU mG ms sr n0) (hinj : ∀ q, Function.Injective (sr q))
    (hsrc : ∀ q Y, 1 ≤ q → aliveB Kl Y (q - 1) = true → aliveB Kl Y q = false → ∃ t, sr q t = Y)
    (hsd : ∀ q t, aliveB Kl (sr q t) q = false)
    (hn1 : ∀ q, tgt Kl q + 1 < Kl → P0 * 2 ^ tgt Kl q ≤ n q)
    (hn2 : ∀ q, ¬ tgt Kl q + 1 < Kl → N ≤ n q)
    (hfit0 : ∀ q (V wt : List (Ent w)), 1 ≤ q → V.length ≤ P0 →
      wt.length ≤ (if 2 ≤ q then Kl * (m₁ + m₂) else 0) → (d1L V wt).length ≤ n0 q)
    (c : ℕ) (hc : c < T) (hck : (c + 1) / P0 ≤ k) :
    Cpl (WPI P A n M fu Tl Sim κ mU mν mG) k O (stepAbs P L Tl Sim) (rbd P0 glue T c) (QR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c) (BR P A n M fu Tl Sim κ mU mν mG Kl P0 T L (c + 1)) := by
  unfold rbd
  split_ifs with hd hcT
  · set q := (c + 1) / P0 with hqdef
    refine cpl_append (WPI P A n M fu Tl Sim κ mU mν mG) k O _ (l₁ := [Ev.env (WLab.gc c)]) (R₂ := PreR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c)
      (cpl_ps P A n M fu Tl Sim κ mU mν mG L k O _ (fun _ h => by cases h) _ _ fun ω a H => gc_step P A n M fu Tl Sim κ mU mν mG Kl P0 T L k O c ω a (H.1 hd)) ?_
    refine cpl_append (WPI P A n M fu Tl Sim κ mU mν mG) k O _ (l₁ := [Ev.mrg q]) (R₂ := MR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c q)
      (cpl_ps P A n M fu Tl Sim κ mU mν mG L k O _ (fun _ h => by cases h) _ _ fun ω a H ω' hω' => ?_) ?_
    · rw [stepF_mrg, PMF.support_map] at hω'
      obtain ⟨u, -, rfl⟩ := hω'
      exact ⟨ω, u, H, rfl⟩
    refine cpl_append (WPI P A n M fu Tl Sim κ mU mν mG) k O _ (l₁ := [Ev.bld q]) (R₂ := BdR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c q)
      (cpl_draw (WPI P A n M fu Tl Sim κ mU mν mG) k O _ _ _ _ fun ω a H => ?_) ?_
    · obtain ⟨ω0, u, H0, rfl⟩ := H
      refine ⟨List Trace, Sim q (Tl q), fun Lq => bldI (WPI P A n M fu Tl Sim κ mU mν mG) q (setInp (WPI P A n M fu Tl Sim κ mU mν mG) q ω0 (mG q ω0.r ω0.out u)) Lq,
        fun Lq => (Function.update a.1 q Lq, psStep P L Tl (Function.update a.1 q Lq) (.bld q) a.2),
        stepF_bld P A n M fu Tl Sim κ mU mν mG k O q hck _, rfl, fun Lq _ => ⟨ω0, u, Lq, a.1, a.2, H0, rfl, rfl⟩⟩
    · refine cpl_append (WPI P A n M fu Tl Sim κ mU mν mG) k O _ (l₁ := [Ev.ext q]) (R₂ := ER P A n M fu Tl Sim κ mU mν mG Kl P0 T L k O c q)
        (cpl_ps P A n M fu Tl Sim κ mU mν mG L k O _ (fun _ h => by cases h) _ _ fun ω a H ω' hω' => ?_) ?_
      · obtain ⟨ω0, u, Lq, Ls, s, H0, rfl, rfl⟩ := H
        exact ⟨ω0, u, Lq, Ls, s, H0, hω', rfl⟩
      refine cpl_ps P A n M fu Tl Sim κ mU mν mG L k O _ (fun _ h => by cases h) _ _ fun ω a H ω' hω' => ?_
      obtain ⟨ω0, u, Lq, Ls, s, H0, hω, rfl⟩ := H
      rw [stepF_env, PMF.support_pure, Set.mem_singleton_iff] at hω'
      subst hω'
      exact reb_hor P A n M fu Tl Sim κ mU mν mG Kl P0 T L hN hP hK ms sr n0 hM hinj hsd hn1 hn2 hfit0 k O c hcT hd
        ω0 Ls s H0 q hqdef hck u Lq ω hω
  · set q := (c + 1) / P0 with hqdef
    refine cpl_append (WPI P A n M fu Tl Sim κ mU mν mG) k O _ (l₁ := [Ev.env (WLab.gc c)]) (R₂ := PreR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c)
      (cpl_ps P A n M fu Tl Sim κ mU mν mG L k O _ (fun _ h => by cases h) _ _ fun ω a H => gc_step P A n M fu Tl Sim κ mU mν mG Kl P0 T L k O c ω a (H.1 hd)) ?_
    refine cpl_append (WPI P A n M fu Tl Sim κ mU mν mG) k O _ (l₁ := [Ev.mrg q]) (R₂ := MR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c q)
      (cpl_ps P A n M fu Tl Sim κ mU mν mG L k O _ (fun _ h => by cases h) _ _ fun ω a H ω' hω' => ?_) ?_
    · rw [stepF_mrg, PMF.support_map] at hω'
      obtain ⟨u, -, rfl⟩ := hω'
      exact ⟨ω, u, H, rfl⟩
    refine cpl_append (WPI P A n M fu Tl Sim κ mU mν mG) k O _ (l₁ := [Ev.bld q]) (R₂ := BdR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c q)
      (cpl_draw (WPI P A n M fu Tl Sim κ mU mν mG) k O _ _ _ _ fun ω a H => ?_) ?_
    · obtain ⟨ω0, u, H0, rfl⟩ := H
      refine ⟨List Trace, Sim q (Tl q), fun Lq => bldI (WPI P A n M fu Tl Sim κ mU mν mG) q (setInp (WPI P A n M fu Tl Sim κ mU mν mG) q ω0 (mG q ω0.r ω0.out u)) Lq,
        fun Lq => (Function.update a.1 q Lq, psStep P L Tl (Function.update a.1 q Lq) (.bld q) a.2),
        stepF_bld P A n M fu Tl Sim κ mU mν mG k O q hck _, rfl, fun Lq _ => ⟨ω0, u, Lq, a.1, a.2, H0, rfl, rfl⟩⟩
    · refine cpl_ps P A n M fu Tl Sim κ mU mν mG L k O _ (fun _ h => by cases h) _ _ fun ω a H ω' hω' => ?_
      obtain ⟨ω0, u, Lq, Ls, s, H0, rfl, rfl⟩ := H
      rw [stepF_env, PMF.support_pure, Set.mem_singleton_iff] at hω'
      subst hω'
      exact reb_final P A n M fu Tl Sim κ mU mν mG Kl P0 T L hN hw hP hK hp0 ms sr n0 hM hinj hsrc hsd hn1 hn2 hfit0 c
        (by omega) hd ω0 Ls s H0 q hqdef u Lq
  · exact cpl_imp P A n M fu Tl Sim κ mU mν mG L k O _ _ fun ω a H => H.2 (by simpa using hd)
structure Hyp (ms : ℕ → ℕ) (sr : (q : ℕ) → Fin (ms q) → ℕ) (n0 : ℕ → ℕ) : Prop where
  hN : N + 1 < 2 ^ w
  hw : 1 ≤ w
  hP : 0 < P0
  hK : 0 < Kl
  hp0 : P.p0 = P0
  hdue : ∀ c, P.due c = due P0 c
  hsrcs : ∀ c b, aliveB Kl b (c / P0) = true → (b ∈ P.srcs c ↔ aliveB Kl b ((c + 1) / P0) = false)
  hM : MSpec n mU mG ms sr n0
  hinj : ∀ q, Function.Injective (sr q)
  hsrc : ∀ q Y, 1 ≤ q → aliveB Kl Y (q - 1) = true → aliveB Kl Y q = false → ∃ t, sr q t = Y
  hsd : ∀ q t, aliveB Kl (sr q t) q = false
  hn1 : ∀ q, tgt Kl q + 1 < Kl → P0 * 2 ^ tgt Kl q ≤ n q
  hn2 : ∀ q, ¬ tgt Kl q + 1 < Kl → N ≤ n q
  hfit0 : ∀ q (V wt : List (Ent w)), 1 ≤ q → V.length ≤ P0 →
    wt.length ≤ (if 2 ≤ q then Kl * (m₁ + m₂) else 0) → (d1L V wt).length ≤ n0 q
  hk : T / P0 ≤ k
theorem cpl_acc {ms : ℕ → ℕ} {sr : (q : ℕ) → Fin (ms q) → ℕ} {n0 : ℕ → ℕ}
    (hy : Hyp (N := N) (m₁ := m₁) (m₂ := m₂) P n mU mG Kl P0 T k ms sr n0) (c : ℕ) (hc : c < T) :
    Cpl (WPI P A n M fu Tl Sim κ mU mν mG) k O (stepAbs P L Tl Sim) (acc P0 Kl glue T c) (BR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c) (BR P A n M fu Tl Sim κ mU mν mG Kl P0 T L (c + 1)) := by
  have hck : c / P0 ≤ k := (Nat.div_le_div_right hc.le).trans hy.hk
  have hck' : (c + 1) / P0 ≤ k := (Nat.div_le_div_right hc).trans hy.hk
  unfold acc
  refine cpl_append (WPI P A n M fu Tl Sim κ mU mν mG) k O _ (R₂ := QR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c) ?_
    (cpl_rbd P A n M fu Tl Sim κ mU mν mG Kl P0 T L k O hy.hN hy.hw hy.hP hy.hK hy.hp0 ms sr n0 hy.hM hy.hinj hy.hsrc hy.hsd hy.hn1
      hy.hn2 hy.hfit0 c hc hck')
  refine cpl_append (WPI P A n M fu Tl Sim κ mU mν mG) k O _ (R₂ := LpR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c Kl Kl) ?_
    (cpl_ps P A n M fu Tl Sim κ mU mν mG L k O _ (fun _ h => by cases h) _ _ fun ω a H =>
      gb_step P A n M fu Tl Sim κ mU mν mG Kl P0 T L hy.hN hy.hw hy.hP hy.hK hy.hdue k O c hc ω a H)
  refine cpl_append (WPI P A n M fu Tl Sim κ mU mν mG) k O _ (R₂ := LpR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c 0 0) ?_ (cpl_lks P A n M fu Tl Sim κ mU mν mG Kl P0 T L k O hy.hN hy.hp0 hy.hsrcs c hck Kl)
  exact cpl_ps P A n M fu Tl Sim κ mU mν mG L k O _ (fun _ h => by cases h) _ _ fun ω a H => ga_step P A n M fu Tl Sim κ mU mν mG Kl P0 T L hy.hN k O c hc ω a H
theorem cpl_sched {ms : ℕ → ℕ} {sr : (q : ℕ) → Fin (ms q) → ℕ} {n0 : ℕ → ℕ}
    (hy : Hyp (N := N) (m₁ := m₁) (m₂ := m₂) P n mU mG Kl P0 T k ms sr n0) :
    ∀ c, c ≤ T → Cpl (WPI P A n M fu Tl Sim κ mU mν mG) k O (stepAbs P L Tl Sim) ((List.range c).flatMap (acc P0 Kl glue T))
      (BR P A n M fu Tl Sim κ mU mν mG Kl P0 T L 0) (BR P A n M fu Tl Sim κ mU mν mG Kl P0 T L c)
  | 0, _ => cpl_nil (WPI P A n M fu Tl Sim κ mU mν mG) k O _ _
  | c + 1, hc => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact cpl_append (WPI P A n M fu Tl Sim κ mU mν mG) k O _ (cpl_sched hy c (by omega)) (cpl_acc P A n M fu Tl Sim κ mU mν mG Kl P0 T L k O hy c (by omega))
theorem br_init : BR P A n M fu Tl Sim κ mU mν mG Kl P0 T L 0 (ω₀ (WR w) (r₀ L)) (fun _ => [], ps₀) := by
  have nH : ∀ X k v, ¬ Has (WPI P A n M fu Tl Sim κ mU mν mG) (ω₀ (WR w) (r₀ L) : (WPI P A n M fu Tl Sim κ mU mν mG).St) X k v := by
    rintro X k v ⟨j, -, h⟩; cases h
  have nW : ∀ k v, ¬ Wait P A n M fu Tl Sim κ mU mν mG (ω₀ (WR w) (r₀ L) : (WPI P A n M fu Tl Sim κ mU mν mG).St) k v := by
    rintro k v (⟨Y, j, h⟩ | ⟨e, he, -⟩)
    · cases h
    · cases he
  have nU : ∀ X k, ¬ Unv (WPI P A n M fu Tl Sim κ mU mν mG) (ω₀ (WR w) (r₀ L) : (WPI P A n M fu Tl Sim κ mU mν mG).St) X k := fun X k ⟨⟨v, hv⟩, _⟩ => nH X k v hv
  have nI : ∀ X, ¬ IsI P A n M fu Tl Sim κ mU mν mG (ω₀ (WR w) (r₀ L) : (WPI P A n M fu Tl Sim κ mU mν mG).St) X := by
    rintro X ⟨I, L', h, Q, hX⟩; cases hX
  refine ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, (fun X I L' h Q hX => by cases hX), fun X => Or.inl rfl⟩, rfl,
    idealH_nil A, rfl, rfl⟩, fun _ => ?_⟩
  refine
    { rc := rfl
      sem := ?_
      wt0 := rfl
      out0 := fun _ _ => rfl
      sl := fun X => iff_of_false (nI X) fun ⟨h1, h2⟩ => by have := (alive_le Kl h2).2; rw [Nat.zero_div] at this; omega
      vr := fun e he => by cases he
      vl := by simp [r₀, ω₀]
      kN := fun X k v hH => absurd hH (nH X k v)
      lg1 := fun q hq => by cases hq
      f5 := fun X k v hH => absurd hH (nH X k v)
      cap := fun X hX => absurd hX (nI X) }
  refine
    { vV := fun k e he => by cases he
      vU := fun X k v hH => absurd hH (nH X k v)
      vW := fun k v hw => absurd hw (nW k v)
      uVU := fun X k e he => by cases he
      uVW := fun k e v he => by cases he
      uUU := fun X Y k hX => absurd hX (nU X k)
      uUW := fun X k v hX => absurd hX (nU X k)
      zr := fun k _ _ _ _ => ?_
      sS := fun Y k _ hY => absurd hY (nI Y)
      dk := fun X j j' k v v' _ _ h1 => by cases h1
      rp := fun X hX => absurd hX (nI X)
      qg := fun X I L' h Q hX => by cases hX
      f6 := fun X k hX => absurd hX (nI X) }
  show Dw (memOf A []) k = Word.zero w
  unfold Dw; split_ifs <;> rfl
theorem br_out (ω : (WPI P A n M fu Tl Sim κ mU mν mG).St) (a : (ℕ → List Trace) × PS) (H : BR P A n M fu Tl Sim κ mU mν mG Kl P0 T L T ω a) :
    outW (WPI P A n M fu Tl Sim κ mU mν mG) (fun r : WR w => r.h) ω = PMF.pure (outI A T a) := by
  obtain ⟨⟨pub, hl, ih, fl, dd⟩, -⟩ := H
  unfold outW outI
  have e := idealRun_of' A ω.r.h ih a.2.htr pub.ht
  rw [hl] at e
  rw [e]
  show PMF.pure (if ω.dead = true then none else some (ω.r.h, ω.flag)) = _
  rw [dd, fl]; rfl
theorem world_eq {ms : ℕ → ℕ} {sr : (q : ℕ) → Fin (ms q) → ℕ} {n0 : ℕ → ℕ}
    (hy : Hyp (N := N) (m₁ := m₁) (m₂ := m₂) P n mU mG Kl P0 T k ms sr n0) :
    world (WPI P A n M fu Tl Sim κ mU mν mG) k O (schedE P0 Kl glue T) (ω₀ (WR w) (r₀ L)) (fun r : WR w => r.h) =
      (runA (stepAbs P L Tl Sim) (schedE P0 Kl glue T) (fun _ => [], ps₀)).map (outI A T) :=
  world_of_cpl (WPI P A n M fu Tl Sim κ mU mν mG) k O _ _ _ _ (cpl_sched P A n M fu Tl Sim κ mU mν mG Kl P0 T L k O hy T le_rfl) _ (outI A T)
    (fun ω a H => br_out P A n M fu Tl Sim κ mU mν mG Kl P0 T L ω a H) _ _ (br_init P A n M fu Tl Sim κ mU mν mG Kl P0 T L)
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem avg_eq {ms : ℕ → ℕ} {sr : (q : ℕ) → Fin (ms q) → ℕ} {n0 : ℕ → ℕ}
    (hy : Hyp (N := N) (m₁ := m₁) (m₂ := m₂) P n mU mG Kl P0 T k ms sr n0)
    (SimP : ℕ → PMF (List Trace)) (nP : ℕ → ℕ) (Tl' : ℕ → ℕ → ℕ) (Sim' : ℕ → ℕ → ℕ → PMF (List Trace))
    (sch : ℕ → List (Ev WLab)) (hTl : Tl' T = Tl) (hSim : Sim' T = Sim) (hsch : sch T = schedE P0 Kl glue T) :
    (SimP (nP T)).bind (fun L => (PMF.uniformOfFintype (Oracle w)).bind fun O =>
        world (WPI P A n M fu Tl Sim κ mU mν mG) k O (schedE P0 Kl glue T) (ω₀ (WR w) (r₀ L)) (fun r : WR w => r.h)) =
      (OblivRAM.idealExp (SimO SimP nP P Tl' Sim' sch) A T).map gI := by
  refine final_eq SimP nP P Tl' Sim' sch A T (by rw [hsch]; exact good_sched P0 Kl glue T hy.hP hy.hK) _ ?_
  intro L
  rw [hTl, hSim, hsch]
  have : ∀ O : Oracle w, world (WPI P A n M fu Tl Sim κ mU mν mG) k O (schedE P0 Kl glue T) (ω₀ (WR w) (r₀ L)) (fun r : WR w => r.h) =
      (runA (stepAbs P L Tl Sim) (schedE P0 Kl glue T) (fun _ => [], ps₀)).map (outI A T) :=
    fun O => world_eq P A n M fu Tl Sim κ mU mν mG Kl P0 T L k O hy
  simp only [this, PMF.bind_const]
end comp
section conc
open Headline.HInst Headline.RInst Headline.WInst Headline.WMerge Headline.WIMrg Headline.WNoOv
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
theorem srcW_of_dead {b X : ℕ} (hX1 : 1 ≤ X) (h1 : aliveB (KK N lam) b (X - 1) = true)
    (h2 : aliveB (KK N lam) b X = false) : ∃ t, srcW hX hC h X t = b := by
  have hK := K_pos h
  have hx := (alive_xl (KK N lam) hK h1).1 (by rw [Nat.sub_add_cancel hX1]; exact h2)
  rw [Nat.sub_add_cancel hX1] at hx
  have hmem : tgt (KK N lam) b ∈ xsW hX hC h X := by
    rw [xsW_eq]; exact (xs_mem (KK N lam)).2 ⟨tgt_lt hK b, hx⟩
  obtain ⟨t, ht⟩ := List.get_of_mem hmem
  refine ⟨t, ?_⟩
  unfold srcW; rw [ht]
  exact ((alive_iff (KK N lam) b (X - 1)).1 h1).2
theorem srcW_dead (X : ℕ) (t : Fin (xsW hX hC h X).length) : aliveB (KK N lam) (srcW hX hC h X t) X = false := by
  have key : ∀ (l : List ℕ), l = WNoOv.xs (KK N lam) X → ∀ t : Fin l.length,
      aliveB (KK N lam) (bt (KK N lam) (X - 1) (l.get t)) X = false := by
    intro l hl t; subst hl; exact (WNoOv.src_alive (KK N lam) (K_pos h) t).2
  exact key _ (xsW_eq hX hC h X) t
theorem hsrcs_of (P : Pub w)
    (hs : ∀ c, P.srcs c = if due (2 ^ l0 lam) (c + 1) = true then List.ofFn (srcW hX hC h ((c + 1) / 2 ^ l0 lam)) else []) :
    ∀ c b, aliveB (KK N lam) b (c / 2 ^ l0 lam) = true →
      (b ∈ P.srcs c ↔ aliveB (KK N lam) b ((c + 1) / 2 ^ l0 lam) = false) := by
  have hP : 0 < 2 ^ l0 lam := Nat.two_pow_pos _
  intro c b hb
  rw [hs c]
  split_ifs with hd
  · constructor
    · intro hm
      obtain ⟨t, rfl⟩ := (List.mem_ofFn' _ _).1 hm
      exact srcW_dead hX hC h _ t
    · intro h2
      have e := div_pred hP hd
      simp only [Nat.add_sub_cancel] at e
      obtain ⟨t, ht⟩ := srcW_of_dead hX hC h (X := (c + 1) / 2 ^ l0 lam) (by rw [← e]; exact Nat.succ_pos _)
        (by rw [← e, Nat.add_sub_cancel]; exact hb) h2
      exact (List.mem_ofFn' _ _).2 ⟨t, ht⟩
  · have e := div_acc hP (by simpa using hd)
    rw [e, hb]
    simp
set_option linter.constructorNameAsVariable false in
theorem mspec_W (P : Pub w) {NL : ℕ} (A : OblivRAM.Adversary w NL) :
    MSpec (nW N lam) (fun X => MT hC (layX hX hC h X)) (mGW hX hC h (wol P A (n1W hX hC h)))
      (fun X => (xsW hX hC h X).length) (srcW hX hC h) (n1W hX hC h) := by
  intro q r out u hfit hT hTT hTD hcap
  exact mrg_gen (layX hX hC h q) hC _ r.V r.wt (tabsOf (nW N lam) (srcW hX hC h q) out) u hfit hT hTT hTD hcap
include h in
theorem nW_lo (q : ℕ) (ht : tgt (KK N lam) q + 1 < KK N lam) : 2 ^ l0 lam * 2 ^ tgt (KK N lam) q ≤ nW N lam q := by
  rw [← pow_add]; exact (Headline.HCap.cap_ok h _ ht).1
include h in
theorem nW_hi (q : ℕ) (ht : ¬ tgt (KK N lam) q + 1 < KK N lam) : N ≤ nW N lam q := by
  have h1 := l0_le h
  have h2 : tgt (KK N lam) q ≤ KK N lam - 1 := min_le_right _ _
  have h3 : l0 lam + 1 + tgt (KK N lam) q = LL N := by unfold KK at ht h2 ⊢; omega
  unfold nW nTv; rw [h3]
  exact le_min (Nat.le_pow_clog (by norm_num) N) le_rfl
theorem hyp_W (P : Pub w) (A : OblivRAM.Adversary w N) (hp0 : P.p0 = 2 ^ l0 lam)
    (hdue : ∀ c, P.due c = due (2 ^ l0 lam) c)
    (hsrcs : ∀ c b, aliveB (KK N lam) b (c / 2 ^ l0 lam) = true →
      (b ∈ P.srcs c ↔ aliveB (KK N lam) b ((c + 1) / 2 ^ l0 lam) = false)) (T : ℕ) :
    Hyp (N := N) (m₁ := mS lam) (m₂ := mS lam) P (nW N lam) (fun X => MT hC (layX hX hC h X))
      (mGW hX hC h (wol P A (n1W hX hC h))) (KK N lam) (2 ^ l0 lam) T (T / 2 ^ l0 lam)
      (fun X => (xsW hX hC h X).length) (srcW hX hC h) (n1W hX hC h) where
  hN := by have := h.hNw; have := h.hN; omega
  hw := by
    by_contra hw0
    have : w = 0 := by omega
    have := h.hNw; have := h.hN; subst w; simp at *; omega
  hP := Nat.two_pow_pos _
  hK := K_pos h
  hp0 := hp0
  hdue := hdue
  hsrcs := hsrcs
  hM := mspec_W hX hC h P A
  hinj := srcW_inj hX hC h
  hsrc := fun q Y hq h1 h2 => srcW_of_dead hX hC h hq h1 h2
  hsd := srcW_dead hX hC h
  hn1 := nW_lo h
  hn2 := nW_hi h
  hfit0 := by
    intro q V wt hq hV hwt
    refine d1L_fits hX hC h q hq V wt hV ?_
    split_ifs at hwt ⊢ with h2
    · have : n2v N lam = KK N lam * (mS lam + mS lam) := rfl
      omega
    · exact hwt
  hk := le_rfl
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem item_I (P : Pub w) (A : OblivRAM.Adversary w N) (hp0 : P.p0 = 2 ^ l0 lam)
    (hdue : ∀ c, P.due c = due (2 ^ l0 lam) c)
    (hsrcs : ∀ c b, aliveB (KK N lam) b (c / 2 ^ l0 lam) = true →
      (b ∈ P.srcs c ↔ aliveB (KK N lam) b ((c + 1) / 2 ^ l0 lam) = false)) (T : ℕ)
    (SimP : ℕ → PMF (List Trace)) (nP : ℕ → ℕ) :
    (SimP (nP T)).bind (fun L => (PMF.uniformOfFintype (Oracle w)).bind fun O =>
        world (wpar hX hC h T (wol P A (n1W hX hC h))) (T / 2 ^ l0 lam) O
          (schedE (2 ^ l0 lam) (KK N lam) glue T) (ω₀ (WR w) (r₀ L)) WR.h) =
      (OblivRAM.idealExp (SimO SimP nP P (fun T => TlS (2 ^ l0 lam) (KK N lam) T)
        (fun _ X => Classical.choose (hyb_ex hX h X)) (fun T => schedE (2 ^ l0 lam) (KK N lam) glue T)) A T).map gI :=
  avg_eq P A (nW N lam) (MW hX h) (fW hX h) (TlS (2 ^ l0 lam) (KK N lam) T)
    (fun X => Classical.choose (hyb_ex hX h X))
    (fun X => Classical.choose (Classical.choose_spec (hyb_ex hX h X)))
    (fun X => MT hC (layX hX hC h X)) (fun X => PMF.uniformOfFintype (MT hC (layX hX hC h X)))
    (mGW hX hC h (wol P A (n1W hX hC h))) (KK N lam) (2 ^ l0 lam) T (T / 2 ^ l0 lam)
    (hyp_W hX hC h P A hp0 hdue hsrcs T) SimP nP _ _ _ rfl rfl rfl
end conc
end Headline.WIFinal
end
section
set_option autoImplicit false
namespace Headline.Pub
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelI Headline.Access Headline.Rebuild Headline.PRun Headline.HInst Headline.HBud Headline.RInst Headline.WIdeal Headline.PData
section inst
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem item (A : Adversary w N) (T : ℕ) (Sim0 : ℕ → PMF (List Trace)) :
    (Sim0 (ipI hX hC h T)).bind (fun L => (PMF.uniformOfFintype (Oracle w)).bind fun O =>
        worldI hX hC h A T (T / 2 ^ l0 lam) O L) =
      (idealExp (HFinal.SimF hX hC h (WRelQ.QI hX hC h) Sim0) A T).map WIPub.gI :=
  WIFinal.item_I hX hC h (PbI hX hC h (WRelQ.QI hX hC h)) A (PbI_p0 hX hC h _) (fun c => congrFun (PbI_due hX hC h _) c)
    (WIFinal.hsrcs_of hX hC h (PbI hX hC h (WRelQ.QI hX hC h)) (PbI_srcs hX hC h _)) T Sim0 (ipI hX hC h)
end inst
end Headline.Pub
end

-- ===== solution =====
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelI
  Headline.Access Headline.Rebuild Headline.PRun Headline.HInst Headline.HBud Headline.RInst Headline.WIdeal
  Headline.PData
open Headline Headline.Pub

variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)

theorem solution (A : Adversary w N) (T : ℕ) (Sim0 : ℕ → PMF (List Trace)) :
    (Sim0 (ipI hX hC h T)).bind (fun L => (PMF.uniformOfFintype (Oracle w)).bind fun O =>
        worldI hX hC h A T (T / 2 ^ l0 lam) O L) =
      (idealExp (HFinal.SimF hX hC h (WRelQ.QI hX hC h) Sim0) A T).map WIPub.gI :=
  @Headline.Pub.item w N lam hX hC h A T Sim0
