-- Prove2me | solution 1 for FlowAllocationGames.UnitRanking.maxCirc_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:32:20.321188+00:00
-- url     : https://prove2.me/submissions/af0d033d-b587-47dc-afba-bff24d5b5790

import Mathlib
import Definitions.hex_a1.hex_f3.Def_FlowAllocationGames_UnitRanking_maxCirc
import Definitions.hex_c6.hex_fa.Def_FlowAllocationGames_UnitRanking_IsMaxCirculation
import Definitions.hex_d8.hex_9f.Def_FlowAllocationGames_UnitRanking_inputSize

-- ===== HT =====

namespace FlowAllocationGames.UnitRanking.MC

/-- Hoare triple with cost: from every start state, the result satisfies `P`, at most `T` steps
are added, and at most `T * B` bits. -/
def HT {α : Type} (p : StateM Cost α) (P : α → Prop) (T B : ℕ) : Prop :=
  ∀ s : Cost, P (p.run s).1 ∧ (p.run s).2.ops ≤ s.ops + T ∧ (p.run s).2.bits ≤ s.bits + T * B

namespace HT

variable {α β : Type}

theorem pure' {a : α} {P : α → Prop} (h : P a) (B : ℕ) : HT (pure a) P 0 B :=
  fun s => ⟨h, le_refl _, by show s.bits ≤ s.bits + 0 * B; omega⟩

theorem tick' {c B : ℕ} (h : c ≤ B) : HT (tick c) (fun _ => True) 1 B := fun s =>
  ⟨trivial, by show s.ops + 1 ≤ _; omega, by show s.bits + c ≤ _; omega⟩

theorem bind' {p : StateM Cost α} {f : α → StateM Cost β} {Q : α → Prop} {P : β → Prop}
    {T1 T2 B : ℕ} (hp : HT p Q T1 B) (hf : ∀ a, Q a → HT (f a) P T2 B) :
    HT (p >>= f) P (T1 + T2) B := by
  intro s
  obtain ⟨hq, ho, hb⟩ := hp s
  obtain ⟨hP, ho2, hb2⟩ := hf _ hq (p.run s).2
  have e : (p >>= f).run s = (f (p.run s).1).run (p.run s).2 := rfl
  rw [e]
  refine ⟨hP, by omega, ?_⟩
  calc _ ≤ (p.run s).2.bits + T2 * B := hb2
    _ ≤ s.bits + T1 * B + T2 * B := by omega
    _ = s.bits + (T1 + T2) * B := by ring

theorem mono {p : StateM Cost α} {P P' : α → Prop} {T T' B B' : ℕ} (h : HT p P T B)
    (hP : ∀ a, P a → P' a) (hT : T ≤ T') (hB : B ≤ B') : HT p P' T' B' := by
  intro s
  obtain ⟨h1, h2, h3⟩ := h s
  refine ⟨hP _ h1, by omega, ?_⟩
  calc _ ≤ s.bits + T * B := h3
    _ ≤ s.bits + T' * B' := by gcongr

theorem weaken {p : StateM Cost α} {P P' : α → Prop} {T B : ℕ} (h : HT p P T B)
    (hP : ∀ a, P a → P' a) : HT p P' T B := mono h hP le_rfl le_rfl

theorem tick_bind {c B T : ℕ} {f : Unit → StateM Cost β} {P : β → Prop} (hc : c ≤ B)
    (hf : HT (f ()) P T B) : HT (tick c >>= f) P (1 + T) B :=
  bind' (tick' hc) (fun u _ => by cases u; exact hf)

theorem bind_le {p : StateM Cost α} {f : α → StateM Cost β} {Q : α → Prop} {P : β → Prop}
    {T1 T2 T B : ℕ} (hp : HT p Q T1 B) (hf : ∀ a, Q a → HT (f a) P T2 B) (hT : T1 + T2 ≤ T) :
    HT (p >>= f) P T B := mono (bind' hp hf) (fun _ h => h) hT le_rfl

theorem tick_bind_le {c B T T' : ℕ} {f : Unit → StateM Cost β} {P : β → Prop} (hc : c ≤ B)
    (hf : HT (f ()) P T B) (hT : 1 + T ≤ T') : HT (tick c >>= f) P T' B :=
  mono (tick_bind hc hf) (fun _ h => h) hT le_rfl

theorem pure_le {a : α} {P : α → Prop} {T B : ℕ} (h : P a) : HT (pure a) P T B :=
  mono (pure' h B) (fun _ h => h) (Nat.zero_le _) le_rfl

/-- Loop over a list whose body always yields, with an invariant on the processed prefix. -/
theorem forIn_list {γ : Type} (l : List γ) (init : β) (f : γ → β → StateM Cost (ForInStep β))
    (I : List γ → β → Prop) (T B : ℕ) (h0 : I [] init)
    (hstep : ∀ pre a suf b, l = pre ++ a :: suf → I pre b →
      HT (f a b) (fun r => ∃ b', r = ForInStep.yield b' ∧ I (pre ++ [a]) b') T B) :
    HT (forIn l init f) (I l) (l.length * T) B := by
  suffices H : ∀ (l2 pre : List γ) (b : β), l = pre ++ l2 → I pre b →
      HT (forIn l2 b f) (I l) (l2.length * T) B by
    exact H l [] init (by simp) h0
  intro l2
  induction l2 with
  | nil =>
    intro pre b hl hb
    simp only [List.append_nil] at hl
    subst hl
    simpa using HT.pure' hb B
  | cons a suf ih =>
    intro pre b hl hb
    simp only [List.forIn_cons]
    have hlen : (a :: suf).length * T = T + suf.length * T := by
      simp [List.length_cons]; ring
    rw [hlen]
    refine bind' (hstep pre a suf b hl hb) ?_
    rintro r ⟨b', rfl, hb'⟩
    exact ih (pre ++ [a]) b' (by simp [hl]) hb'

end HT

end FlowAllocationGames.UnitRanking.MC

-- ===== Arr =====

namespace FlowAllocationGames.UnitRanking.MC

theorem getD_set! {α : Type} (a : Array α) (i j : ℕ) (v d : α) :
    (a.set! i v).getD j d = if i = j ∧ i < a.size then v else a.getD j d := by
  simp only [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases h : i = j
  · subst h
    by_cases h2 : i < a.size
    · simp [h2]
    · simp [h2]
  · simp [h]

theorem size_set! {α : Type} (a : Array α) (i : ℕ) (v : α) : (a.set! i v).size = a.size := by
  simp

theorem getD_push {α : Type} (a : Array α) (x : α) (j : ℕ) (d : α) :
    (a.push x).getD j d = if j < a.size then a.getD j d else if j = a.size then x else d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split_ifs with h1 h2 <;> simp_all

theorem getD_replicate {α : Type} (N j : ℕ) (v d : α) :
    (Array.replicate N v).getD j d = if j < N then v else d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split_ifs <;> rfl

end FlowAllocationGames.UnitRanking.MC

-- ===== Res =====

namespace FlowAllocationGames.UnitRanking.MC

/-- A uniform bound on the cost of one tick when all integers have absolute value at most `V`. -/
def bnd (V : ℕ) : ℕ := (2 * (Nat.size V + 2) + 1) ^ 2

lemma bitSizeZ_le {z : ℤ} {V : ℕ} (h : z.natAbs ≤ V) : bitSizeZ z ≤ Nat.size V + 2 := by
  unfold bitSizeZ; have := Nat.size_le_size h; omega

lemma opCost_le {a b : ℤ} {V : ℕ} (ha : a.natAbs ≤ V) (hb : b.natAbs ≤ V) : opCost a b ≤ bnd V := by
  unfold opCost bnd
  have := bitSizeZ_le ha; have := bitSizeZ_le hb
  apply Nat.pow_le_pow_left; omega

lemma one_le_bnd (V : ℕ) : 1 ≤ bnd V := by
  unfold bnd; apply Nat.one_le_pow; omega

theorem HT.zadd' {a b : ℤ} {V B : ℕ} (ha : a.natAbs ≤ V) (hb : b.natAbs ≤ V) (hB : bnd V ≤ B) :
    HT (zadd a b) (fun r => r = a + b) 1 B := by
  show HT (tick (opCost a b) >>= fun _ => pure (a + b)) _ _ _
  exact HT.bind' (HT.tick' ((opCost_le ha hb).trans hB)) (fun _ _ => HT.pure' (P := fun r => r = a + b) rfl B)

theorem HT.zsub' {a b : ℤ} {V B : ℕ} (ha : a.natAbs ≤ V) (hb : b.natAbs ≤ V) (hB : bnd V ≤ B) :
    HT (zsub a b) (fun r => r = a - b) 1 B := by
  show HT (tick (opCost a b) >>= fun _ => pure (a - b)) _ _ _
  exact HT.bind' (HT.tick' ((opCost_le ha hb).trans hB)) (fun _ _ => HT.pure' (P := fun r => r = a - b) rfl B)

theorem HT.zmul' {a b : ℤ} {V B : ℕ} (ha : a.natAbs ≤ V) (hb : b.natAbs ≤ V) (hB : bnd V ≤ B) :
    HT (zmul a b) (fun r => r = a * b) 1 B := by
  show HT (tick (opCost a b) >>= fun _ => pure (a * b)) _ _ _
  exact HT.bind' (HT.tick' ((opCost_le ha hb).trans hB)) (fun _ _ => HT.pure' (P := fun r => r = a * b) rfl B)

theorem HT.zlt' {a b : ℤ} {V B : ℕ} (ha : a.natAbs ≤ V) (hb : b.natAbs ≤ V) (hB : bnd V ≤ B) :
    HT (zlt a b) (fun r => r = decide (a < b)) 1 B := by
  show HT (tick (opCost a b) >>= fun _ => pure (decide (a < b))) _ _ _
  exact HT.bind' (HT.tick' ((opCost_le ha hb).trans hB)) (fun _ _ => HT.pure' (P := fun r => r = decide (a < b)) rfl B)

/-- The residual arcs contributed by edge `j`. -/
def arcsOf (G : Net) (x : Array ℤ) (j : ℕ) : List ResArc :=
  (if x.getD j 0 < G.cap.getD j 0 then [⟨G.tl.getD j 0, G.hd.getD j 0, -1, j, true⟩] else []) ++
  (if 0 < x.getD j 0 then [⟨G.hd.getD j 0, G.tl.getD j 0, 1, j, false⟩] else [])

/-- The residual network as a list. -/
def resList (G : Net) (x : Array ℤ) : List ResArc := (List.range G.cap.size).flatMap (arcsOf G x)

theorem residualArcs_HT (G : Net) (x : Array ℤ) (V B : ℕ)
    (hx : ∀ j, (x.getD j 0).natAbs ≤ V) (hc : ∀ j, (G.cap.getD j 0).natAbs ≤ V)
    (hB : bnd V ≤ B) :
    HT (residualArcs G x) (fun r => r = resList G x) (G.cap.size * 3) B := by
  have h1 : 1 ≤ B := (one_le_bnd V).trans hB
  have h0 : (0 : ℤ).natAbs ≤ V := by simp
  unfold residualArcs
  refine HT.mono (T := (List.range G.cap.size).length * 3 + 0) (HT.bind' (HT.forIn_list (List.range G.cap.size) (#[] : Array ResArc) _
    (fun pre (s : Array ResArc) => s.toList = pre.flatMap (arcsOf G x)) 3 B (by simp) ?_) ?_) (fun a h => h)
    (by simp) le_rfl
  · intro pre j suf s _ hs
    refine HT.tick_bind_le (T := 2) h1 ?_ (by norm_num)
    refine HT.bind_le (T1 := 1) (T2 := 1) (HT.zlt' (hx j) (hc j) hB) ?_ (by norm_num)
    rintro d rfl
    dsimp only
    split <;>
    · refine HT.bind_le (T2 := 0) (HT.zlt' h0 (hx j) hB) ?_ (by norm_num)
      rintro d2 rfl
      split <;> refine HT.pure_le ⟨_, rfl, ?_⟩ <;> simp_all [arcsOf, List.flatMap_append]
  · intro s hs
    exact HT.pure' (by simp [resList, hs]) B

end FlowAllocationGames.UnitRanking.MC

-- ===== Karp =====

namespace FlowAllocationGames.UnitRanking.MC

def Bdd (D : Array (Option ℤ)) (K : ℕ) : Prop := ∀ v d, D.getD v none = some d → d.natAbs ≤ K

structure LayerRel (N : ℕ) (arcs : List ResArc) (D D' : Array (Option ℤ))
    (P : Array (Option ResArc)) : Prop where
  sizeD : D'.size = N
  sizeP : P.size = N
  pred : ∀ v d, D'.getD v none = some d → ∃ a ∈ arcs, a.dst = v ∧ P.getD v none = some a ∧
    ∃ d0, D.getD a.src none = some d0 ∧ d = d0 + a.cost
  relax : ∀ a ∈ arcs, ∀ d0, D.getD a.src none = some d0 →
    ∃ d, D'.getD a.dst none = some d ∧ d ≤ d0 + a.cost

lemma LayerRel.init (N : ℕ) (D : Array (Option ℤ)) :
    LayerRel N [] D (Array.replicate N none) (Array.replicate N none) where
  sizeD := by simp
  sizeP := by simp
  pred := by intro v d h; rw [getD_replicate] at h; split_ifs at h
  relax := by simp

lemma LayerRel.skip {N : ℕ} {pre : List ResArc} {D D' : Array (Option ℤ)} {P : Array (Option ResArc)}
    (h : LayerRel N pre D D' P) (a : ResArc) (ha : D.getD a.src none = none) :
    LayerRel N (pre ++ [a]) D D' P where
  sizeD := h.sizeD
  sizeP := h.sizeP
  pred := by
    intro v d hv
    obtain ⟨b, hb, h1⟩ := h.pred v d hv
    exact ⟨b, List.mem_append_left _ hb, h1⟩
  relax := by
    intro b hb d0 hd0
    rcases List.mem_append.1 hb with hb | hb
    · exact h.relax b hb d0 hd0
    · simp at hb; subst hb; rw [ha] at hd0; cases hd0

lemma LayerRel.keep {N : ℕ} {pre : List ResArc} {D D' : Array (Option ℤ)} {P : Array (Option ResArc)}
    (h : LayerRel N pre D D' P) (a : ResArc) (d cur : ℤ) (hd : D.getD a.src none = some d)
    (hc : D'.getD a.dst none = some cur) (hlt : ¬ d + a.cost < cur) :
    LayerRel N (pre ++ [a]) D D' P where
  sizeD := h.sizeD
  sizeP := h.sizeP
  pred := by
    intro v d hv
    obtain ⟨b, hb, h1⟩ := h.pred v d hv
    exact ⟨b, List.mem_append_left _ hb, h1⟩
  relax := by
    intro b hb d0 hd0
    rcases List.mem_append.1 hb with hb | hb
    · exact h.relax b hb d0 hd0
    · simp at hb; subst hb; rw [hd] at hd0; cases hd0
      exact ⟨cur, hc, by omega⟩

lemma LayerRel.set {N : ℕ} {pre : List ResArc} {D D' : Array (Option ℤ)} {P : Array (Option ResArc)}
    (h : LayerRel N pre D D' P) (a : ResArc) (d : ℤ) (hd : D.getD a.src none = some d)
    (hN : a.dst < N)
    (hc : D'.getD a.dst none = none ∨ ∃ cur, D'.getD a.dst none = some cur ∧ d + a.cost < cur) :
    LayerRel N (pre ++ [a]) D (D'.set! a.dst (some (d + a.cost))) (P.set! a.dst (some a)) where
  sizeD := by rw [size_set!]; exact h.sizeD
  sizeP := by rw [size_set!]; exact h.sizeP
  pred := by
    intro v e hv
    rw [getD_set!] at hv
    by_cases hv' : a.dst = v
    · subst hv'
      rw [if_pos ⟨rfl, by rw [h.sizeD]; exact hN⟩] at hv
      cases hv
      refine ⟨a, by simp, rfl, ?_, d, hd, rfl⟩
      rw [getD_set!, if_pos ⟨rfl, by rw [h.sizeP]; exact hN⟩]
    · rw [if_neg (fun h' => hv' h'.1)] at hv
      obtain ⟨b, hb, hbv, hP, h1⟩ := h.pred v e hv
      refine ⟨b, List.mem_append_left _ hb, hbv, ?_, h1⟩
      rw [getD_set!, if_neg (fun h' => hv' h'.1)]; exact hP
  relax := by
    intro b hb d0 hd0
    rw [getD_set!]
    by_cases hbd : a.dst = b.dst
    · rw [if_pos ⟨hbd, by rw [h.sizeD]; exact hN⟩]
      refine ⟨_, rfl, ?_⟩
      rcases List.mem_append.1 hb with hb | hb
      · obtain ⟨e, he, hle⟩ := h.relax b hb d0 hd0
        rcases hc with hc | ⟨cur, hc, hlt⟩
        · rw [← hbd, hc] at he; cases he
        · rw [← hbd, hc] at he; cases he; omega
      · simp at hb; subst hb; rw [hd] at hd0; cases hd0; exact le_rfl
    · rw [if_neg (fun h' => hbd h'.1)]
      rcases List.mem_append.1 hb with hb | hb
      · exact h.relax b hb d0 hd0
      · simp at hb; subst hb; exact absurd rfl hbd

lemma LayerRel.bdd {N K : ℕ} {arcs : List ResArc} {D D' : Array (Option ℤ)}
    {P : Array (Option ResArc)} (h : LayerRel N arcs D D' P) (hD : Bdd D K)
    (hc : ∀ a ∈ arcs, a.cost.natAbs ≤ 1) : Bdd D' (K + 1) := by
  intro v d hv
  obtain ⟨a, ha, -, -, d0, hd0, rfl⟩ := h.pred v d hv
  have h1 := hD _ _ hd0
  have h2 := hc a ha
  omega

theorem karpLayer_HT (N : ℕ) (arcs : List ResArc) (D : Array (Option ℤ)) (K V B : ℕ)
    (hD : Bdd D K) (harcs : ∀ a ∈ arcs, a.dst < N ∧ a.cost.natAbs ≤ 1) (hKV : K + 1 ≤ V)
    (hB : bnd V ≤ B) :
    HT (karpLayer N arcs D) (fun r => LayerRel N arcs D r.1 r.2) (arcs.length * 3) B := by
  have h1 : 1 ≤ B := (one_le_bnd V).trans hB
  unfold karpLayer
  refine HT.bind_le (T2 := 0) (HT.forIn_list arcs (Array.replicate N none, Array.replicate N none) _
    (fun pre (st : Array (Option ℤ) × Array (Option ResArc)) =>
      LayerRel N pre D st.1 st.2 ∧ Bdd st.1 (K + 1)) 3 B ⟨LayerRel.init N D, ?_⟩ ?_)
    (fun st hst => HT.pure_le hst.1) (by simp)
  · intro v d h; rw [getD_replicate] at h; split_ifs at h
  · rintro pre a suf ⟨D', P⟩ hl ⟨hrel, hbdd⟩
    have ha : a ∈ arcs := by rw [hl]; simp
    obtain ⟨hdst, hcost⟩ := harcs a ha
    have hcost' : a.cost.natAbs ≤ V := by omega
    refine HT.tick_bind_le (T := 2) h1 ?_ (by norm_num)
    dsimp only
    split
    · next hnone =>
      exact HT.pure_le ⟨_, rfl, hrel.skip a hnone, hbdd⟩
    · next d hsome =>
      have hdK : d.natAbs ≤ K := hD _ _ hsome
      refine HT.bind_le (T1 := 1) (T2 := 1) (HT.zadd' (V := V) (by omega) hcost' hB) ?_ (by norm_num)
      rintro cand rfl
      have hcand : (d + a.cost).natAbs ≤ V := by omega
      have hnew : Bdd (D'.set! a.dst (some (d + a.cost))) (K + 1) := by
        intro v e hv
        rw [getD_set!] at hv
        split_ifs at hv with hh
        · cases hv; omega
        · exact hbdd v e hv
      split
      · next hn =>
        exact HT.pure_le ⟨_, rfl, hrel.set a d hsome hdst (Or.inl hn), hnew⟩
      · next cur hc =>
        have hcur : cur.natAbs ≤ V := by have := hbdd _ _ hc; omega
        refine HT.bind_le (T2 := 0) (HT.zlt' hcand hcur hB) ?_ (by norm_num)
        rintro b rfl
        split
        · next hlt =>
          have hlt' : d + a.cost < cur := by simpa using hlt
          exact HT.pure_le ⟨_, rfl, hrel.set a d hsome hdst (Or.inr ⟨cur, hc, hlt'⟩), hnew⟩
        · next hlt =>
          have hlt' : ¬ d + a.cost < cur := by simpa using hlt
          exact HT.pure_le ⟨_, rfl, hrel.keep a d cur hsome hc hlt', hbdd⟩

abbrev Layers := Array (Array (Option ℤ) × Array (Option ResArc))

/-- `Dk L k` is the table `D_k`, `Pk L k` the predecessor array of layer `k`. -/
def Dk (L : Layers) (k : ℕ) : Array (Option ℤ) := (L.getD k default).1
def Pk (L : Layers) (k : ℕ) : Array (Option ResArc) := (L.getD k default).2

structure TableSpec (N : ℕ) (arcs : List ResArc) (L : Layers) : Prop where
  size : L.size = N + 1
  zero : Dk L 0 = Array.replicate N (some 0)
  rel : ∀ k < N, LayerRel N arcs (Dk L k) (Dk L (k + 1)) (Pk L (k + 1))
  bdd : ∀ k ≤ N, Bdd (Dk L k) k
  sizeD : ∀ k ≤ N, (Dk L k).size = N

theorem karpTable_HT (N : ℕ) (arcs : List ResArc) (V B : ℕ)
    (harcs : ∀ a ∈ arcs, a.dst < N ∧ a.cost.natAbs ≤ 1) (hNV : N ≤ V)
    (hB : bnd V ≤ B) :
    HT (karpTable N arcs) (TableSpec N arcs) (N * (1 + arcs.length * 3)) B := by
  have h1 : 1 ≤ B := (one_le_bnd V).trans hB
  unfold karpTable
  have hdef : ∀ (L : Layers) (x : Array (Option ℤ) × Array (Option ResArc)) (k : ℕ),
      (L.push x).getD k default = if k < L.size then L.getD k default else
        if k = L.size then x else default := fun L x k => getD_push L x k default
  refine HT.bind_le (T1 := (List.range N).length * (1 + arcs.length * 3)) (T2 := 0)
    (HT.forIn_list (List.range N) (Array.replicate N (some 0),
      (#[(Array.replicate N (some 0), Array.replicate N none)] : Layers)) _
    (fun pre (st : Array (Option ℤ) × Layers) =>
      st.2.size = pre.length + 1 ∧ st.1 = Dk st.2 pre.length ∧
      Dk st.2 0 = Array.replicate N (some 0) ∧
      (∀ k < pre.length, LayerRel N arcs (Dk st.2 k) (Dk st.2 (k + 1)) (Pk st.2 (k + 1))) ∧
      (∀ k ≤ pre.length, Bdd (Dk st.2 k) k) ∧ (∀ k ≤ pre.length, (Dk st.2 k).size = N))
    _ B ?_ ?_) (fun st hst => HT.pure_le ?_) (by simp)
  · refine ⟨rfl, rfl, rfl, by simp, ?_, ?_⟩
    · intro k hk; simp at hk; subst hk
      intro v d hv
      simp only [Dk] at hv
      have : (#[(Array.replicate N (some (0:ℤ)), Array.replicate N none)] : Layers).getD 0 default =
        (Array.replicate N (some 0), Array.replicate N none) := rfl
      rw [this, getD_replicate] at hv; split_ifs at hv; cases hv; simp
    · intro k hk; simp at hk; subst hk
      have : (#[(Array.replicate N (some (0:ℤ)), Array.replicate N none)] : Layers).getD 0 default =
        (Array.replicate N (some 0), Array.replicate N none) := rfl
      simp only [Dk]; rw [this]; simp
  · rintro pre i suf ⟨D, L⟩ hl ⟨hsz, hD, h0, hrel, hbdd, hsize⟩
    simp only at hsz hD h0 hrel hbdd hsize
    have hilt : pre.length < N := by
      have := congrArg List.length hl; simp at this; omega
    refine HT.tick_bind_le h1 ?_ (le_refl _)
    refine HT.bind_le (T2 := 0) (karpLayer_HT N arcs D pre.length V B ?_ harcs (by omega) hB) ?_
      (by simp)
    · rw [hD]; exact hbdd _ le_rfl
    rintro ⟨D', P'⟩ hrel'
    dsimp only
    refine HT.pure_le ⟨_, rfl, ?_⟩
    have hget : ∀ k ≤ pre.length, (L.push (D', P')).getD k default = L.getD k default := by
      intro k hk; rw [hdef, if_pos (by omega)]
    have hlast : (L.push (D', P')).getD (pre.length + 1) default = (D', P') := by
      rw [hdef, if_neg (by omega), if_pos (by omega)]
    simp only [List.length_append, List.length_singleton]
    refine ⟨by simp [hsz], ?_, ?_, ?_, ?_, ?_⟩
    · simp [Dk, hlast]
    · simp only [Dk] at h0 ⊢; rw [hget 0 (by omega)]; exact h0
    · intro k hk
      by_cases hk' : k < pre.length
      · have := hrel k hk'
        simp only [Dk, Pk] at this ⊢
        rw [hget k (by omega), hget (k+1) (by omega)]; exact this
      · have hk2 : k = pre.length := by omega
        subst hk2
        simp only [Dk, Pk] at hD ⊢
        rw [hget _ le_rfl, hlast, ← hD]; exact hrel'
    · intro k hk
      by_cases hk' : k ≤ pre.length
      · have := hbdd k hk'
        simp only [Dk] at this ⊢; rw [hget k hk']; exact this
      · have hk2 : k = pre.length + 1 := by omega
        subst hk2
        simp only [Dk]; rw [hlast]
        refine hrel'.bdd ?_ (fun a ha => (harcs a ha).2)
        rw [hD]; exact hbdd _ le_rfl
    · intro k hk
      by_cases hk' : k ≤ pre.length
      · have := hsize k hk'
        simp only [Dk] at this ⊢; rw [hget k hk']; exact this
      · have hk2 : k = pre.length + 1 := by omega
        subst hk2
        simp only [Dk]; rw [hlast]; exact hrel'.sizeD
  · obtain ⟨hsz, -, h0, hrel, hbdd, hsize⟩ := hst
    simp only [List.length_range] at *
    exact ⟨hsz, h0, hrel, hbdd, hsize⟩

end FlowAllocationGames.UnitRanking.MC

-- ===== Pot =====

namespace FlowAllocationGames.UnitRanking.MC

/-- The value of an optional integer, `0` if absent. -/
def oval (o : Option ℤ) : ℤ := o.getD 0

/-- Potentials from Karp's table, shifted by `λ`. -/
noncomputable def potK (N : ℕ) (L : Layers) (lam : ℚ) (v : ℕ) : ℚ :=
  let S := (Finset.range N).filter (fun k => ((Dk L k).getD v none).isSome)
  if h : S.Nonempty then S.inf' h (fun k => (oval ((Dk L k).getD v none) : ℚ) - k * lam) else 0

lemma potK_le (N : ℕ) (L : Layers) (lam : ℚ) (v k : ℕ) (hk : k < N) (d : ℤ)
    (hd : (Dk L k).getD v none = some d) : potK N L lam v ≤ d - k * lam := by
  unfold potK
  have hS : k ∈ (Finset.range N).filter (fun k => ((Dk L k).getD v none).isSome) := by
    simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨hk, by rw [hd]; rfl⟩
  rw [dif_pos ⟨k, hS⟩]
  have := Finset.inf'_le (fun k => (oval ((Dk L k).getD v none) : ℚ) - k * lam) hS
  simpa [oval, hd] using this

lemma potK_eq (N : ℕ) (L : Layers) (lam : ℚ) (v : ℕ) (hv : v < N)
    (h0 : Dk L 0 = Array.replicate N (some 0)) :
    ∃ k < N, ∃ d, (Dk L k).getD v none = some d ∧ potK N L lam v = d - k * lam := by
  unfold potK
  have hS : ((Finset.range N).filter (fun k => ((Dk L k).getD v none).isSome)).Nonempty := by
    refine ⟨0, ?_⟩
    simp [h0, getD_replicate, hv]
    omega
  rw [dif_pos hS]
  obtain ⟨k, hk, heq⟩ := Finset.exists_mem_eq_inf' hS
    (fun k => (oval ((Dk L k).getD v none) : ℚ) - k * lam)
  simp only [Finset.mem_filter, Finset.mem_range] at hk
  obtain ⟨hkN, hsome⟩ := hk
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hsome
  refine ⟨k, hkN, d, hd, ?_⟩
  rw [heq]; simp [oval, hd]

/-- Karp's potential lemma: if for every `v` with a finite `D_N[v]` some `k < N` has
`λ (N - k) ≤ D_N[v] - D_k[v]`, then the potentials make every reduced cost at least `λ`. -/
theorem potK_spec (N : ℕ) (arcs : List ResArc) (L : Layers) (hT : TableSpec N arcs L)
    (hsd : ∀ a ∈ arcs, a.src < N ∧ a.dst < N) (lam : ℚ)
    (hN : ∀ v < N, ∀ dNv, (Dk L N).getD v none = some dNv →
      ∃ k < N, ∃ dk, (Dk L k).getD v none = some dk ∧ lam * (N - k) ≤ dNv - dk) :
    ∀ a ∈ arcs, potK N L lam a.dst ≤ potK N L lam a.src + a.cost - lam := by
  intro a ha
  obtain ⟨hs, hd⟩ := hsd a ha
  obtain ⟨k, hk, d, hdk, hpot⟩ := potK_eq N L lam a.src hs hT.zero
  obtain ⟨e, he, hle⟩ := (hT.rel k hk).relax a ha d hdk
  rw [hpot]
  have hle' : (e : ℚ) ≤ d + a.cost := by exact_mod_cast hle
  by_cases hk1 : k + 1 < N
  · have := potK_le N L lam a.dst (k + 1) hk1 e he
    push_cast at this
    linarith
  · have hkN : k + 1 = N := by omega
    rw [hkN] at he
    obtain ⟨k', hk', dk, hdk', hlam⟩ := hN a.dst hd e he
    have := potK_le N L lam a.dst k' hk' dk hdk'
    have hkq : (k : ℚ) + 1 = N := by exact_mod_cast hkN
    have e1 : lam * ((N:ℚ) - k') = lam * k + lam - k' * lam := by rw [← hkq]; ring
    linarith

end FlowAllocationGames.UnitRanking.MC

-- ===== Cyc =====

namespace FlowAllocationGames.UnitRanking.MC

def cost (Q : List ResArc) : ℤ := (Q.map ResArc.cost).sum

def IsClosed (Q : List ResArc) : Prop := Q.map ResArc.dst = (Q.map ResArc.src).rotate 1

/-- What the extraction loop produces. -/
structure CycleCore (N : ℕ) (arcs : List ResArc) (L : Layers) (v0 : ℕ) (dN : ℤ)
    (Q : List ResArc) : Prop where
  ne : Q ≠ []
  mem : ∀ a ∈ Q, a ∈ arcs
  closed : IsClosed Q
  nodup : (Q.map ResArc.src).Nodup
  len : Q.length ≤ N
  bound : ∃ dr, (Dk L (N - Q.length)).getD v0 none = some dr ∧ cost Q ≤ dN - dr

lemma list_range_sum (f : ℕ → ℤ) (k : ℕ) : ((List.range k).map f).sum = ∑ i ∈ Finset.range k, f i := by
  rw [Finset.sum_range, ← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp

lemma getElem_rev_range_map {β : Type} (f : ℕ → β) (n s : ℕ) (hs : s < ((List.range n).reverse.map f).length) :
    ((List.range n).reverse.map f)[s] = f (n - 1 - s) := by
  simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range]

lemma take_rev_range_map {β : Type} (f : ℕ → β) (n k : ℕ) (hk : k ≤ n) :
    ((List.range n).reverse.map f).take k = (List.range k).map (fun s => f (n - 1 - s)) := by
  apply List.ext_getElem
  · simp; omega
  · intro s h1 h2
    rw [List.getElem_take, getElem_rev_range_map]
    simp

/-- Telescoping along the chain. -/
lemma chain_telescope (a : ℕ → ResArc) (d : ℕ → ℤ) (n : ℕ)
    (hd : ∀ t < n, d t = d (t + 1) + (a t).cost) :
    ∀ j ≤ n, d j = d n + ∑ t ∈ Finset.Ico j n, (a t).cost := by
  intro j hj
  induction h : n - j generalizing j with
  | zero => have : j = n := by omega
            subst this; simp
  | succ k ih =>
    have hjn : j < n := by omega
    rw [hd j hjn, ih (j + 1) (by omega) (by omega), Finset.sum_eq_sum_Ico_succ_bot hjn]
    ring

/-- Closing a cycle on a walk built backwards from Karp's predecessor arrays. -/
theorem close_cycle (N : ℕ) (arcs : List ResArc) (L : Layers) (hT : TableSpec N arcs L)
    (u : ℕ → ℕ) (a : ℕ → ResArc) (d : ℕ → ℤ) (n j : ℕ) (hnN : n ≤ N) (hjn : j < n)
    (hinj : ∀ t₁ t₂, t₁ < n → t₂ < n → u t₁ = u t₂ → t₁ = t₂)
    (ha : ∀ t < n, a t ∈ arcs ∧ (a t).dst = u t ∧ (a t).src = u (t + 1) ∧
      d t = d (t + 1) + (a t).cost)
    (hD : (Dk L (N - n)).getD (u n) none = some (d n)) (hcl : u n = u j) :
    CycleCore N arcs L (u 0) (d 0) ((List.range (n - j)).map (fun s => a (n - 1 - s))) := by
  set Q := (List.range (n - j)).map (fun s => a (n - 1 - s)) with hQ
  have hlen : Q.length = n - j := by simp [hQ]
  have hdst : Q.map ResArc.dst = (List.range (n - j)).map (fun s => u (n - 1 - s)) := by
    simp only [hQ, List.map_map]
    apply List.map_congr_left
    intro s hs; simp at hs
    exact (ha _ (by omega)).2.1
  have hsrc : Q.map ResArc.src = (List.range (n - j)).map (fun s => u (n - s)) := by
    simp only [hQ, List.map_map]
    apply List.map_congr_left
    intro s hs; simp at hs
    simp only [Function.comp]
    rw [(ha _ (by omega)).2.2.1]; congr 1; omega
  have hclosed : IsClosed Q := by
    unfold IsClosed
    rw [hdst, hsrc]
    apply List.ext_getElem
    · simp
    · intro s h1 h2
      simp only [List.length_map, List.length_range] at h1
      rw [List.getElem_rotate]
      simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
      by_cases hs : s + 1 < n - j
      · rw [Nat.mod_eq_of_lt hs]; congr 1; omega
      · have : (s + 1) % (n - j) = 0 := by
          have : s + 1 = n - j := by omega
          rw [this, Nat.mod_self]
        rw [this, Nat.sub_zero, hcl]; congr 1; omega
  have hnodup_dst : (Q.map ResArc.dst).Nodup := by
    rw [hdst]
    refine List.Nodup.map_on ?_ (List.nodup_range)
    intro s1 h1 s2 h2 heq
    simp at h1 h2
    have := hinj _ _ (by omega) (by omega) heq
    omega
  refine ⟨?_, ?_, hclosed, ?_, ?_, ?_⟩
  · rw [← List.length_pos_iff, hlen]; omega
  · intro b hb
    simp only [hQ, List.mem_map, List.mem_range] at hb
    obtain ⟨s, hs, rfl⟩ := hb
    exact (ha _ (by omega)).1
  · have := hnodup_dst
    rw [hclosed] at this
    exact List.nodup_rotate.1 this
  · rw [hlen]; omega
  · -- the cost bound
    have htel := chain_telescope a d n (fun t ht => (ha t ht).2.2.2)
    have hcost : cost Q = ∑ t ∈ Finset.Ico j n, (a t).cost := by
      unfold cost
      simp only [hQ, List.map_map]
      rw [show ((ResArc.cost ∘ fun s => a (n - 1 - s))) = fun s => (a (n - 1 - s)).cost from rfl,
        list_range_sum, Finset.sum_Ico_eq_sum_range]
      rw [← Finset.sum_range_reflect (fun s => (a (j + s)).cost) (n - j)]
      refine Finset.sum_congr rfl fun s hs => ?_
      simp at hs; congr 2; omega
    -- relax chain
    have hrel : ∀ s ≤ j, ∃ e, (Dk L (N - n + s)).getD (u (j - s)) none = some e ∧
        e ≤ d n + ∑ t ∈ Finset.Ico (j - s) j, (a t).cost := by
      intro s hs
      induction s with
      | zero => refine ⟨d n, ?_, by simp⟩; rw [Nat.sub_zero, Nat.add_zero, ← hcl]; exact hD
      | succ s ih =>
        obtain ⟨e, he, hle⟩ := ih (by omega)
        have hk : N - n + s < N := by omega
        obtain ⟨harc, hadst, hasrc, -⟩ := ha (j - s - 1) (by omega)
        have hsrc' : (a (j - s - 1)).src = u (j - s) := by rw [hasrc]; congr 1; omega
        obtain ⟨e', he', hle'⟩ := (hT.rel _ hk).relax _ harc e (by rw [hsrc']; exact he)
        refine ⟨e', ?_, ?_⟩
        · rw [hadst] at he'
          rw [show N - n + (s + 1) = N - n + s + 1 by omega, show j - (s + 1) = j - s - 1 by omega]
          exact he'
        · rw [show j - (s + 1) = j - s - 1 by omega,
            Finset.sum_eq_sum_Ico_succ_bot (show j - s - 1 < j by omega),
            show j - s - 1 + 1 = j - s by omega]
          linarith
    obtain ⟨dr, hdr, hle⟩ := hrel j le_rfl
    refine ⟨dr, ?_, ?_⟩
    · rw [hlen, show N - (n - j) = N - n + j by omega, ← Nat.sub_self j]
      simpa using hdr
    · have h1 := htel j hjn.le
      have h2 := htel 0 (Nat.zero_le _)
      have h3 : ∑ t ∈ Finset.Ico 0 n, (a t).cost =
          ∑ t ∈ Finset.Ico 0 j, (a t).cost + ∑ t ∈ Finset.Ico j n, (a t).cost :=
        (Finset.sum_Ico_consecutive _ (Nat.zero_le j) hjn.le).symm
      simp only [Nat.sub_self] at hle
      rw [hcost]
      linarith

end FlowAllocationGames.UnitRanking.MC

-- ===== MMC =====

namespace FlowAllocationGames.UnitRanking.MC

structure CycleSpec (N : ℕ) (arcs : List ResArc) (Q : List ResArc) : Prop where
  ne : Q ≠ []
  mem : ∀ a ∈ Q, a ∈ arcs
  closed : IsClosed Q
  nodup : (Q.map ResArc.src).Nodup
  len : Q.length ≤ N
  neg : cost Q < 0
  pot : ∃ π : ℕ → ℚ, ∀ a ∈ arcs, π a.dst ≤ π a.src + a.cost - (cost Q : ℚ) / Q.length

def MMCSpec (N : ℕ) (arcs : List ResArc) : Option (List ResArc) → Prop
  | none => ∃ π : ℕ → ℚ, ∀ a ∈ arcs, π a.dst ≤ π a.src + a.cost
  | some Q => CycleSpec N arcs Q

lemma mem_resList {G : Net} {x : Array ℤ} {a : ResArc} :
    a ∈ resList G x ↔ a.edge < G.cap.size ∧ a ∈ arcsOf G x a.edge := by
  unfold resList
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨j, hj, ha⟩
    have : a.edge = j := by
      unfold arcsOf at ha; split_ifs at ha <;> simp at ha <;> rcases ha with rfl | rfl <;> rfl
    subst this; exact ⟨hj, ha⟩
  · rintro ⟨h1, h2⟩; exact ⟨_, h1, h2⟩

lemma resList_cost {G : Net} {x : Array ℤ} {a : ResArc} (h : a ∈ resList G x) :
    a.cost = -1 ∨ a.cost = 1 := by
  unfold resList at h
  simp only [List.mem_flatMap, List.mem_range] at h
  obtain ⟨j, -, h⟩ := h
  unfold arcsOf at h
  split_ifs at h <;> simp at h <;> rcases h with rfl | rfl <;> simp

lemma resList_length (G : Net) (x : Array ℤ) : (resList G x).length ≤ 2 * G.cap.size := by
  unfold resList
  rw [List.length_flatMap]
  have : ∀ j, (arcsOf G x j).length ≤ 2 := by
    intro j; unfold arcsOf; split_ifs <;> simp
  calc ((List.range G.cap.size).map (fun j => (arcsOf G x j).length)).sum
      ≤ ((List.range G.cap.size).map (fun _ => 2)).sum := List.sum_le_sum (fun j _ => this j)
    _ = 2 * G.cap.size := by simp [mul_comm]

lemma range_split {N i : ℕ} {pre suf : List ℕ} (h : List.range N = pre ++ i :: suf) :
    i = pre.length ∧ i < N := by
  have hlen : pre.length < N := by
    have := congrArg List.length h; simp at this; omega
  have := congrArg (fun l => l[pre.length]?) h
  simp only [List.getElem?_range hlen] at this
  rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at this
  simp at this
  exact ⟨this.symm, this ▸ hlen⟩

/-- `a/b ≤ c/d ≤ e/f` with positive denominators gives `a/b ≤ e/f`. -/
lemma frac_trans {a b c d e f : ℤ} (hd : 0 < d) (h1 : a * d ≤ c * b) (h2 : c * f ≤ e * d)
    (hb : 0 < b) (hf : 0 < f) : a * f ≤ e * b := by
  have : a * f * d ≤ e * b * d := by nlinarith
  exact le_of_mul_le_mul_right this hd

def WorstInv (N : ℕ) (L : Layers) (v : ℕ) (dN : ℤ) (pre : List ℕ) : Option (ℤ × ℤ) → Prop
  | none => ∀ k ∈ pre, (Dk L k).getD v none = none
  | some (p, q) => 0 < q ∧ q ≤ N ∧ p.natAbs ≤ 2 * N ∧
      (∃ k ∈ pre, ∃ dk, (Dk L k).getD v none = some dk ∧ p = dN - dk ∧ q = ((N - k : ℕ) : ℤ)) ∧
      ∀ k ∈ pre, ∀ dk, (Dk L k).getD v none = some dk → (dN - dk) * q ≤ p * ((N - k : ℕ) : ℤ)

def WorstFull (N : ℕ) (L : Layers) (v : ℕ) (dN p q : ℤ) : Prop :=
  (∃ k < N, ∃ dk, (Dk L k).getD v none = some dk ∧ p = dN - dk ∧ q = ((N - k : ℕ) : ℤ)) ∧
  ∀ k < N, ∀ dk, (Dk L k).getD v none = some dk → (dN - dk) * q ≤ p * ((N - k : ℕ) : ℤ)

def BestInv (N : ℕ) (L : Layers) (pre : List ℕ) : Option (ℤ × ℤ × ℕ) → Prop
  | none => ∀ v ∈ pre, (Dk L N).getD v none = none
  | some (p, q, w) => w < N ∧ 0 < q ∧ q ≤ N ∧ p.natAbs ≤ 2 * N ∧
      (∃ dN, (Dk L N).getD w none = some dN ∧ WorstFull N L w dN p q) ∧
      ∀ v ∈ pre, ∀ dNv, (Dk L N).getD v none = some dNv →
        ∃ k < N, ∃ dk, (Dk L k).getD v none = some dk ∧ p * ((N - k : ℕ) : ℤ) ≤ (dNv - dk) * q

def ExtInv (N : ℕ) (arcs : List ResArc) (L : Layers) (w : ℕ) (dN : ℤ) (pre : List ℕ)
    (st : ℕ × List ℕ × List ResArc × Option (List ResArc)) : Prop :=
  match st.2.2.2 with
  | none => ∃ (u : ℕ → ℕ) (a : ℕ → ResArc) (d : ℕ → ℤ), u 0 = w ∧ d 0 = dN ∧
      st.1 = u pre.length ∧ st.2.1 = (List.range (pre.length + 1)).reverse.map u ∧
      st.2.2.1 = (List.range pre.length).reverse.map a ∧
      (∀ t₁ t₂, t₁ ≤ pre.length → t₂ ≤ pre.length → u t₁ = u t₂ → t₁ = t₂) ∧
      (∀ t ≤ pre.length, u t < N) ∧
      (∀ t ≤ pre.length, (Dk L (N - t)).getD (u t) none = some (d t)) ∧
      ∀ t < pre.length, a t ∈ arcs ∧ (a t).dst = u t ∧ (a t).src = u (t + 1) ∧
        d t = d (t + 1) + (a t).cost
  | some Q => CycleCore N arcs L w dN Q

lemma rev_range_succ_map {β : Type} (f : ℕ → β) (n : ℕ) :
    (List.range (n + 1)).reverse.map f = f n :: (List.range n).reverse.map f := by
  simp [List.range_succ]

theorem tick_loop_HT {γ : Type} (l : List γ) {B : ℕ} (h1 : 1 ≤ B) :
    HT (forIn l PUnit.unit (fun _ (_ : PUnit) => do
      tick 1
      pure (ForInStep.yield PUnit.unit)) : StateM Cost PUnit) (fun _ => True) l.length B := by
  have := HT.forIn_list l PUnit.unit (fun _ (_ : PUnit) => (do
      tick 1
      pure (ForInStep.yield PUnit.unit) : StateM Cost (ForInStep PUnit))) (fun _ _ => True) 1 B
    trivial (fun _ _ _ _ _ _ => HT.tick_bind_le (T := 0) h1
      (HT.pure_le (P := fun r => ∃ b', r = ForInStep.yield b' ∧ True) ⟨PUnit.unit, rfl, trivial⟩)
      le_rfl)
  simpa using this

def TMMC (M N : ℕ) : ℕ := M * 3 + N * (1 + 2 * M * 3) + (N * (1 + N * 5 + 3) + (1 + N * (1 + N)))

theorem minMeanCycle_HT (G : Net) (x : Array ℤ) (V B : ℕ)
    (hx : ∀ j, (x.getD j 0).natAbs ≤ V) (hc : ∀ j, (G.cap.getD j 0).natAbs ≤ V)
    (hsd : ∀ a ∈ resList G x, a.src < G.N ∧ a.dst < G.N)
    (hNV : 2 * G.N * G.N + 2 * G.N ≤ V) (hB : bnd V ≤ B) :
    HT (minMeanCycle G x) (MMCSpec G.N (resList G x)) (TMMC G.cap.size G.N) B := by
  have h1 : 1 ≤ B := (one_le_bnd V).trans hB
  have harcs : ∀ a ∈ resList G x, a.dst < G.N ∧ a.cost.natAbs ≤ 1 := fun a ha =>
    ⟨(hsd a ha).2, by rcases resList_cost ha with h | h <;> rw [h] <;> rfl⟩
  unfold minMeanCycle
  dsimp only
  refine HT.bind_le (T2 := G.N * (1 + 2 * G.cap.size * 3) + (G.N * (1 + G.N * 5 + 3) +
    (1 + G.N * (1 + G.N)))) (residualArcs_HT G x V B hx hc hB) ?_ (by unfold TMMC; omega)
  rintro arcs rfl
  refine HT.bind_le (karpTable_HT G.N (resList G x) V B harcs (by nlinarith) hB) ?_
    (T2 := G.N * (1 + G.N * 5 + 3) + (1 + G.N * (1 + G.N))) ?_
  rotate_left
  · have := resList_length G x
    have : G.N * (1 + (resList G x).length * 3) ≤ G.N * (1 + 2 * G.cap.size * 3) := by
      apply Nat.mul_le_mul_left; omega
    omega
  rintro L hL
  have hbN : Bdd (Dk L G.N) G.N := hL.bdd G.N le_rfl
  have hbk : ∀ k ≤ G.N, Bdd (Dk L k) G.N := fun k hk v d h => (hL.bdd k hk v d h).trans hk
  have h2N : 2 * G.N ≤ V := by nlinarith
  refine HT.bind_le (T2 := 1 + G.N * (1 + G.N))
    (HT.forIn_list (List.range G.N) none _ (BestInv G.N L) (1 + G.N * 5 + 3) B
    (by intro v hv; simp at hv) ?_) ?_ (by simp)
  · -- one step of the outer loop
    rintro pre v suf best hl hbest
    obtain ⟨hvpre, hvN⟩ := range_split hl
    refine HT.tick_bind_le (T := G.N * 5 + 3) h1 ?_ (by omega)
    split
    · next hnone =>
      refine HT.pure_le ⟨_, rfl, ?_⟩
      match best, hbest with
      | none, hbest =>
        intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact hbest w hw
        · simp at hw; subst hw; exact hnone
      | some (p, q, w), ⟨hw, hq, hqN, hpN, hdN, hall⟩ =>
        refine ⟨hw, hq, hqN, hpN, hdN, ?_⟩
        intro v' hv' dNv hdNv
        rcases List.mem_append.1 hv' with hv' | hv'
        · exact hall v' hv' dNv hdNv
        · simp at hv'; subst hv'; simp only [Dk] at hdNv; rw [hnone] at hdNv; cases hdNv
    · next dN hdN =>
      have hdN' : (Dk L G.N).getD v none = some dN := hdN
      have hdNb : dN.natAbs ≤ G.N := hbN v dN hdN'
      refine HT.bind_le (T2 := 3) (HT.forIn_list (List.range G.N) none _ (WorstInv G.N L v dN) 5 B
        (by intro k hk; simp at hk) ?_) ?_ (by simp)
      · rintro pre' k suf' w hl' hw
        obtain ⟨hkpre, hkN⟩ := range_split hl'
        refine HT.tick_bind_le (T := 4) h1 ?_ (by omega)
        split
        · next hknone =>
          have hknone' : (Dk L k).getD v none = none := hknone
          refine HT.pure_le ⟨_, rfl, ?_⟩
          obtain _ | ⟨p, q⟩ := w
          · intro k' hk'
            rcases List.mem_append.1 hk' with hk' | hk'
            · exact hw k' hk'
            · simp at hk'; subst hk'; exact hknone'
          · obtain ⟨hq, hqN, hpN, ⟨k0, hk0, hwit⟩, hall⟩ := hw
            refine ⟨hq, hqN, hpN, ⟨k0, List.mem_append_left _ hk0, hwit⟩, ?_⟩
            intro k' hk' dk hdk
            rcases List.mem_append.1 hk' with hk' | hk'
            · exact hall k' hk' dk hdk
            · simp at hk'; subst hk'; rw [hknone'] at hdk; cases hdk
        · next dk hdk =>
          have hdk' : (Dk L k).getD v none = some dk := hdk
          have hdkb : dk.natAbs ≤ G.N := hbk k hkN.le v dk hdk'
          refine HT.bind_le (T2 := 3) (HT.zsub' (V := V) (by omega) (by omega) hB) ?_ (by omega)
          rintro num rfl
          have hnum : (dN - dk).natAbs ≤ 2 * G.N := by omega
          have hden : (0 : ℤ) < ((G.N - k : ℕ) : ℤ) := by omega
          have hdenN : ((G.N - k : ℕ) : ℤ) ≤ G.N := by omega
          obtain _ | ⟨p, q⟩ := w
          · dsimp only
            refine HT.pure_le ⟨_, rfl, hden, hdenN, hnum, ⟨k, by simp, dk, hdk', rfl, rfl⟩, ?_⟩
            intro k' hk' dk2 hdk2
            rcases List.mem_append.1 hk' with hk' | hk'
            · rw [hw k' hk'] at hdk2; cases hdk2
            · simp at hk'; subst hk'; rw [hdk'] at hdk2; cases hdk2; exact le_rfl
          · obtain ⟨hq, hqN, hpN, ⟨k0, hk0, hwit⟩, hall⟩ := hw
            dsimp only
            have hpd : (p * ((G.N - k : ℕ) : ℤ)).natAbs ≤ V := by
              rw [Int.natAbs_mul]; have : ((G.N - k : ℕ) : ℤ).natAbs ≤ G.N := by omega
              calc p.natAbs * _ ≤ (2 * G.N) * G.N := Nat.mul_le_mul hpN this
                _ ≤ V := by nlinarith
            have hnq : ((dN - dk) * q).natAbs ≤ V := by
              rw [Int.natAbs_mul]; have : q.natAbs ≤ G.N := by omega
              calc _ ≤ (2 * G.N) * G.N := Nat.mul_le_mul hnum this
                _ ≤ V := by nlinarith
            refine HT.bind_le (T2 := 2) (HT.zmul' (V := V) (by omega) (by omega) hB) ?_ (by omega)
            rintro l rfl
            refine HT.bind_le (T2 := 1) (HT.zmul' (V := V) (by omega) (by omega) hB) ?_ (by omega)
            rintro r rfl
            refine HT.bind_le (T2 := 0) (HT.zlt' hpd hnq hB) ?_ (by omega)
            rintro b rfl
            split
            · next hlt =>
              have hlt' : p * ((G.N - k : ℕ) : ℤ) < (dN - dk) * q := by simpa using hlt
              refine HT.pure_le ⟨_, rfl, hden, hdenN, hnum, ⟨k, by simp, dk, hdk', rfl, rfl⟩, ?_⟩
              intro k' hk' dk2 hdk2
              rcases List.mem_append.1 hk' with hk' | hk'
              · have hk'N : k' < G.N := by
                  have : k' ∈ List.range G.N := by rw [hl']; simp [hk']
                  simpa using this
                have h2 := hall k' hk' dk2 hdk2
                exact frac_trans hq h2 hlt'.le (by omega) hden
              · simp at hk'; subst hk'; rw [hdk'] at hdk2; cases hdk2; exact le_rfl
            · next hlt =>
              have hlt' : ¬ p * ((G.N - k : ℕ) : ℤ) < (dN - dk) * q := by simpa using hlt
              refine HT.pure_le ⟨_, rfl, hq, hqN, hpN, ⟨k0, List.mem_append_left _ hk0, hwit⟩, ?_⟩
              intro k' hk' dk2 hdk2
              rcases List.mem_append.1 hk' with hk' | hk'
              · exact hall k' hk' dk2 hdk2
              · simp at hk'; subst hk'; rw [hdk'] at hdk2; cases hdk2; push_neg at hlt'; exact hlt'
      · intro w hw
        obtain _ | ⟨pw, qw⟩ := w
        · exfalso
          have h0 := hw 0 (by simp; omega)
          rw [hL.zero, getD_replicate, if_pos hvN] at h0
          cases h0
        · obtain ⟨hq, hqN, hpN, ⟨k0, hk0, dk0, hdk0, hp0, hq0⟩, hall⟩ := hw
          have hk0N : k0 < G.N := by simpa using hk0
          have hfull : WorstFull G.N L v dN pw qw :=
            ⟨⟨k0, hk0N, dk0, hdk0, hp0, hq0⟩, fun k hk => hall k (by simpa using hk)⟩
          have hvself : pw * ((G.N - k0 : ℕ) : ℤ) ≤ (dN - dk0) * qw := by
            rw [← hp0, ← hq0, mul_comm]
          dsimp only
          obtain _ | ⟨p', q', w'⟩ := best
          · dsimp only
            refine HT.pure_le ⟨_, rfl, hvN, hq, hqN, hpN, ⟨dN, hdN', hfull⟩, ?_⟩
            intro v' hv' dNv hdNv
            rcases List.mem_append.1 hv' with hv' | hv'
            · rw [hbest v' hv'] at hdNv; cases hdNv
            · simp at hv'; subst hv'; rw [hdN'] at hdNv; cases hdNv
              exact ⟨k0, hk0N, dk0, hdk0, hvself⟩
          · obtain ⟨hw', hq', hqN', hpN', hdN2, hall'⟩ := hbest
            dsimp only
            have hb1 : (pw * q').natAbs ≤ V := by
              rw [Int.natAbs_mul]; have : q'.natAbs ≤ G.N := by omega
              calc _ ≤ (2 * G.N) * G.N := Nat.mul_le_mul hpN this
                _ ≤ V := by nlinarith
            have hb2 : (p' * qw).natAbs ≤ V := by
              rw [Int.natAbs_mul]; have : qw.natAbs ≤ G.N := by omega
              calc _ ≤ (2 * G.N) * G.N := Nat.mul_le_mul hpN' this
                _ ≤ V := by nlinarith
            refine HT.bind_le (T2 := 2) (HT.zmul' (V := V) (by omega) (by omega) hB) ?_ (by omega)
            rintro l rfl
            refine HT.bind_le (T2 := 1) (HT.zmul' (V := V) (by omega) (by omega) hB) ?_ (by omega)
            rintro r rfl
            refine HT.bind_le (T2 := 0) (HT.zlt' hb1 hb2 hB) ?_ (by omega)
            rintro b rfl
            split
            · next hlt =>
              have hlt' : pw * q' < p' * qw := by simpa using hlt
              refine HT.pure_le ⟨_, rfl, hvN, hq, hqN, hpN, ⟨dN, hdN', hfull⟩, ?_⟩
              intro v' hv' dNv hdNv
              rcases List.mem_append.1 hv' with hv' | hv'
              · obtain ⟨k, hk, dk, hdk, hle⟩ := hall' v' hv' dNv hdNv
                refine ⟨k, hk, dk, hdk, ?_⟩
                exact frac_trans hq' (by linarith) hle hq (by omega)
              · simp at hv'; subst hv'; rw [hdN'] at hdNv; cases hdNv
                exact ⟨k0, hk0N, dk0, hdk0, hvself⟩
            · next hlt =>
              have hlt' : ¬ pw * q' < p' * qw := by simpa using hlt
              refine HT.pure_le ⟨_, rfl, hw', hq', hqN', hpN', hdN2, ?_⟩
              intro v' hv' dNv hdNv
              rcases List.mem_append.1 hv' with hv' | hv'
              · exact hall' v' hv' dNv hdNv
              · simp at hv'; subst hv'; rw [hdN'] at hdNv; cases hdNv
                refine ⟨k0, hk0N, dk0, hdk0, ?_⟩
                push_neg at hlt'
                exact frac_trans hq hlt' hvself hq' (by omega)
  · intro best hbest
    have hsd' : ∀ a ∈ resList G x, a.src < G.N ∧ a.dst < G.N := hsd
    obtain _ | ⟨p, q, w⟩ := best
    · -- no `D_N` entry is finite: potential with `λ = 0`
      refine HT.pure_le ?_
      refine ⟨potK G.N L 0, fun a ha => ?_⟩
      have := potK_spec G.N (resList G x) L hL hsd' 0 (fun v hv dNv hdNv => by
        rw [hbest v (by simpa using hv)] at hdNv; cases hdNv) a ha
      simpa using this
    · obtain ⟨hw, hq, hqN, hpN, ⟨dN, hdN, hfull⟩, hall⟩ := hbest
      dsimp only
      refine HT.bind_le (T2 := G.N * (1 + G.N)) (HT.zlt' (V := V) (by omega) (by simp) hB) ?_
        (by omega)
      rintro b rfl
      split
      · next hge =>
        have hp : 0 ≤ p := by simpa using hge
        refine HT.pure_le ?_
        refine ⟨potK G.N L 0, fun a ha => ?_⟩
        have := potK_spec G.N (resList G x) L hL hsd' 0 (fun v hv dNv hdNv => by
          obtain ⟨k, hk, dk, hdk, hle⟩ := hall v (by simpa using hv) dNv hdNv
          refine ⟨k, hk, dk, hdk, ?_⟩
          have : (0 : ℤ) ≤ dNv - dk := by
            by_contra hneg; push_neg at hneg
            have : (0 : ℤ) ≤ p * ((G.N - k : ℕ) : ℤ) := mul_nonneg hp (by omega)
            nlinarith
          simp only [zero_mul]; exact_mod_cast this) a ha
        simpa using this
      · next hlt =>
        have hp : p < 0 := by simpa using hlt
        refine HT.bind_le (T2 := 0) (HT.forIn_list (List.range G.N) (w, [w], [], none) _
          (ExtInv G.N (resList G x) L w dN) (1 + G.N) B ?_ ?_) ?_ (by simp)
        · refine ⟨fun _ => w, fun _ => default, fun _ => dN, rfl, rfl, rfl, by simp, by simp,
            fun t₁ t₂ h₁ h₂ _ => by simp at h₁ h₂; omega, fun t _ => hw, ?_, fun t ht => by simp at ht⟩
          intro t ht; simp at ht; subst ht; simpa using hdN
        · rintro pre i suf ⟨cur, visited, walk, cycle⟩ hl hinv
          obtain ⟨hipre, hiN⟩ := range_split hl
          refine HT.tick_bind_le (T := G.N) h1 ?_ (by omega)
          obtain _ | Q := cycle
          · obtain ⟨u, a, d, hu0, hd0, hcur, hvis, hwalk, hinj, huN, hD, hch⟩ := hinv
            simp only at hcur hvis hwalk
            rw [← hipre] at hcur hvis hwalk hinj huN hD hch
            subst hcur hvis hwalk
            have hk : G.N - i - 1 < G.N := by omega
            have hrel := hL.rel (G.N - i - 1) hk
            rw [show G.N - i - 1 + 1 = G.N - i by omega] at hrel
            obtain ⟨b, hb, hbdst, hP, d0, hd0', hdi⟩ := hrel.pred (u i) (d i) (hD i le_rfl)
            have hbsrc : b.src < G.N := (hsd' b hb).1
            simp only [Option.isNone_none, if_true]
            have hP' : (L.getD (G.N - i) default).2.getD (u i) none = some b := hP
            rw [hP']
            dsimp only
            refine HT.bind_le (T1 := ((List.range (i + 1)).reverse.map u).length) (T2 := 0)
              (tick_loop_HT _ h1) ?_ (by simp; omega)
            intro _ _
            -- the extended chain
            set u' : ℕ → ℕ := fun t => if t ≤ i then u t else b.src with hu'
            set a' : ℕ → ResArc := fun t => if t < i then a t else b with ha'
            set d' : ℕ → ℤ := fun t => if t ≤ i then d t else d0 with hd'
            have hwalk' : b :: (List.range i).reverse.map a = (List.range (i + 1)).reverse.map a' := by
              rw [rev_range_succ_map]
              congr 1
              · simp [ha']
              · apply List.map_congr_left; intro t ht; simp at ht; simp [ha', ht]
            have hch' : ∀ t < i + 1, a' t ∈ resList G x ∧ (a' t).dst = u' t ∧
                (a' t).src = u' (t + 1) ∧ d' t = d' (t + 1) + (a' t).cost := by
              intro t ht
              by_cases hti : t < i
              · obtain ⟨h1, h2, h3, h4⟩ := hch t hti
                simp only [ha', hu', hd', if_pos hti, if_pos hti.le, if_pos (show t + 1 ≤ i by omega)]
                exact ⟨h1, h2, h3, h4⟩
              · have : t = i := by omega
                subst this
                simp only [ha', hu', hd', lt_irrefl, if_false, le_refl, if_true,
                  show ¬ (t + 1 ≤ t) by omega]
                exact ⟨hb, hbdst, by first | trivial | rfl, hdi⟩
            have hD' : ∀ t ≤ i + 1, (Dk L (G.N - t)).getD (u' t) none = some (d' t) := by
              intro t ht
              by_cases hti : t ≤ i
              · simp only [hu', hd', if_pos hti]; exact hD t hti
              · have : t = i + 1 := by omega
                subst this
                simp only [hu', hd', show ¬ (i + 1 ≤ i) by omega, if_false]
                rw [show G.N - (i + 1) = G.N - i - 1 by omega]; exact hd0'
            split
            · next hfound =>
              refine HT.pure_le ⟨_, rfl, ?_⟩
              show CycleCore G.N (resList G x) L w dN _
              set idx := List.idxOf b.src ((List.range (i + 1)).reverse.map u) with hidx
              have hlen : ((List.range (i + 1)).reverse.map u).length = i + 1 := by simp
              have hidx' : idx ≤ i := by omega
              have hget := List.getElem_idxOf hfound
              rw [getElem_rev_range_map] at hget
              have hcl : u' (i + 1) = u' (i - idx) := by
                simp only [hu', show ¬ (i + 1 ≤ i) by omega, if_false, show i - idx ≤ i by omega,
                  if_true]
                rw [← hget, hidx]; congr 1 <;> omega
              have hcc := close_cycle G.N (resList G x) L hL u' a' d' (i + 1) (i - idx) (by omega)
                (by omega) (fun t₁ t₂ h₁ h₂ he => by
                  simp only [hu', show t₁ ≤ i by omega, show t₂ ≤ i by omega, if_true] at he
                  exact hinj t₁ t₂ (by omega) (by omega) he) hch' (hD' (i + 1) le_rfl) hcl
              have hu0' : u' 0 = w := by simp [hu', hu0]
              have hd0'' : d' 0 = dN := by simp [hd', hd0]
              rw [hu0', hd0''] at hcc
              rw [hwalk', take_rev_range_map _ _ _ (by omega)]
              convert hcc using 2
              congr 1; omega
            · next hnf =>
              refine HT.pure_le ⟨_, rfl, ?_⟩
              simp only [ExtInv]
              have hlenp : (pre ++ [i]).length = i + 1 := by simp [hipre]
              rw [hlenp]
              refine ⟨u', a', d', by simp [hu', hu0], by simp [hd', hd0], ?_, ?_, ?_, ?_, ?_, hD', hch'⟩
              · simp [hu']
              · have hmc : (List.range i).map u' = (List.range i).map u := by
                  apply List.map_congr_left; intro t ht; simp at ht; simp [hu', show t ≤ i by omega]
                simp only [List.range_succ, List.map_append, List.reverse_append, List.map_cons,
                  List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
                  List.singleton_append, List.cons_append, List.map_reverse, hmc] at *
                simp [hu']
              · exact hwalk'
              · intro t₁ t₂ h₁ h₂ he
                have hmem : ∀ t ≤ i, u t ∈ (List.range (i + 1)).reverse.map u := fun t ht => by
                  simp only [List.mem_map, List.mem_reverse, List.mem_range]; exact ⟨t, by omega, rfl⟩
                have hnot : b.src ∉ (List.range (i + 1)).reverse.map u := by
                  intro hm; exact hnf (List.idxOf_lt_length_of_mem hm)
                by_cases ht1 : t₁ ≤ i <;> by_cases ht2 : t₂ ≤ i
                · simp only [hu', if_pos ht1, if_pos ht2] at he; exact hinj t₁ t₂ ht1 ht2 he
                · simp only [hu', if_pos ht1, if_neg ht2] at he
                  exact absurd (he ▸ hmem t₁ ht1) hnot
                · simp only [hu', if_neg ht1, if_pos ht2] at he
                  exact absurd (he.symm ▸ hmem t₂ ht2) hnot
                · omega
              · intro t ht
                by_cases hti : t ≤ i
                · simp only [hu', if_pos hti]; exact huN t hti
                · simp only [hu', if_neg hti]; exact hbsrc
          · simp only [Option.isNone_some, Bool.false_eq_true, if_false]
            exact HT.pure_le ⟨_, rfl, hinv⟩
        · rintro ⟨cur, visited, walk, cycle⟩ hst
          refine HT.pure_le ?_
          obtain _ | Q := cycle
          · exfalso
            obtain ⟨u, a, d, -, -, -, -, -, hinj, huN, -, -⟩ := hst
            simp only [List.length_range] at hinj huN
            have := Finset.card_le_card_of_injOn u (s := Finset.range (G.N + 1))
              (t := Finset.range G.N) (fun t ht => by
                simp only [Finset.coe_range, Set.mem_Iio] at ht ⊢; exact huN t (by omega))
              (fun t₁ h₁ t₂ h₂ he => by
                simp only [Finset.coe_range, Set.mem_Iio] at h₁ h₂
                exact hinj t₁ t₂ (by omega) (by omega) he)
            simp at this
          · obtain ⟨hne, hmem, hcl, hnd, hlen, dr, hdr, hcost⟩ := hst
            have hL1 : 1 ≤ Q.length := List.length_pos_iff.2 hne
            have hk : G.N - Q.length < G.N := by omega
            have h2 := hfull.2 _ hk dr hdr
            rw [show G.N - (G.N - Q.length) = Q.length by omega] at h2
            have hcq : cost Q * q ≤ p * Q.length := by nlinarith
            have hneg : cost Q < 0 := by
              by_contra hc; push_neg at hc
              have : (0 : ℤ) ≤ cost Q * q := mul_nonneg hc hq.le
              have : p * (Q.length : ℤ) < 0 := mul_neg_of_neg_of_pos hp (by omega)
              omega
            refine ⟨hne, hmem, hcl, hnd, hlen, hneg, potK G.N L ((p : ℚ) / q), fun a ha => ?_⟩
            have hqQ : (0 : ℚ) < q := by exact_mod_cast hq
            have := potK_spec G.N (resList G x) L hL hsd' ((p : ℚ) / q) (fun v hv dNv hdNv => by
              obtain ⟨k, hk, dk, hdk, hle⟩ := hall v (by simpa using hv) dNv hdNv
              refine ⟨k, hk, dk, hdk, ?_⟩
              have hle' : (p : ℚ) * ((G.N - k : ℕ) : ℤ) ≤ ((dNv : ℚ) - dk) * q := by
                exact_mod_cast hle
              have hcast : (((G.N - k : ℕ) : ℤ) : ℚ) = (G.N : ℚ) - k := by
                push_cast [Nat.cast_sub hk.le]; ring
              rw [hcast] at hle'
              rw [div_mul_eq_mul_div, div_le_iff₀ hqQ]
              linarith) a ha
            have hLq : (0 : ℚ) < Q.length := by exact_mod_cast hL1
            have hmean : (cost Q : ℚ) / Q.length ≤ (p : ℚ) / q := by
              rw [div_le_div_iff₀ hLq hqQ]
              exact_mod_cast hcq
            linarith

end FlowAllocationGames.UnitRanking.MC

-- ===== Cancel =====

namespace FlowAllocationGames.UnitRanking.MC

/-- Residual capacity of an arc. -/
def resCap (G : Net) (x : Array ℤ) (a : ResArc) : ℤ :=
  if a.fwd then G.cap.getD a.edge 0 - x.getD a.edge 0 else x.getD a.edge 0

/-- Net direction of edge `j` in the arc list. -/
def dirSum (Q : List ResArc) (j : ℕ) : ℤ :=
  (Q.map (fun a => if a.edge = j then (if a.fwd then (1 : ℤ) else -1) else 0)).sum

lemma arc_of_mem {G : Net} {x : Array ℤ} {a : ResArc} (h : a ∈ resList G x) :
    a.edge < G.cap.size ∧
    ((a.fwd = true ∧ x.getD a.edge 0 < G.cap.getD a.edge 0 ∧
        a = ⟨G.tl.getD a.edge 0, G.hd.getD a.edge 0, -1, a.edge, true⟩) ∨
     (a.fwd = false ∧ 0 < x.getD a.edge 0 ∧
        a = ⟨G.hd.getD a.edge 0, G.tl.getD a.edge 0, 1, a.edge, false⟩)) := by
  unfold resList at h
  simp only [List.mem_flatMap, List.mem_range] at h
  obtain ⟨j, hj, h⟩ := h
  unfold arcsOf at h
  rw [List.mem_append] at h
  rcases h with h | h
  · by_cases h1 : x.getD j 0 < G.cap.getD j 0
    · rw [if_pos h1, List.mem_singleton] at h; subst h; exact ⟨hj, Or.inl ⟨rfl, h1, rfl⟩⟩
    · rw [if_neg h1] at h; cases h
  · by_cases h2 : 0 < x.getD j 0
    · rw [if_pos h2, List.mem_singleton] at h; subst h; exact ⟨hj, Or.inr ⟨rfl, h2, rfl⟩⟩
    · rw [if_neg h2] at h; cases h

lemma resCap_pos {G : Net} {x : Array ℤ} {a : ResArc} (h : a ∈ resList G x) :
    0 < resCap G x a := by
  obtain ⟨-, ⟨hf, hlt, -⟩ | ⟨hf, hlt, -⟩⟩ := arc_of_mem h
  · unfold resCap; rw [if_pos hf]; linarith
  · unfold resCap; rw [if_neg (by simp [hf])]; exact hlt

lemma arc_ext {G : Net} {x : Array ℤ} {a b : ResArc} (ha : a ∈ resList G x)
    (hb : b ∈ resList G x) (he : a.edge = b.edge) (hf : a.fwd = b.fwd) : a = b := by
  obtain ⟨-, ⟨hfa, -, ea⟩ | ⟨hfa, -, ea⟩⟩ := arc_of_mem ha <;>
  obtain ⟨-, ⟨hfb, -, eb⟩ | ⟨hfb, -, eb⟩⟩ := arc_of_mem hb
  · rw [ea, eb, he]
  · rw [hfa, hfb] at hf; cases hf
  · rw [hfa, hfb] at hf; cases hf
  · rw [ea, eb, he]

/-- Telescoping of potentials around a closed walk. -/
lemma closed_sum (Q : List ResArc) (hc : IsClosed Q) (π : ℕ → ℚ) :
    (Q.map (fun a => π a.dst)).sum = (Q.map (fun a => π a.src)).sum := by
  have h1 : Q.map (fun a => π a.dst) = (Q.map ResArc.dst).map π := by simp [List.map_map]
  have h2 : Q.map (fun a => π a.src) = (Q.map ResArc.src).map π := by simp [List.map_map]
  rw [h1, h2, hc]
  exact ((List.rotate_perm _ 1).map π).sum_eq

lemma list_sum_identity (Q : List ResArc) (π : ℕ → ℚ) (lam : ℚ) :
    (Q.map (fun a => (a.cost : ℚ) + π a.src - π a.dst - lam)).sum =
      (cost Q : ℚ) + (Q.map (fun a => π a.src)).sum - (Q.map (fun a => π a.dst)).sum -
        Q.length * lam := by
  induction Q with
  | nil => simp [cost]
  | cons b Q ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, cost]
    push_cast; ring

/-- In a minimum-mean cycle every reduced cost equals the mean. -/
lemma reduced_eq_mean {N : ℕ} {arcs Q : List ResArc} (hQ : CycleSpec N arcs Q) (π : ℕ → ℚ)
    (hπ : ∀ a ∈ arcs, π a.dst ≤ π a.src + a.cost - (cost Q : ℚ) / Q.length) :
    ∀ a ∈ Q, (a.cost : ℚ) + π a.src - π a.dst = (cost Q : ℚ) / Q.length := by
  set lam := (cost Q : ℚ) / Q.length with hlam
  have hL : (0 : ℚ) < Q.length := by exact_mod_cast List.length_pos_iff.2 hQ.ne
  have hnn : ∀ a ∈ Q, 0 ≤ (a.cost : ℚ) + π a.src - π a.dst - lam := by
    intro a ha; have := hπ a (hQ.mem a ha); linarith
  have hsum : (Q.map (fun a => (a.cost : ℚ) + π a.src - π a.dst - lam)).sum = 0 := by
    rw [list_sum_identity, closed_sum Q hQ.closed π, hlam]
    field_simp; ring
  intro a ha
  have := List.single_le_sum (by
    intro y hy; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy; exact hnn a ha) _
    (List.mem_map.2 ⟨a, ha, rfl⟩)
  rw [hsum] at this
  have := hnn a ha
  linarith

/-- A minimum-mean cycle uses every edge at most once. -/
lemma edges_nodup {N : ℕ} {G : Net} {x : Array ℤ} {Q : List ResArc}
    (hQ : CycleSpec N (resList G x) Q) : (Q.map ResArc.edge).Nodup := by
  obtain ⟨π, hπ⟩ := hQ.pot
  have hred := reduced_eq_mean hQ π hπ
  have hneg : (cost Q : ℚ) / Q.length < 0 := by
    apply div_neg_of_neg_of_pos
    · exact_mod_cast hQ.neg
    · exact_mod_cast List.length_pos_iff.2 hQ.ne
  refine List.Nodup.map_on ?_ (List.Nodup.of_map _ hQ.nodup)
  intro a ha b hb he
  by_cases hf : a.fwd = b.fwd
  · exact arc_ext (hQ.mem a ha) (hQ.mem b hb) he hf
  · exfalso
    have h1 := hred a ha
    have h2 := hred b hb
    obtain ⟨-, ⟨hfa, -, ea⟩ | ⟨hfa, -, ea⟩⟩ := arc_of_mem (hQ.mem a ha) <;>
    obtain ⟨-, ⟨hfb, -, eb⟩ | ⟨hfb, -, eb⟩⟩ := arc_of_mem (hQ.mem b hb)
    · exact hf (hfa.trans hfb.symm)
    · rw [ea] at h1; rw [eb] at h2; simp only at h1 h2; rw [he] at h1; push_cast at h1 h2; linarith
    · rw [ea] at h1; rw [eb] at h2; simp only at h1 h2; rw [he] at h1; push_cast at h1 h2; linarith
    · exact hf (hfa.trans hfb.symm)

lemma dirSum_append (pre : List ResArc) (a : ResArc) (j : ℕ) :
    dirSum (pre ++ [a]) j = dirSum pre j + (if a.edge = j then (if a.fwd then 1 else -1) else 0) := by
  simp [dirSum]

lemma dirSum_not_mem (pre : List ResArc) (j : ℕ) (h : j ∉ pre.map ResArc.edge) :
    dirSum pre j = 0 := by
  unfold dirSum
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
  have : a.edge ≠ j := fun h' => h (List.mem_map.2 ⟨a, ha, h'⟩)
  simp [this]

def CancelPost (G : Net) (x : Array ℤ) (Q : List ResArc) (y : Array ℤ) : Prop :=
  ∃ δ : ℤ, 0 < δ ∧ (∀ a ∈ Q, δ ≤ resCap G x a) ∧ (∃ a ∈ Q, resCap G x a = δ) ∧
    y.size = x.size ∧ ∀ j, y.getD j 0 = x.getD j 0 + δ * dirSum Q j

theorem cancelStep_HT (G : Net) (x : Array ℤ) (Q : List ResArc) (V B : ℕ)
    (hQ : ∀ a ∈ Q, a ∈ resList G x) (hne : Q ≠ []) (hnd : (Q.map ResArc.edge).Nodup)
    (hsize : x.size = G.cap.size)
    (hc : ∀ j, (G.cap.getD j 0).natAbs ≤ V)
    (hxc : ∀ j, 0 ≤ x.getD j 0 ∧ x.getD j 0 ≤ G.cap.getD j 0) (hB : bnd V ≤ B) :
    HT (cancelStep G x Q) (CancelPost G x Q) (Q.length * 3 + Q.length * 2) B := by
  have h1 : 1 ≤ B := (one_le_bnd V).trans hB
  have hx : ∀ j, (x.getD j 0).natAbs ≤ V := fun j => by
    have := hxc j; have := hc j; omega
  have hres : ∀ a ∈ Q, 0 < resCap G x a ∧ (resCap G x a).natAbs ≤ V := by
    intro a ha
    refine ⟨resCap_pos (hQ a ha), ?_⟩
    have := hxc a.edge; have := hc a.edge
    unfold resCap; split_ifs <;> omega
  unfold cancelStep
  refine HT.bind_le (T2 := Q.length * 2) (HT.forIn_list Q none _
    (fun pre (δ : Option ℤ) => match δ with
      | none => pre = []
      | some d => 0 < d ∧ d.natAbs ≤ V ∧ (∀ a ∈ pre, d ≤ resCap G x a) ∧
          ∃ a ∈ pre, resCap G x a = d) 3 B rfl ?_) ?_ le_rfl
  · rintro pre a suf δ hl hδ
    have ha : a ∈ Q := by rw [hl]; simp
    obtain ⟨hrp, hrV⟩ := hres a ha
    refine HT.tick_bind_le (T := 2) h1 ?_ (by omega)
    obtain _ | d := δ
    · simp only at hδ
      subst hδ
      have key : ∀ r : ℤ, r = resCap G x a →
          HT (pure (ForInStep.yield (some r)) : StateM Cost (ForInStep (Option ℤ)))
          (fun r_1 => ∃ b', r_1 = ForInStep.yield b' ∧ (match b' with
            | none => [] ++ [a] = []
            | some d => 0 < d ∧ d.natAbs ≤ V ∧ (∀ a' ∈ [] ++ [a], d ≤ resCap G x a') ∧
                ∃ a_1 ∈ [] ++ [a], resCap G x a_1 = d)) 1 B := by
        rintro r rfl
        exact HT.pure_le ⟨_, rfl, hrp, hrV, by simp, a, by simp, rfl⟩
      dsimp only
      by_cases hf : a.fwd = true
      · rw [if_pos hf]
        refine HT.bind_le (T2 := 1) (HT.zsub' (hc a.edge) (hx a.edge) hB) ?_ (by omega)
        rintro r rfl
        exact key _ (by simp [resCap, hf])
      · rw [if_neg hf]
        refine HT.bind_le (T1 := 0) (T2 := 1) (HT.pure_le rfl) ?_ (by omega)
        rintro r rfl
        exact key _ (by simp [resCap, hf])
    · obtain ⟨hdp, hdV, hall, b, hb, hbd⟩ := hδ
      have key : ∀ r : ℤ, r = resCap G x a →
          HT (do
            let __do_lift ← zlt r d
            if __do_lift = true then pure (ForInStep.yield (some r))
            else pure (ForInStep.yield (some d)) : StateM Cost (ForInStep (Option ℤ)))
          (fun r_1 => ∃ b', r_1 = ForInStep.yield b' ∧ (match b' with
            | none => pre ++ [a] = []
            | some d => 0 < d ∧ d.natAbs ≤ V ∧ (∀ a' ∈ pre ++ [a], d ≤ resCap G x a') ∧
                ∃ a_1 ∈ pre ++ [a], resCap G x a_1 = d)) 1 B := by
        rintro r rfl
        refine HT.bind_le (T1 := 1) (T2 := 0) (HT.zlt' hrV hdV hB) ?_ (by omega)
        rintro c rfl
        split
        · next hlt =>
          have hlt' : resCap G x a < d := by simpa using hlt
          refine HT.pure_le ⟨_, rfl, hrp, hrV, ?_, a, by simp, rfl⟩
          intro a' ha'
          rcases List.mem_append.1 ha' with ha' | ha'
          · exact hlt'.le.trans (hall a' ha')
          · simp at ha'; subst ha'; exact le_rfl
        · next hlt =>
          have hlt' : ¬ resCap G x a < d := by simpa using hlt
          refine HT.pure_le ⟨_, rfl, hdp, hdV, ?_, b, List.mem_append_left _ hb, hbd⟩
          intro a' ha'
          rcases List.mem_append.1 ha' with ha' | ha'
          · exact hall a' ha'
          · simp at ha'; subst ha'; omega
      dsimp only
      by_cases hf : a.fwd = true
      · rw [if_pos hf]
        refine HT.bind_le (T2 := 1) (HT.zsub' (hc a.edge) (hx a.edge) hB) ?_ (by omega)
        rintro r rfl
        exact key _ (by simp [resCap, hf])
      · rw [if_neg hf]
        refine HT.bind_le (T1 := 0) (T2 := 1) (HT.pure_le rfl) ?_ (by omega)
        rintro r rfl
        exact key _ (by simp [resCap, hf])
  · intro δ hδ
    obtain _ | d := δ
    · exact absurd hδ hne
    obtain ⟨hdp, hdV, hall, b, hb, hbd⟩ := hδ
    dsimp only
    refine HT.mono (T := Q.length * 2) (HT.bind' (T2 := 0) (HT.forIn_list Q x _
      (fun pre (y : Array ℤ) => y.size = x.size ∧ ∀ j, y.getD j 0 = x.getD j 0 + d * dirSum pre j)
      2 B ⟨rfl, fun j => by simp [dirSum]⟩ ?_) (fun y hy => HT.pure_le ?_)) (fun _ h => h)
      (by simp) le_rfl
    · rintro pre a suf y hl ⟨hys, hyv⟩
      have ha : a ∈ Q := by rw [hl]; simp
      have hea : a.edge ∉ pre.map ResArc.edge := by
        rw [hl] at hnd
        simp only [List.map_append, List.map_cons] at hnd
        intro hm
        exact (List.nodup_append.1 hnd).2.2 _ hm _ (by simp) rfl
      have hye : y.getD a.edge 0 = x.getD a.edge 0 := by
        rw [hyv, dirSum_not_mem pre a.edge hea]; ring
      have helt : a.edge < y.size := by rw [hys, hsize]; exact (arc_of_mem (hQ a ha)).1
      refine HT.tick_bind_le (T := 1) h1 ?_ (by omega)
      have post : ∀ v : ℤ, v = x.getD a.edge 0 + d * (if a.fwd then 1 else -1) →
          (y.set! a.edge v).size = x.size ∧ ∀ j, (y.set! a.edge v).getD j 0 =
            x.getD j 0 + d * dirSum (pre ++ [a]) j := by
        rintro v rfl
        refine ⟨by rw [size_set!, hys], fun j => ?_⟩
        rw [getD_set!, dirSum_append]
        by_cases hj : a.edge = j
        · subst hj; rw [if_pos ⟨rfl, helt⟩, dirSum_not_mem pre a.edge hea]; simp
        · rw [if_neg (fun h => hj h.1), hyv, if_neg hj]; ring
      by_cases hf : a.fwd = true
      · rw [if_pos hf]
        refine HT.bind_le (T2 := 0) (HT.zadd' (V := V) (by rw [hye]; exact hx _) hdV hB) ?_ le_rfl
        rintro v rfl
        exact HT.pure_le ⟨_, rfl, post _ (by rw [hye]; simp [hf])⟩
      · rw [if_neg hf]
        refine HT.bind_le (T2 := 0) (HT.zsub' (V := V) (by rw [hye]; exact hx _) hdV hB) ?_ le_rfl
        rintro v rfl
        exact HT.pure_le ⟨_, rfl, post _ (by rw [hye]; simp [hf]; ring)⟩
    · exact ⟨d, hdp, hall, ⟨b, hb, hbd⟩, hy.1, hy.2⟩

end FlowAllocationGames.UnitRanking.MC

-- ===== GT =====

namespace FlowAllocationGames.UnitRanking.MC

lemma dirSum_eq_of_mem {Q : List ResArc} (hnd : (Q.map ResArc.edge).Nodup) {q : ResArc}
    (hq : q ∈ Q) : dirSum Q q.edge = if q.fwd then 1 else -1 := by
  induction Q with
  | nil => cases hq
  | cons b Q ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [dirSum, List.map_cons, List.sum_cons] at *
    rcases List.mem_cons.1 hq with rfl | hq
    · rw [if_pos rfl]
      have : (Q.map (fun a => if a.edge = q.edge then (if a.fwd then (1 : ℤ) else -1) else 0)).sum
          = 0 := by
        apply List.sum_eq_zero; intro y hy
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
        have : a.edge ≠ q.edge := fun h => hnd.1 (List.mem_map.2 ⟨a, ha, h⟩)
        simp [this]
      rw [this, add_zero]
    · have hne : b.edge ≠ q.edge := fun h => hnd.1 (h ▸ List.mem_map.2 ⟨q, hq, rfl⟩)
      rw [if_neg hne, zero_add]; exact ih hnd.2 hq

lemma dirSum_eq_zero {Q : List ResArc} {j : ℕ} (h : ∀ q ∈ Q, q.edge ≠ j) : dirSum Q j = 0 := by
  apply List.sum_eq_zero; intro y hy
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
  simp [h a ha]

lemma arcsOf_congr {G : Net} {x y : Array ℤ} {j : ℕ} (h : y.getD j 0 = x.getD j 0) :
    arcsOf G y j = arcsOf G x j := by
  unfold arcsOf; rw [h]

/-- After a cancellation, every residual arc is old or the reverse of a cancelled arc. -/
lemma arcs_after {G : Net} {x y : Array ℤ} {Q : List ResArc} {N : ℕ}
    (hQ : CycleSpec N (resList G x) Q) (hpost : CancelPost G x Q y) (a : ResArc)
    (ha : a ∈ resList G y) :
    a ∈ resList G x ∨ ∃ q ∈ Q, a.src = q.dst ∧ a.dst = q.src ∧ a.cost = -q.cost := by
  obtain ⟨δ, hδ, -, -, hsz, hyv⟩ := hpost
  by_cases hex : ∃ q ∈ Q, q.edge = a.edge
  · obtain ⟨q, hq, hqe⟩ := hex
    have hqm := hQ.mem q hq
    by_cases hf : q.fwd = a.fwd
    · left
      have : q = a := by
        obtain ⟨-, ⟨hfa, -, ea⟩ | ⟨hfa, -, ea⟩⟩ := arc_of_mem hqm <;>
        obtain ⟨-, ⟨hfb, -, eb⟩ | ⟨hfb, -, eb⟩⟩ := arc_of_mem ha
        · rw [ea, eb, hqe]
        · rw [hfa, hfb] at hf; cases hf
        · rw [hfa, hfb] at hf; cases hf
        · rw [ea, eb, hqe]
      rw [← this]; exact hqm
    · right
      refine ⟨q, hq, ?_⟩
      obtain ⟨-, ⟨hfa, -, ea⟩ | ⟨hfa, -, ea⟩⟩ := arc_of_mem hqm <;>
      obtain ⟨-, ⟨hfb, -, eb⟩ | ⟨hfb, -, eb⟩⟩ := arc_of_mem ha
      · rw [hfa, hfb] at hf; exact absurd rfl hf
      · rw [ea, eb, hqe]; simp
      · rw [ea, eb, hqe]; simp
      · rw [hfa, hfb] at hf; exact absurd rfl hf
  · left
    push_neg at hex
    have hxa : y.getD a.edge 0 = x.getD a.edge 0 := by rw [hyv, dirSum_eq_zero hex]; ring
    rw [mem_resList] at ha ⊢
    rw [arcsOf_congr hxa] at ha
    exact ha

/-- One arc of the cancelled cycle is saturated. -/
lemma saturated {G : Net} {x y : Array ℤ} {Q : List ResArc} {N : ℕ}
    (hQ : CycleSpec N (resList G x) Q) (hpost : CancelPost G x Q y) :
    ∃ q ∈ Q, ∀ a ∈ resList G y, a.edge = q.edge → a.fwd ≠ q.fwd := by
  obtain ⟨δ, hδ, -, ⟨q, hq, hqδ⟩, hsz, hyv⟩ := hpost
  refine ⟨q, hq, ?_⟩
  intro a ha he hf
  have hd := dirSum_eq_of_mem (edges_nodup hQ) hq
  have hy := hyv q.edge
  rw [hd] at hy
  obtain ⟨-, ⟨hfa, hlt, -⟩ | ⟨hfa, hlt, -⟩⟩ := arc_of_mem ha <;> rw [he] at hlt
  · rw [hf] at hfa; unfold resCap at hqδ; rw [if_pos hfa] at hqδ hy; linarith
  · rw [hf] at hfa; unfold resCap at hqδ; rw [if_neg (by simp [hfa])] at hqδ hy
    linarith


/-- Reduced cost of an arc with respect to a potential. -/
def rc (π : ℕ → ℚ) (a : ResArc) : ℚ := a.cost + π a.src - π a.dst

lemma sum_rc {Q : List ResArc} (hc : IsClosed Q) (π : ℕ → ℚ) :
    (Q.map (rc π)).sum = cost Q := by
  have h := list_sum_identity Q π 0
  rw [closed_sum Q hc π] at h
  simp only [sub_zero, mul_zero] at h
  unfold rc; rw [h]; ring

lemma sum_rc_sub {Q : List ResArc} (hc : IsClosed Q) (π : ℕ → ℚ) (lam : ℚ) :
    (Q.map (fun a => rc π a - lam)).sum = cost Q - Q.length * lam := by
  have h := list_sum_identity Q π lam
  rw [closed_sum Q hc π] at h
  unfold rc; rw [h]; ring

/-- `Inv x π λ`: every residual arc has reduced cost at least `λ`. -/
def RInv (G : Net) (x : Array ℤ) (π : ℕ → ℚ) (lam : ℚ) : Prop := ∀ a ∈ resList G x, lam ≤ rc π a

def mean (Q : List ResArc) : ℚ := (cost Q : ℚ) / Q.length

lemma CycleSpec.len_pos {N : ℕ} {arcs Q : List ResArc} (hQ : CycleSpec N arcs Q) :
    (0 : ℚ) < Q.length := by exact_mod_cast List.length_pos_iff.2 hQ.ne

lemma mean_ge {G : Net} {x : Array ℤ} {π : ℕ → ℚ} {lam : ℚ} {N : ℕ} {Q : List ResArc}
    (hI : RInv G x π lam) (hQ : CycleSpec N (resList G x) Q) : lam ≤ mean Q := by
  have hL := hQ.len_pos
  have : 0 ≤ (Q.map (fun a => rc π a - lam)).sum := by
    apply List.sum_nonneg; intro y hy; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    have := hI a (hQ.mem a ha); linarith
  rw [sum_rc_sub hQ.closed] at this
  unfold mean; rw [le_div_iff₀ hL]; linarith

lemma mean_ge_rho {G : Net} {x : Array ℤ} {π : ℕ → ℚ} {lam : ℚ} {N : ℕ} {Q : List ResArc}
    (hI : RInv G x π lam) (hQ : CycleSpec N (resList G x) Q) (hlam : lam < 0)
    (q : ResArc) (hq : q ∈ Q) (hq0 : 0 ≤ rc π q) : lam * (1 - 1 / N) ≤ mean Q := by
  have hL := hQ.len_pos
  have hLN : (Q.length : ℚ) ≤ N := by exact_mod_cast hQ.len
  have hnn : ∀ y ∈ Q.map (fun a => rc π a - lam), 0 ≤ y := by
    intro y hy; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    have := hI a (hQ.mem a ha); linarith
  have h1 := List.single_le_sum hnn _ (List.mem_map.2 ⟨q, hq, rfl⟩)
  rw [sum_rc_sub hQ.closed] at h1
  -- cost Q ≥ (|Q| - 1) λ
  have hc : ((Q.length : ℚ) - 1) * lam ≤ cost Q := by linarith
  have hN : (0 : ℚ) < N := lt_of_lt_of_le hL hLN
  unfold mean; rw [le_div_iff₀ hL]
  have : lam * (1 - 1 / N) * Q.length = lam * Q.length - lam * (Q.length / N) := by
    field_simp
  rw [this]
  have : (Q.length : ℚ) / N ≤ 1 := by rw [div_le_one hN]; exact hLN
  nlinarith

lemma mean_le {N : ℕ} {arcs Q : List ResArc} (hQ : CycleSpec N arcs Q) :
    mean Q ≤ -1 / N := by
  have hL := hQ.len_pos
  have hLN : (Q.length : ℚ) ≤ N := by exact_mod_cast hQ.len
  have hN : (0 : ℚ) < N := lt_of_lt_of_le hL hLN
  have hc : (cost Q : ℚ) ≤ -1 := by have := hQ.neg; exact_mod_cast (by omega : cost Q ≤ -1)
  unfold mean; rw [div_le_div_iff₀ hL hN]; nlinarith

lemma cost_ge (Q : List ResArc) (h : ∀ a ∈ Q, -1 ≤ a.cost) : -(Q.length : ℤ) ≤ cost Q := by
  induction Q with
  | nil => simp [cost]
  | cons b Q ih =>
    simp only [cost, List.map_cons, List.sum_cons, List.length_cons] at *
    have := h b (by simp); have := ih (fun a ha => h a (by simp [ha])); push_cast; linarith

lemma mean_ge_neg_one {G : Net} {x : Array ℤ} {N : ℕ} {Q : List ResArc}
    (hQ : CycleSpec N (resList G x) Q) : -1 ≤ mean Q := by
  have hL := hQ.len_pos
  have := cost_ge Q (fun a ha => by
    obtain ⟨-, ⟨-, -, ea⟩ | ⟨-, -, ea⟩⟩ := arc_of_mem (hQ.mem a ha) <;> rw [ea] <;> simp)
  have : -(Q.length : ℚ) ≤ cost Q := by exact_mod_cast this
  unfold mean; rw [le_div_iff₀ hL]; linarith

lemma mean_neg {N : ℕ} {arcs Q : List ResArc} (hQ : CycleSpec N arcs Q) : mean Q < 0 := by
  have := mean_le hQ
  have hN : (0 : ℚ) < N := lt_of_lt_of_le hQ.len_pos (by exact_mod_cast hQ.len)
  have : -1 / (N : ℚ) < 0 := div_neg_of_neg_of_pos (by norm_num) hN
  linarith

/-- After cancelling `Q`, its own potential certifies `λ = mean Q` on the new residual network. -/
lemma rinv_after {G : Net} {x y : Array ℤ} {Q : List ResArc} {N : ℕ}
    (hQ : CycleSpec N (resList G x) Q) (hpost : CancelPost G x Q y) :
    ∃ π, RInv G y π (mean Q) := by
  obtain ⟨π, hπ⟩ := hQ.pot
  have hred := reduced_eq_mean hQ π hπ
  have hneg : mean Q < 0 := by
    have := mean_le hQ
    have hN : (0 : ℚ) < N := lt_of_lt_of_le hQ.len_pos (by exact_mod_cast hQ.len)
    have : -1 / (N : ℚ) < 0 := div_neg_of_neg_of_pos (by norm_num) hN
    linarith
  refine ⟨π, fun a ha => ?_⟩
  rcases arcs_after hQ hpost a ha with h | ⟨q, hq, h1, h2, h3⟩
  · have := hπ a h; unfold rc; unfold mean; linarith
  · have := hred q hq
    unfold rc; rw [h1, h2, h3]; unfold mean at hneg ⊢; push_cast; linarith


open Classical in
/-- Edges carrying a residual arc of negative reduced cost. -/
noncomputable def NegE (G : Net) (π : ℕ → ℚ) (x : Array ℤ) : Finset ℕ :=
  (Finset.range G.cap.size).filter (fun j => ∃ a ∈ resList G x, a.edge = j ∧ rc π a < 0)

lemma mem_NegE {G : Net} {π : ℕ → ℚ} {x : Array ℤ} {j : ℕ} :
    j ∈ NegE G π x ↔ ∃ a ∈ resList G x, a.edge = j ∧ rc π a < 0 := by
  unfold NegE; rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · rintro ⟨a, ha, rfl, h⟩; exact ⟨(arc_of_mem ha).1, a, ha, rfl, h⟩

lemma card_NegE_le (G : Net) (π : ℕ → ℚ) (x : Array ℤ) : (NegE G π x).card ≤ G.cap.size := by
  unfold NegE; exact (Finset.card_filter_le _ _).trans (by simp)

lemma rc_rev {π : ℕ → ℚ} {a q : ResArc} (h1 : a.src = q.dst) (h2 : a.dst = q.src)
    (h3 : a.cost = -q.cost) : rc π a = - rc π q := by
  unfold rc; rw [h1, h2, h3]; push_cast; ring

/-- A cancellation of a cycle of negative reduced-cost arcs keeps the invariant and
shrinks the set of negative edges. -/
lemma block_step {G : Net} {x y : Array ℤ} {Q : List ResArc} {N : ℕ} {π : ℕ → ℚ} {lam : ℚ}
    (hI : RInv G x π lam) (hlam : lam < 0) (hQ : CycleSpec N (resList G x) Q)
    (hpost : CancelPost G x Q y) (hneg : ∀ a ∈ Q, rc π a < 0) :
    RInv G y π lam ∧ (NegE G π y).card < (NegE G π x).card := by
  have hsub : NegE G π y ⊆ NegE G π x := by
    intro j hj
    obtain ⟨a, ha, rfl, hr⟩ := mem_NegE.1 hj
    rcases arcs_after hQ hpost a ha with h | ⟨q, hq, h1, h2, h3⟩
    · exact mem_NegE.2 ⟨a, h, rfl, hr⟩
    · have := hneg q hq; rw [rc_rev h1 h2 h3] at hr; linarith
  refine ⟨fun a ha => ?_, Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ?_)⟩
  · rcases arcs_after hQ hpost a ha with h | ⟨q, hq, h1, h2, h3⟩
    · exact hI a h
    · have := hneg q hq; rw [rc_rev h1 h2 h3]; linarith
  · obtain ⟨q, hq, hsat⟩ := saturated hQ hpost
    refine ⟨q.edge, mem_NegE.2 ⟨q, hQ.mem q hq, rfl, hneg q hq⟩, fun hj => ?_⟩
    obtain ⟨a, ha, he, hr⟩ := mem_NegE.1 hj
    have hf := hsat a ha he
    -- a is the reverse of q
    have hqm := hQ.mem q hq
    obtain ⟨-, ⟨hfa, -, ea⟩ | ⟨hfa, -, ea⟩⟩ := arc_of_mem hqm <;>
    obtain ⟨-, ⟨hfb, -, eb⟩ | ⟨hfb, -, eb⟩⟩ := arc_of_mem ha
    · exact hf (hfb.trans hfa.symm)
    · have := hneg q hq
      have : rc π a = - rc π q := by
        rw [ea, eb, he]; unfold rc; push_cast; ring
      linarith
    · have := hneg q hq
      have : rc π a = - rc π q := by
        rw [ea, eb, he]; unfold rc; push_cast; ring
      linarith
    · exact hf (hfb.trans hfa.symm)

/-- `Steps G k x`: there is a chain of `k` cancellations starting from `x`. -/
def Steps (G : Net) : ℕ → Array ℤ → Prop
  | 0, _ => True
  | k + 1, x => ∃ Q y, CycleSpec G.N (resList G x) Q ∧ CancelPost G x Q y ∧ Steps G k y

lemma chain_bound_aux (G : Net) (j : ℕ) :
    ∀ (x : Array ℤ) (π : ℕ → ℚ) (lam : ℚ), RInv G x π lam →
      -1 / (G.N : ℚ) < lam * (1 - 1 / G.N) ^ j → ∀ k, Steps G k x → k ≤ j * (G.cap.size + 1) := by
  induction j with
  | zero =>
    intro x π lam hI hlt k hk
    rcases k with _ | k
    · omega
    · obtain ⟨Q, y, hQ, -, -⟩ := hk
      have := mean_ge hI hQ; have := mean_le hQ
      simp at hlt; linarith
  | succ j ih =>
    intro x π lam hI hlt
    have hρ : (0 : ℚ) ≤ 1 - 1 / G.N := by
      rcases Nat.eq_zero_or_pos G.N with h | h
      · simp [h]
      · rw [sub_nonneg, div_le_one (by exact_mod_cast h)]; exact_mod_cast h
    by_cases hlam0 : lam < 0
    swap
    · intro k hk
      rcases k with _ | k
      · omega
      · obtain ⟨Q, y, hQ, -, -⟩ := hk
        have := mean_ge hI hQ; have := mean_neg hQ; linarith
    -- inner induction on the number of negative edges
    suffices H : ∀ d (x : Array ℤ), (NegE G π x).card ≤ d → RInv G x π lam →
        ∀ k, Steps G k x → k ≤ d + 1 + j * (G.cap.size + 1) by
      intro k hk
      have := H _ x le_rfl hI k hk
      have := card_NegE_le G π x
      rw [Nat.succ_mul]; omega
    intro d
    induction d with
    | zero =>
      intro x hd hI k hk
      rcases k with _ | k
      · omega
      · obtain ⟨Q, y, hQ, hpost, hy⟩ := hk
        by_cases hall : ∀ a ∈ Q, rc π a < 0
        · have := (block_step hI hlam0 hQ hpost hall).2; omega
        · push_neg at hall
          obtain ⟨q, hq, hq0⟩ := hall
          have hm := mean_ge_rho hI hQ hlam0 q hq hq0
          obtain ⟨π', hI'⟩ := rinv_after hQ hpost
          have := ih y π' (mean Q) hI' (by
            calc -1 / (G.N : ℚ) < lam * (1 - 1 / G.N) ^ (j + 1) := hlt
              _ = lam * (1 - 1 / G.N) * (1 - 1 / G.N) ^ j := by ring
              _ ≤ mean Q * (1 - 1 / G.N) ^ j := mul_le_mul_of_nonneg_right hm (pow_nonneg hρ _)) k hy
          omega
    | succ d ihd =>
      intro x hd hI k hk
      rcases k with _ | k
      · omega
      · obtain ⟨Q, y, hQ, hpost, hy⟩ := hk
        by_cases hall : ∀ a ∈ Q, rc π a < 0
        · obtain ⟨hI', hlt'⟩ := block_step hI hlam0 hQ hpost hall
          have := ihd y (by omega) hI' k hy; omega
        · push_neg at hall
          obtain ⟨q, hq, hq0⟩ := hall
          have hm := mean_ge_rho hI hQ hlam0 q hq hq0
          obtain ⟨π', hI'⟩ := rinv_after hQ hpost
          have := ih y π' (mean Q) hI' (by
            calc -1 / (G.N : ℚ) < lam * (1 - 1 / G.N) ^ (j + 1) := hlt
              _ = lam * (1 - 1 / G.N) * (1 - 1 / G.N) ^ j := by ring
              _ ≤ mean Q * (1 - 1 / G.N) ^ j := mul_le_mul_of_nonneg_right hm (pow_nonneg hρ _)) k hy
          omega


lemma rho_pow_le (N : ℕ) (hN : 0 < N) : (1 - 1 / (N : ℚ)) ^ N ≤ 1 / 2 := by
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  have hb : (2 : ℚ) ≤ (1 + 1 / N) ^ N := by
    have := one_add_mul_le_pow (a := (1 / (N : ℚ))) (by
      have : (0:ℚ) ≤ 1 / N := by positivity
      linarith) N
    rw [mul_one_div_cancel hNq.ne'] at this; linarith
  have hρ : (0 : ℚ) ≤ 1 - 1 / N := by
    rw [sub_nonneg, div_le_one hNq]; exact_mod_cast hN
  have hprod : (1 - 1 / (N : ℚ)) * (1 + 1 / N) ≤ 1 := by
    have : (1 - 1 / (N : ℚ)) * (1 + 1 / N) = 1 - (1 / N) ^ 2 := by ring
    rw [this]; nlinarith [sq_nonneg (1 / (N : ℚ))]
  have : (1 - 1 / (N : ℚ)) ^ N * (1 + 1 / N) ^ N ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (mul_nonneg hρ (by positivity)) hprod
  have hpos : (0 : ℚ) < (1 + 1 / N) ^ N := by positivity
  set A := (1 - 1 / (N : ℚ)) ^ N
  have hA : 0 ≤ A := pow_nonneg hρ _
  nlinarith

lemma rho_pow_small (N : ℕ) (hN : 0 < N) :
    (1 - 1 / (N : ℚ)) ^ (N * Nat.size N) < 1 / N := by
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  have hρ : (0 : ℚ) ≤ 1 - 1 / N := by
    rw [sub_nonneg, div_le_one hNq]; exact_mod_cast hN
  rw [pow_mul]
  calc ((1 - 1 / (N : ℚ)) ^ N) ^ Nat.size N ≤ (1 / 2) ^ Nat.size N :=
        pow_le_pow_left₀ (pow_nonneg hρ _) (rho_pow_le N hN) _
    _ = 1 / (2 ^ Nat.size N : ℚ) := by rw [one_div_pow]
    _ < 1 / N := by
        apply one_div_lt_one_div_of_lt hNq
        exact_mod_cast Nat.lt_size_self N

/-- Goldberg–Tarjan: every chain of minimum-mean cycle cancellations is short. -/
theorem chain_bound (G : Net) (k : ℕ) (x : Array ℤ) (h : Steps G k x) :
    k ≤ 1 + G.N * Nat.size G.N * (G.cap.size + 1) := by
  rcases k with _ | k
  · omega
  · obtain ⟨Q, y, hQ, hpost, hy⟩ := h
    have hN : 0 < G.N := lt_of_lt_of_le (List.length_pos_iff.2 hQ.ne) hQ.len
    obtain ⟨π, hI⟩ := rinv_after hQ hpost
    have := chain_bound_aux G (G.N * Nat.size G.N) y π (mean Q) hI (by
      have h1 := mean_ge_neg_one hQ
      have h2 := rho_pow_small G.N hN
      have hρ : (0 : ℚ) ≤ 1 - 1 / G.N := by
        rw [sub_nonneg, div_le_one (by exact_mod_cast hN)]; exact_mod_cast hN
      have h3 : 0 ≤ (1 - 1 / (G.N : ℚ)) ^ (G.N * Nat.size G.N) := pow_nonneg hρ _
      have : -1 * (1 - 1 / (G.N : ℚ)) ^ (G.N * Nat.size G.N) ≤
          mean Q * (1 - 1 / (G.N : ℚ)) ^ (G.N * Nat.size G.N) :=
        mul_le_mul_of_nonneg_right h1 h3
      rw [neg_div]; linarith) k hy
    omega

end FlowAllocationGames.UnitRanking.MC

-- ===== Loop =====

namespace FlowAllocationGames.UnitRanking.MC

def inSum (G : Net) (x : Array ℤ) (v : ℕ) : ℤ :=
  ∑ j ∈ Finset.range G.cap.size, if G.hd.getD j 0 = v then x.getD j 0 else 0

def outSum (G : Net) (x : Array ℤ) (v : ℕ) : ℤ :=
  ∑ j ∈ Finset.range G.cap.size, if G.tl.getD j 0 = v then x.getD j 0 else 0

/-- A feasible circulation of the network. -/
def FlowOK (G : Net) (x : Array ℤ) : Prop :=
  x.size = G.cap.size ∧ (∀ j, 0 ≤ x.getD j 0 ∧ x.getD j 0 ≤ G.cap.getD j 0) ∧
    ∀ v, inSum G x v = outSum G x v

lemma closed_sumZ (Q : List ResArc) (hc : IsClosed Q) (g : ℕ → ℤ) :
    (Q.map (fun a => g a.dst)).sum = (Q.map (fun a => g a.src)).sum := by
  have h1 : Q.map (fun a => g a.dst) = (Q.map ResArc.dst).map g := by simp [List.map_map]
  have h2 : Q.map (fun a => g a.src) = (Q.map ResArc.src).map g := by simp [List.map_map]
  rw [h1, h2, hc]
  exact ((List.rotate_perm _ 1).map g).sum_eq

lemma sum_dirSum (M : ℕ) (f : ℕ → ℤ) (Q : List ResArc) :
    ∑ j ∈ Finset.range M, f j * dirSum Q j =
      (Q.map (fun a => if a.edge < M then f a.edge * (if a.fwd then 1 else -1) else 0)).sum := by
  induction Q with
  | nil => simp [dirSum]
  | cons b Q ih =>
    have : ∀ j, dirSum (b :: Q) j = (if b.edge = j then (if b.fwd then 1 else -1) else 0) +
        dirSum Q j := fun j => by simp [dirSum]
    simp only [this, mul_add, Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
    congr 1
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range]

lemma list_sum_map_sub (Q : List ResArc) (f g : ResArc → ℤ) :
    (Q.map (fun a => f a - g a)).sum = (Q.map f).sum - (Q.map g).sum := by
  induction Q with
  | nil => simp
  | cons b Q ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma conservation_push {G : Net} {x : Array ℤ} {Q : List ResArc} (hQm : ∀ a ∈ Q, a ∈ resList G x)
    (hc : IsClosed Q) (v : ℕ) :
    ∑ j ∈ Finset.range G.cap.size,
      ((if G.tl.getD j 0 = v then 1 else 0) - (if G.hd.getD j 0 = v then 1 else 0)) * dirSum Q j = 0 := by
  rw [sum_dirSum]
  have : ∀ a ∈ Q, (if a.edge < G.cap.size then
      ((if G.tl.getD a.edge 0 = v then (1:ℤ) else 0) - (if G.hd.getD a.edge 0 = v then 1 else 0)) *
        (if a.fwd then 1 else -1) else 0) =
      (fun a : ResArc => if a.src = v then (1:ℤ) else 0) a - (fun a : ResArc => if a.dst = v then (1:ℤ) else 0) a := by
    intro a ha
    obtain ⟨hlt, ⟨hf, -, ea⟩ | ⟨hf, -, ea⟩⟩ := arc_of_mem (hQm a ha)
    · rw [if_pos hlt]; rw [ea]; simp only [if_true]; ring
    · rw [if_pos hlt]; rw [ea]; simp only [Bool.false_eq_true, if_false]; ring
  rw [List.map_congr_left this, list_sum_map_sub]
  have := closed_sumZ Q hc (fun u => if u = v then (1:ℤ) else 0)
  rw [this]; ring

lemma flowOK_step {G : Net} {x y : Array ℤ} {Q : List ResArc}
    (hx : FlowOK G x) (hQ : CycleSpec G.N (resList G x) Q) (hpost : CancelPost G x Q y) :
    FlowOK G y := by
  obtain ⟨hsz, hb, hcons⟩ := hx
  obtain ⟨δ, hδ, hle, -, hsz', hyv⟩ := hpost
  have hnd := edges_nodup hQ
  refine ⟨by rw [hsz', hsz], fun j => ?_, fun v => ?_⟩
  · by_cases hj : ∃ q ∈ Q, q.edge = j
    · obtain ⟨q, hq, rfl⟩ := hj
      have h1 := hle q hq
      rw [hyv, dirSum_eq_of_mem hnd hq]
      have := hb q.edge
      unfold resCap at h1
      by_cases hf : q.fwd = true
      · rw [if_pos hf] at h1 ⊢; constructor <;> linarith
      · rw [if_neg hf] at h1 ⊢; constructor <;> linarith
    · push_neg at hj
      rw [hyv, dirSum_eq_zero hj, mul_zero, add_zero]; exact hb j
  · have h := conservation_push hQ.mem hQ.closed v
    have e1 : inSum G y v = inSum G x v + δ * ∑ j ∈ Finset.range G.cap.size,
        (if G.hd.getD j 0 = v then 1 else 0) * dirSum Q j := by
      unfold inSum; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      rw [hyv]; split_ifs <;> ring
    have e2 : outSum G y v = outSum G x v + δ * ∑ j ∈ Finset.range G.cap.size,
        (if G.tl.getD j 0 = v then 1 else 0) * dirSum Q j := by
      unfold outSum; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      rw [hyv]; split_ifs <;> ring
    simp only [sub_mul, Finset.sum_sub_distrib] at h
    rw [e1, e2, hcons v]
    have : ∑ j ∈ Finset.range G.cap.size, (if G.hd.getD j 0 = v then (1:ℤ) else 0) * dirSum Q j =
      ∑ j ∈ Finset.range G.cap.size, (if G.tl.getD j 0 = v then 1 else 0) * dirSum Q j := by linarith
    rw [this]

end FlowAllocationGames.UnitRanking.MC

namespace FlowAllocationGames.UnitRanking.MC

theorem cancelLoop_HT (G : Net) (V B : ℕ) (hc : ∀ j, (G.cap.getD j 0).natAbs ≤ V)
    (hsd : ∀ j < G.cap.size, G.tl.getD j 0 < G.N ∧ G.hd.getD j 0 < G.N)
    (hNV : 2 * G.N * G.N + 2 * G.N ≤ V) (hB : bnd V ≤ B) :
    ∀ f x, FlowOK G x → (∀ k, Steps G k x → k < f) →
      HT (cancelLoop G f x)
        (fun y => FlowOK G y ∧ ∃ π : ℕ → ℚ, ∀ a ∈ resList G y, π a.dst ≤ π a.src + a.cost)
        (f * (1 + TMMC G.cap.size G.N + G.N * 5)) B := by
  intro f
  induction f with
  | zero => intro x _ hk; exact absurd (hk 0 trivial) (lt_irrefl 0)
  | succ f ih =>
    intro x hx hk
    rw [cancelLoop]
    have hxV : ∀ j, (x.getD j 0).natAbs ≤ V := by
      intro j; have := hx.2.1 j; have := hc j; omega
    have hsd' : ∀ a ∈ resList G x, a.src < G.N ∧ a.dst < G.N := by
      intro a ha
      obtain ⟨hlt, ⟨-, -, ea⟩ | ⟨-, -, ea⟩⟩ := arc_of_mem ha <;> rw [ea]
      · exact ⟨(hsd _ hlt).1, (hsd _ hlt).2⟩
      · exact ⟨(hsd _ hlt).2, (hsd _ hlt).1⟩
    refine HT.tick_bind_le (T := TMMC G.cap.size G.N +
        (G.N * 5 + f * (1 + TMMC G.cap.size G.N + G.N * 5)))
      (le_trans (one_le_bnd V) hB) ?_ (by rw [Nat.succ_mul]; omega)
    refine HT.bind_le (minMeanCycle_HT G x V B hxV hc hsd' hNV hB) ?_ le_rfl
    intro r hr
    rcases r with _ | Q
    · exact HT.pure_le ⟨hx, hr⟩
    · have hQ : CycleSpec G.N (resList G x) Q := hr
      refine HT.bind_le (cancelStep_HT G x Q V B hQ.mem hQ.ne (edges_nodup hQ) hx.1 hc hx.2.1 hB)
        (fun y hy => ih y (flowOK_step hx hQ hy) (fun k hk' => ?_)) ?_
      · have := hk (k + 1) ⟨Q, y, hQ, hy, hk'⟩; omega
      · have : Q.length ≤ G.N := hQ.len
        omega

end FlowAllocationGames.UnitRanking.MC

-- ===== Build =====

namespace FlowAllocationGames.UnitRanking.MC

variable {n m : ℕ}

theorem bAt_HT (Γ : Game n m) (v : Fin n) {B : ℕ} (h : bitSize (Γ.b v) + 1 ≤ B) :
    HT (bAt Γ v) (fun r => r = Γ.b v) 1 B := by
  show HT (tick _ >>= fun _ => pure _) _ _ _
  exact HT.bind' (HT.tick' h) (fun _ _ => HT.pure' (P := fun r : ℤ => r = Γ.b v) rfl B)

theorem cAt_HT (Γ : Game n m) (e : Fin m) {B : ℕ} (h : bitSize (Γ.c e) + 1 ≤ B) :
    HT (cAt Γ e) (fun r => r = Γ.c e) 1 B := by
  show HT (tick _ >>= fun _ => pure _) _ _ _
  exact HT.bind' (HT.tick' h) (fun _ _ => HT.pure' (P := fun r : ℤ => r = Γ.c e) rfl B)

theorem tailAt_HT (Γ : Game n m) (e : Fin m) {B : ℕ} (h : bitSize (Γ.tail e : ℕ) + 1 ≤ B) :
    HT (tailAt Γ e) (fun r => r = Γ.tail e) 1 B := by
  show HT (tick _ >>= fun _ => pure _) _ _ _
  exact HT.bind' (HT.tick' h) (fun _ _ => HT.pure' (P := fun r : ℕ => r = Γ.tail e) rfl B)

theorem headAt_HT (Γ : Game n m) (e : Fin m) {B : ℕ} (h : bitSize (Γ.head e : ℕ) + 1 ≤ B) :
    HT (headAt Γ e) (fun r => r = Γ.head e) 1 B := by
  show HT (tick _ >>= fun _ => pure _) _ _ _
  exact HT.bind' (HT.tick' h) (fun _ _ => HT.pure' (P := fun r : ℕ => r = Γ.head e) rfl B)

def tlL (Γ : Game n m) : List ℕ :=
  (List.finRange m).map (fun e => (Γ.tail e : ℕ)) ++ (List.finRange n).map (fun v => (v : ℕ)) ++
    (List.finRange n).map (fun _ => n)

def hdL (Γ : Game n m) : List ℕ :=
  (List.finRange m).map (fun e => (Γ.head e : ℕ)) ++ (List.finRange n).map (fun _ => n) ++
    (List.finRange n).map (fun v => (v : ℕ))

def capL (Γ : Game n m) (U : ℤ) : List ℤ :=
  (List.finRange m).map (fun e => (Γ.c e : ℤ)) ++ (List.finRange n).map (fun _ => U) ++
    (List.finRange n).map (fun v => (Γ.b v : ℤ))

def netOf (Γ : Game n m) : Net :=
  ⟨n + 1, (tlL Γ).toArray, (hdL Γ).toArray, (capL Γ (∑ v, (Γ.b v : ℤ))).toArray⟩

def TBuild (n m : ℕ) : ℕ := n * 3 + (m * 4 + (n * 1 + (n * 2 + 0)))

lemma partial_sum_le (Γ : Game n m) (pre suf : List (Fin n)) (a : Fin n)
    (h : List.finRange n = pre ++ a :: suf) :
    (pre.map (fun v => (Γ.b v : ℤ))).sum + Γ.b a ≤ ∑ v, (Γ.b v : ℤ) := by
  rw [Fin.sum_univ_def, h]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  have : 0 ≤ (suf.map (fun v => (Γ.b v : ℤ))).sum :=
    List.sum_nonneg (by intro y hy; obtain ⟨v, -, rfl⟩ := List.mem_map.1 hy; positivity)
  linarith

theorem buildNet_HT (Γ : Game n m) (V B : ℕ)
    (hbB : ∀ v, bitSize (Γ.b v) + 1 ≤ B) (hcB : ∀ e, bitSize (Γ.c e) + 1 ≤ B)
    (htB : ∀ e, bitSize (Γ.tail e : ℕ) + 1 ≤ B) (hhB : ∀ e, bitSize (Γ.head e : ℕ) + 1 ≤ B)
    (hU : ∑ v, (Γ.b v : ℤ) ≤ V) (hB : bnd V ≤ B) :
    HT (buildNet Γ) (fun G => G = netOf Γ) (TBuild n m) B := by
  have h1 : 1 ≤ B := (one_le_bnd V).trans hB
  unfold buildNet TBuild
  refine HT.bind_le (HT.forIn_list (List.finRange n) (0 : ℤ) _
    (fun pre U => U = (pre.map (fun v => (Γ.b v : ℤ))).sum) 3 B (by simp) ?_) ?_
    (by simp; rfl)
  · intro pre v suf U hl hU'
    refine HT.tick_bind_le (T := 2) h1 ?_ (by norm_num)
    refine HT.bind_le (T1 := 1) (T2 := 1) (bAt_HT Γ v (hbB v)) ?_ (by norm_num)
    rintro bv rfl
    have hp := partial_sum_le Γ pre suf v hl
    have hp0 : 0 ≤ (pre.map (fun v => (Γ.b v : ℤ))).sum :=
      List.sum_nonneg (by intro y hy; obtain ⟨v, -, rfl⟩ := List.mem_map.1 hy; positivity)
    refine HT.bind_le (T1 := 1) (T2 := 0) (HT.zadd' (V := V) (by rw [hU']; omega) (by omega) hB) ?_
      (by norm_num)
    rintro r rfl
    refine HT.pure_le ⟨_, rfl, ?_⟩
    rw [hU']; simp
  · intro U hU'
    have hU2 : U = ∑ v, (Γ.b v : ℤ) := by rw [hU', Fin.sum_univ_def]
    dsimp only
    refine HT.bind_le (HT.forIn_list (List.finRange m) ((#[] : Array ℕ), (#[] : Array ℕ), (#[] : Array ℤ)) _
      (fun pre s => s.1 = (pre.map (fun e => (Γ.tail e : ℕ))).toArray ∧
        s.2.1 = (pre.map (fun e => (Γ.head e : ℕ))).toArray ∧
        s.2.2 = (pre.map (fun e => (Γ.c e : ℤ))).toArray) 4 B (by simp) ?_) ?_
      (by simp; rfl)
    · rintro pre e suf ⟨tl, hd, cap⟩ - ⟨h1', h2', h3'⟩
      dsimp only at h1' h2' h3' ⊢
      refine HT.tick_bind_le (T := 3) h1 ?_ (by norm_num)
      refine HT.bind_le (T1 := 1) (T2 := 2) (tailAt_HT Γ e (htB e)) ?_ (by norm_num)
      rintro t rfl
      refine HT.bind_le (T1 := 1) (T2 := 1) (headAt_HT Γ e (hhB e)) ?_ (by norm_num)
      rintro h rfl
      refine HT.bind_le (T1 := 1) (T2 := 0) (cAt_HT Γ e (hcB e)) ?_ (by norm_num)
      rintro c rfl
      refine HT.pure_le ⟨_, rfl, ?_⟩
      subst h1' h2' h3'
      simp
    · rintro ⟨tl, hd, cap⟩ ⟨h1', h2', h3'⟩
      dsimp only at h1' h2' h3' ⊢
      subst h1' h2' h3'
      refine HT.bind_le (HT.forIn_list (List.finRange n) (_, _, _) _
        (fun pre s => s.1 = ((List.finRange m).map (fun e => (Γ.tail e : ℕ)) ++
            pre.map (fun v => (v : ℕ))).toArray ∧
          s.2.1 = ((List.finRange m).map (fun e => (Γ.head e : ℕ)) ++ pre.map (fun _ => n)).toArray ∧
          s.2.2 = ((List.finRange m).map (fun e => (Γ.c e : ℤ)) ++ pre.map (fun _ => U)).toArray)
          1 B (by simp) ?_) ?_ (by simp; rfl)
      · rintro pre v suf ⟨tl, hd, cap⟩ - ⟨h1', h2', h3'⟩
        dsimp only at h1' h2' h3' ⊢
        refine HT.tick_bind_le (T := 0) h1 ?_ (by norm_num)
        refine HT.pure_le ⟨_, rfl, ?_⟩
        subst h1' h2' h3'
        simp
      · rintro ⟨tl, hd, cap⟩ ⟨h1', h2', h3'⟩
        dsimp only at h1' h2' h3' ⊢
        subst h1' h2' h3'
        refine HT.bind_le (HT.forIn_list (List.finRange n) (_, _, _) _
          (fun pre s => s.1 = ((List.finRange m).map (fun e => (Γ.tail e : ℕ)) ++
              (List.finRange n).map (fun v => (v : ℕ)) ++ pre.map (fun _ => n)).toArray ∧
            s.2.1 = ((List.finRange m).map (fun e => (Γ.head e : ℕ)) ++
              (List.finRange n).map (fun _ => n) ++ pre.map (fun v => (v : ℕ))).toArray ∧
            s.2.2 = ((List.finRange m).map (fun e => (Γ.c e : ℤ)) ++
              (List.finRange n).map (fun _ => U) ++ pre.map (fun v => (Γ.b v : ℤ))).toArray)
            2 B (by simp) ?_) ?_ (by simp; rfl)
        · rintro pre v suf ⟨tl, hd, cap⟩ - ⟨h1', h2', h3'⟩
          dsimp only at h1' h2' h3' ⊢
          refine HT.tick_bind_le (T := 1) h1 ?_ (by norm_num)
          refine HT.bind_le (T1 := 1) (T2 := 0) (bAt_HT Γ v (hbB v)) ?_ (by norm_num)
          rintro bv rfl
          refine HT.pure_le ⟨_, rfl, ?_⟩
          subst h1' h2' h3'
          simp
        · rintro ⟨tl, hd, cap⟩ ⟨h1', h2', h3'⟩
          dsimp only at h1' h2' h3' ⊢
          refine HT.pure_le ?_
          rw [h1', h2', h3', netOf, tlL, hdL, capL, hU2]

end FlowAllocationGames.UnitRanking.MC

-- ===== Opt =====

namespace FlowAllocationGames.UnitRanking.MC

variable {n m : ℕ}

lemma arr_getD {α : Type} (l : List α) (j : ℕ) (d : α) : l.toArray.getD j d = l.getD j d := by
  simp only [Array.getD, List.getD, List.size_toArray, List.getElem_toArray]
  split_ifs with h
  · rw [List.getElem?_eq_getElem h]; rfl
  · rw [List.getElem?_eq_none (by omega)]; rfl

lemma map_finRange_getD {α : Type} {k : ℕ} (f : Fin k → α) (w : Fin k) (d : α) :
    ((List.finRange k).map f).getD w d = f w := by
  rw [List.getD_eq_getElem _ _ (by simp)]; simp

lemma getD3_lo {α : Type} {k : ℕ} (A : List α) (B C : List α) (d : α) (f : Fin k → α)
    (hA : A = (List.finRange k).map f) (e : Fin k) : (A ++ B ++ C).getD e d = f e := by
  rw [List.append_assoc, List.getD_append _ _ _ _ (by simp [hA]), hA, map_finRange_getD]

lemma getD3_mid {α : Type} {k l : ℕ} (A B C : List α) (d : α) (f : Fin l → α)
    (hA : A.length = k) (hB : B = (List.finRange l).map f) (w : Fin l) :
    (A ++ B ++ C).getD (k + w) d = f w := by
  rw [List.getD_append _ _ _ _ (by simp [hA, hB]), List.getD_append_right _ _ _ _ (by omega)]
  rw [hA, Nat.add_sub_cancel_left, hB, map_finRange_getD]

lemma getD3_hi {α : Type} {k l : ℕ} (A B C : List α) (d : α) (f : Fin l → α)
    (hA : A.length = k) (hB : B.length = l) (hC : C = (List.finRange l).map f) (w : Fin l) :
    (A ++ B ++ C).getD (k + l + w) d = f w := by
  rw [List.getD_append_right _ _ _ _ (by simp [hA, hB])]
  have : k + l + (w : ℕ) - (A ++ B).length = w := by simp [hA, hB]
  rw [this, hC, map_finRange_getD]

lemma coe_list_eq (l : List (Fin n)) :
    List.map (fun (v : ℕ) => v) (do let a ← l; pure (a : ℕ)) = l.map Fin.val := by
  induction l with
  | nil => rfl
  | cons a l ih => simp_all

lemma netOf_N (Γ : Game n m) : (netOf Γ).N = n + 1 := rfl

lemma netOf_size (Γ : Game n m) : (netOf Γ).cap.size = m + n + n := by
  simp [netOf, capL]; ring

lemma tl_lo (Γ : Game n m) (e : Fin m) : (netOf Γ).tl.getD e 0 = Γ.tail e := by
  simp only [netOf, arr_getD, tlL]; refine getD3_lo _ _ _ _ (fun e => (Γ.tail e : ℕ)) rfl e
lemma tl_mid (Γ : Game n m) (w : Fin n) : (netOf Γ).tl.getD (m + w) 0 = w := by
  simp only [netOf, arr_getD, tlL]; refine getD3_mid _ _ _ _ (fun v : Fin n => (v : ℕ)) ?_ ?_ w
  · simp
  · exact coe_list_eq (List.finRange n)
lemma tl_hi (Γ : Game n m) (w : Fin n) : (netOf Γ).tl.getD (m + n + w) 0 = n := by
  simp only [netOf, arr_getD, tlL]; refine getD3_hi _ _ _ _ (fun _ : Fin n => n) (by simp) (by simp) rfl w
lemma hd_lo (Γ : Game n m) (e : Fin m) : (netOf Γ).hd.getD e 0 = Γ.head e := by
  simp only [netOf, arr_getD, hdL]; refine getD3_lo _ _ _ _ (fun e => (Γ.head e : ℕ)) rfl e
lemma hd_mid (Γ : Game n m) (w : Fin n) : (netOf Γ).hd.getD (m + w) 0 = n := by
  simp only [netOf, arr_getD, hdL]; refine getD3_mid _ _ _ _ (fun _ : Fin n => n) (by simp) rfl w
lemma hd_hi (Γ : Game n m) (w : Fin n) : (netOf Γ).hd.getD (m + n + w) 0 = w := by
  simp only [netOf, arr_getD, hdL]; refine getD3_hi _ _ _ _ (fun v : Fin n => (v : ℕ)) ?_ ?_ ?_ w
  · simp
  · simp
  · exact coe_list_eq (List.finRange n)
lemma cap_lo (Γ : Game n m) (e : Fin m) : (netOf Γ).cap.getD e 0 = Γ.c e := by
  simp only [netOf, arr_getD, capL]; refine getD3_lo _ _ _ _ (fun e => (Γ.c e : ℤ)) rfl e
lemma cap_mid (Γ : Game n m) (w : Fin n) : (netOf Γ).cap.getD (m + w) 0 = ∑ v, (Γ.b v : ℤ) := by
  simp only [netOf, arr_getD, capL]; refine getD3_mid _ _ _ _ (fun _ : Fin n => ∑ v, (Γ.b v : ℤ)) (by simp) rfl w
lemma cap_hi (Γ : Game n m) (w : Fin n) : (netOf Γ).cap.getD (m + n + w) 0 = Γ.b w := by
  simp only [netOf, arr_getD, capL]; refine getD3_hi _ _ _ _ (fun v : Fin n => (Γ.b v : ℤ)) (by simp) (by simp) rfl w


lemma sum_split {R : Type} [AddCommMonoid R] (f : ℕ → R) :
    ∑ j ∈ Finset.range (m + n + n), f j =
      ∑ e : Fin m, f e + ∑ w : Fin n, f (m + w) + ∑ w : Fin n, f (m + n + w) := by
  rw [Finset.sum_range_add, Finset.sum_range_add]
  rw [Fin.sum_univ_eq_sum_range f, Fin.sum_univ_eq_sum_range (fun w => f (m + w)),
    Fin.sum_univ_eq_sum_range (fun w => f (m + n + w))]

def inS {R : Type} [AddCommMonoid R] (G : Net) (z : ℕ → R) (v : ℕ) : R :=
  ∑ j ∈ Finset.range G.cap.size, if G.hd.getD j 0 = v then z j else 0

def outS {R : Type} [AddCommMonoid R] (G : Net) (z : ℕ → R) (v : ℕ) : R :=
  ∑ j ∈ Finset.range G.cap.size, if G.tl.getD j 0 = v then z j else 0

section
variable {R : Type} [AddCommMonoid R] (Γ : Game n m) (z : ℕ → R)

lemma inS_lt (v : Fin n) :
    inS (netOf Γ) z v = ∑ e, (if Γ.head e = v then z e else 0) + z (m + n + v) := by
  unfold inS; rw [netOf_size, sum_split]
  simp only [hd_lo, hd_mid, hd_hi, Fin.val_inj]
  have h1 : ∑ w : Fin n, (if n = (v : ℕ) then z (m + w) else 0) = 0 := by
    have : n ≠ (v : ℕ) := by have := v.isLt; omega
    simp [this]
  rw [h1, add_zero, Finset.sum_ite_eq']; simp

lemma outS_lt (v : Fin n) :
    outS (netOf Γ) z v = ∑ e, (if Γ.tail e = v then z e else 0) + z (m + v) := by
  unfold outS; rw [netOf_size, sum_split]
  simp only [tl_lo, tl_mid, tl_hi, Fin.val_inj]
  have h1 : ∑ w : Fin n, (if n = (v : ℕ) then z (m + n + w) else 0) = 0 := by
    have : n ≠ (v : ℕ) := by have := v.isLt; omega
    simp [this]
  rw [h1, add_zero, Finset.sum_ite_eq']; simp

lemma inS_n : inS (netOf Γ) z n = ∑ w : Fin n, z (m + w) := by
  unfold inS; rw [netOf_size, sum_split]
  simp only [hd_lo, hd_mid, hd_hi]
  have h1 : ∑ e : Fin m, (if ((Γ.head e : ℕ) = n) then z e else 0) = 0 :=
    Finset.sum_eq_zero (fun e _ => if_neg (by omega))
  have h2 : ∑ w : Fin n, (if ((w : ℕ) = n) then z (m + n + w) else 0) = 0 :=
    Finset.sum_eq_zero (fun w _ => if_neg (by omega))
  rw [h1, h2]; simp

lemma outS_n : outS (netOf Γ) z n = ∑ w : Fin n, z (m + n + w) := by
  unfold outS; rw [netOf_size, sum_split]
  simp only [tl_lo, tl_mid, tl_hi]
  have h1 : ∑ e : Fin m, (if ((Γ.tail e : ℕ) = n) then z e else 0) = 0 :=
    Finset.sum_eq_zero (fun e _ => if_neg (by omega))
  have h2 : ∑ w : Fin n, (if ((w : ℕ) = n) then z (m + w) else 0) = 0 :=
    Finset.sum_eq_zero (fun w _ => if_neg (by omega))
  rw [h1, h2]; simp

lemma netOf_bounds (j : ℕ) (hj : j < (netOf Γ).cap.size) :
    (netOf Γ).tl.getD j 0 < (netOf Γ).N ∧ (netOf Γ).hd.getD j 0 < (netOf Γ).N := by
  rw [netOf_size] at hj; rw [netOf_N]
  by_cases h1 : j < m
  · have := tl_lo Γ ⟨j, h1⟩; have := hd_lo Γ ⟨j, h1⟩
    simp only at *; rw [‹(netOf Γ).tl.getD j 0 = _›, ‹(netOf Γ).hd.getD j 0 = _›]
    exact ⟨by have := (Γ.tail ⟨j, h1⟩).isLt; omega, by have := (Γ.head ⟨j, h1⟩).isLt; omega⟩
  · by_cases h2 : j < m + n
    · obtain ⟨w, rfl⟩ : ∃ w, j = m + w := ⟨j - m, by omega⟩
      have := tl_mid Γ ⟨w, by omega⟩; have := hd_mid Γ ⟨w, by omega⟩
      simp only at *; rw [‹(netOf Γ).tl.getD (m + w) 0 = _›, ‹(netOf Γ).hd.getD (m + w) 0 = _›]
      omega
    · obtain ⟨w, rfl⟩ : ∃ w, j = m + n + w := ⟨j - m - n, by omega⟩
      have := tl_hi Γ ⟨w, by omega⟩; have := hd_hi Γ ⟨w, by omega⟩
      simp only at *; rw [‹(netOf Γ).tl.getD (m + n + w) 0 = _›, ‹(netOf Γ).hd.getD (m + n + w) 0 = _›]
      omega

lemma inS_gt (v : ℕ) (hv : n < v) : inS (netOf Γ) z v = 0 := by
  unfold inS
  apply Finset.sum_eq_zero; intro j hj
  have := (netOf_bounds Γ j (Finset.mem_range.1 hj)).2; rw [netOf_N] at this
  rw [if_neg (by omega)]

lemma outS_gt (v : ℕ) (hv : n < v) : outS (netOf Γ) z v = 0 := by
  unfold outS
  apply Finset.sum_eq_zero; intro j hj
  have := (netOf_bounds Γ j (Finset.mem_range.1 hj)).1; rw [netOf_N] at this
  rw [if_neg (by omega)]

end


def toCirc (x : Array ℤ) : Circ n m :=
  ⟨fun e => (x.getD e 0).toNat, fun v => (x.getD (m + v) 0).toNat,
    fun v => (x.getD (m + n + v) 0).toNat⟩

lemma inFlow_cast (Γ : Game n m) (f : Fin m → ℕ) (v : Fin n) :
    (inFlow Γ f v : ℤ) = ∑ e, if Γ.head e = v then (f e : ℤ) else 0 := by
  unfold inFlow; push_cast; rw [Finset.sum_filter]

lemma outFlow_cast (Γ : Game n m) (f : Fin m → ℕ) (v : Fin n) :
    (outFlow Γ f v : ℤ) = ∑ e, if Γ.tail e = v then (f e : ℤ) else 0 := by
  unfold outFlow; push_cast; rw [Finset.sum_filter]

theorem isCirc_toCirc (Γ : Game n m) (x : Array ℤ) (hx : FlowOK (netOf Γ) x) :
    IsCirculation Γ (toCirc x) := by
  obtain ⟨-, hb, hc⟩ := hx
  have hnn : ∀ j, ((x.getD j 0).toNat : ℤ) = x.getD j 0 := fun j => Int.toNat_of_nonneg (hb j).1
  refine ⟨fun e => ?_, fun v => ?_, fun v => ?_, ?_⟩
  · have := (hb e).2; rw [cap_lo] at this
    show (x.getD e 0).toNat ≤ Γ.c e; omega
  · have := (hb (m + n + v)).2; rw [cap_hi] at this
    show (x.getD (m + n + v) 0).toNat ≤ Γ.b v; omega
  · have h := hc v
    have e1 : inSum (netOf Γ) x v = inS (netOf Γ) (fun j => x.getD j 0) v := rfl
    have e2 : outSum (netOf Γ) x v = outS (netOf Γ) (fun j => x.getD j 0) v := rfl
    rw [e1, e2, inS_lt, outS_lt] at h
    have : ((toCirc x : Circ n m).fromS v + inFlow Γ (toCirc x : Circ n m).flow v : ℤ) =
        (outFlow Γ (toCirc x : Circ n m).flow v + (toCirc x : Circ n m).toS v : ℤ) := by
      rw [inFlow_cast, outFlow_cast]
      simp only [toCirc, hnn]
      linarith
    exact_mod_cast this
  · have h := hc n
    have e1 : inSum (netOf Γ) x n = inS (netOf Γ) (fun j => x.getD j 0) n := rfl
    have e2 : outSum (netOf Γ) x n = outS (netOf Γ) (fun j => x.getD j 0) n := rfl
    rw [e1, e2, inS_n, outS_n] at h
    have : (∑ v, ((toCirc x : Circ n m).toS v : ℤ)) = ∑ v, ((toCirc x : Circ n m).fromS v : ℤ) := by
      simp only [toCirc, hnn]; exact h
    exact_mod_cast this


def Yf (y : Circ n m) (j : ℕ) : ℤ :=
  if h : j < m then (y.flow ⟨j, h⟩ : ℤ) else
  if h2 : j < m + n then (y.toS ⟨j - m, by omega⟩ : ℤ) else
  if h3 : j < m + n + n then (y.fromS ⟨j - m - n, by omega⟩ : ℤ) else 0

lemma Yf_lo (y : Circ n m) (e : Fin m) : Yf y e = y.flow e := by
  simp [Yf, e.isLt]

lemma Yf_mid (y : Circ n m) (w : Fin n) : Yf y (m + w) = y.toS w := by
  unfold Yf
  rw [dif_neg (by omega), dif_pos (by omega)]
  congr 2; ext; simp

lemma Yf_hi (y : Circ n m) (w : Fin n) : Yf y (m + n + w) = y.fromS w := by
  unfold Yf
  rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
  congr 2; ext; simp; omega

lemma Yf_cons (Γ : Game n m) (y : Circ n m) (hy : IsCirculation Γ y) (v : ℕ) :
    inS (netOf Γ) (Yf y) v = outS (netOf Γ) (Yf y) v := by
  rcases lt_trichotomy v n with hv | rfl | hv
  · have h := hy.2.2.1 ⟨v, hv⟩
    have h' : ((y.fromS ⟨v, hv⟩ + inFlow Γ y.flow ⟨v, hv⟩ : ℕ) : ℤ) =
        ((outFlow Γ y.flow ⟨v, hv⟩ + y.toS ⟨v, hv⟩ : ℕ) : ℤ) := by rw [h]
    push_cast at h'
    rw [inFlow_cast, outFlow_cast] at h'
    have e1 := inS_lt Γ (Yf y) ⟨v, hv⟩
    have e2 := outS_lt Γ (Yf y) ⟨v, hv⟩
    simp only [Yf_lo] at e1 e2
    have h3 := Yf_hi y ⟨v, hv⟩
    have h4 := Yf_mid y ⟨v, hv⟩
    simp only at h3 h4
    rw [e1, e2, h3, h4]; linarith
  · rw [inS_n, outS_n]
    simp only [Yf_mid, Yf_hi]
    exact_mod_cast hy.2.2.2
  · rw [inS_gt Γ _ v hv, outS_gt Γ _ v hv]

lemma pot_identity (G : Net) (π : ℕ → ℚ) (z : ℕ → ℚ)
    (hb : ∀ j < G.cap.size, G.tl.getD j 0 < G.N ∧ G.hd.getD j 0 < G.N)
    (hc : ∀ v < G.N, inS G z v = outS G z v) :
    ∑ j ∈ Finset.range G.cap.size, (π (G.tl.getD j 0) - π (G.hd.getD j 0)) * z j = 0 := by
  have key : ∀ (t : ℕ → ℕ), (∀ j < G.cap.size, t j < G.N) →
      ∑ j ∈ Finset.range G.cap.size, π (t j) * z j =
        ∑ v ∈ Finset.range G.N, π v * ∑ j ∈ Finset.range G.cap.size, (if t j = v then z j else 0) := by
    intro t ht
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j hj
    simp_rw [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (ht j (Finset.mem_range.1 hj)))]
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, key _ (fun j hj => (hb j hj).1), key _ (fun j hj => (hb j hj).2)]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero; intro v hv
  have := hc v (Finset.mem_range.1 hv)
  unfold inS outS at this
  rw [this]; ring

lemma fwd_mem {G : Net} {x : Array ℤ} {j : ℕ} (hj : j < G.cap.size) (h : x.getD j 0 < G.cap.getD j 0) :
    (⟨G.tl.getD j 0, G.hd.getD j 0, -1, j, true⟩ : ResArc) ∈ resList G x := by
  rw [mem_resList]; refine ⟨hj, ?_⟩; unfold arcsOf; rw [if_pos h]; simp

lemma bwd_mem {G : Net} {x : Array ℤ} {j : ℕ} (hj : j < G.cap.size) (h : 0 < x.getD j 0) :
    (⟨G.hd.getD j 0, G.tl.getD j 0, 1, j, false⟩ : ResArc) ∈ resList G x := by
  rw [mem_resList]; refine ⟨hj, ?_⟩; unfold arcsOf; rw [if_pos h]; simp

/-- LP duality: a flow admitting a potential with nonnegative reduced costs maximizes the total
flow among all capacity-feasible circulations. -/
lemma sum_le_of_potential (G : Net) (x : Array ℤ) (Y : ℕ → ℤ) (π : ℕ → ℚ)
    (hb : ∀ j < G.cap.size, G.tl.getD j 0 < G.N ∧ G.hd.getD j 0 < G.N)
    (hx : FlowOK G x) (hπ : ∀ a ∈ resList G x, π a.dst ≤ π a.src + a.cost)
    (hY : ∀ j < G.cap.size, 0 ≤ Y j ∧ Y j ≤ G.cap.getD j 0)
    (hYc : ∀ v, inS G Y v = outS G Y v) :
    ∑ j ∈ Finset.range G.cap.size, Y j ≤ ∑ j ∈ Finset.range G.cap.size, x.getD j 0 := by
  set z : ℕ → ℚ := fun j => (Y j : ℚ) - (x.getD j 0 : ℚ) with hz
  have hzc : ∀ v < G.N, inS G z v = outS G z v := by
    intro v _
    have h1 := hYc v
    have h2 := hx.2.2 v
    unfold inSum outSum at h2
    unfold inS outS at h1 ⊢
    have e1 : ∑ j ∈ Finset.range G.cap.size, (if G.hd.getD j 0 = v then z j else 0) =
        ((∑ j ∈ Finset.range G.cap.size, (if G.hd.getD j 0 = v then Y j else 0) : ℤ) : ℚ) -
        ((∑ j ∈ Finset.range G.cap.size, (if G.hd.getD j 0 = v then x.getD j 0 else 0) : ℤ) : ℚ) := by
      push_cast; rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp [hz]
    have e2 : ∑ j ∈ Finset.range G.cap.size, (if G.tl.getD j 0 = v then z j else 0) =
        ((∑ j ∈ Finset.range G.cap.size, (if G.tl.getD j 0 = v then Y j else 0) : ℤ) : ℚ) -
        ((∑ j ∈ Finset.range G.cap.size, (if G.tl.getD j 0 = v then x.getD j 0 else 0) : ℤ) : ℚ) := by
      push_cast; rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp [hz]
    rw [e1, e2, h1, h2]
  have hid := pot_identity G π z hb hzc
  have hterm : ∀ j ∈ Finset.range G.cap.size,
      0 ≤ (π (G.tl.getD j 0) - π (G.hd.getD j 0) - 1) * z j := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    obtain ⟨hY0, hY1⟩ := hY j hj'
    obtain ⟨hx0, hx1⟩ := hx.2.1 j
    rcases lt_trichotomy (Y j) (x.getD j 0) with h | h | h
    · have hp := hπ _ (bwd_mem hj' (by omega))
      simp only at hp
      have : z j < 0 := by simp only [hz]; have : (Y j : ℚ) < x.getD j 0 := by exact_mod_cast h
                           linarith
      push_cast at hp
      nlinarith
    · simp [hz, h]
    · have hp := hπ _ (fwd_mem hj' (by omega))
      simp only at hp
      have : 0 < z j := by simp only [hz]; have : (x.getD j 0 : ℚ) < Y j := by exact_mod_cast h
                           linarith
      push_cast at hp
      nlinarith
  have hsum := Finset.sum_nonneg hterm
  simp_rw [sub_mul (π _ - π _), one_mul] at hsum
  rw [Finset.sum_sub_distrib, hid, zero_sub] at hsum
  have : ∑ j ∈ Finset.range G.cap.size, z j ≤ 0 := by linarith
  simp only [hz] at this
  rw [Finset.sum_sub_distrib] at this
  have : ((∑ j ∈ Finset.range G.cap.size, Y j : ℤ) : ℚ) ≤ ((∑ j ∈ Finset.range G.cap.size, x.getD j 0 : ℤ) : ℚ) := by
    push_cast; linarith
  exact_mod_cast this


lemma Yf_bounds (Γ : Game n m) (y : Circ n m) (hy : IsCirculation Γ y) (j : ℕ)
    (hj : j < (netOf Γ).cap.size) : 0 ≤ Yf y j ∧ Yf y j ≤ (netOf Γ).cap.getD j 0 := by
  rw [netOf_size] at hj
  by_cases h1 : j < m
  · have := Yf_lo y ⟨j, h1⟩; have h' := cap_lo Γ ⟨j, h1⟩; simp only at this h'
    rw [this, h']; exact ⟨by positivity, by exact_mod_cast hy.1 _⟩
  · by_cases h2 : j < m + n
    · obtain ⟨w, rfl⟩ : ∃ w, j = m + w := ⟨j - m, by omega⟩
      have := Yf_mid y ⟨w, by omega⟩; have h' := cap_mid Γ ⟨w, by omega⟩; simp only at this h'
      rw [this, h']
      refine ⟨by positivity, ?_⟩
      have a1 : y.toS ⟨w, by omega⟩ ≤ ∑ v, y.toS v :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      have a2 : ∑ v, y.fromS v ≤ ∑ v, Γ.b v := Finset.sum_le_sum (fun v _ => hy.2.1 v)
      have : y.toS ⟨w, by omega⟩ ≤ ∑ v, Γ.b v := by rw [hy.2.2.2] at a1; omega
      exact_mod_cast this
    · obtain ⟨w, rfl⟩ : ∃ w, j = m + n + w := ⟨j - m - n, by omega⟩
      have := Yf_hi y ⟨w, by omega⟩; have h' := cap_hi Γ ⟨w, by omega⟩; simp only at this h'
      rw [this, h']; exact ⟨by positivity, by exact_mod_cast hy.2.1 _⟩

theorem isMax_toCirc (Γ : Game n m) (x : Array ℤ) (hx : FlowOK (netOf Γ) x) (π : ℕ → ℚ)
    (hπ : ∀ a ∈ resList (netOf Γ) x, π a.dst ≤ π a.src + a.cost) :
    IsMaxCirculation Γ (toCirc x) := by
  refine ⟨isCirc_toCirc Γ x hx, fun y hy => ?_⟩
  have hle := sum_le_of_potential (netOf Γ) x (Yf y) π (netOf_bounds Γ) hx hπ
    (Yf_bounds Γ y hy) (Yf_cons Γ y hy)
  rw [netOf_size, sum_split, sum_split] at hle
  simp only [Yf_lo, Yf_mid, Yf_hi] at hle
  have hnn : ∀ j, ((x.getD j 0).toNat : ℤ) = x.getD j 0 := fun j => Int.toNat_of_nonneg (hx.2.1 j).1
  have : (circValue y : ℤ) ≤ (circValue (toCirc x : Circ n m) : ℤ) := by
    unfold circValue; push_cast
    simp only [toCirc, hnn]
    exact hle
  exact_mod_cast this

end FlowAllocationGames.UnitRanking.MC

-- ===== Final =====

namespace FlowAllocationGames.UnitRanking.MC

variable {n m : ℕ}

lemma size_two_le_bnd (V : ℕ) : Nat.size V + 2 ≤ bnd V := by
  unfold bnd
  calc Nat.size V + 2 ≤ 2 * (Nat.size V + 2) + 1 := by omega
    _ ≤ (2 * (Nat.size V + 2) + 1) ^ 2 := Nat.le_self_pow (by norm_num) _

lemma bitSize_le_bnd {k V : ℕ} (h : k ≤ V) : bitSize k + 1 ≤ bnd V := by
  unfold bitSize; have := Nat.size_le_size h; have := size_two_le_bnd V; omega

lemma getD_out {α : Type} (a : Array α) (j : ℕ) (d : α) (h : a.size ≤ j) : a.getD j d = d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h, Option.getD_none]

lemma netOf_cap (Γ : Game n m) (V : ℕ) (hb : ∀ v, Γ.b v ≤ V) (hc : ∀ e, Γ.c e ≤ V)
    (hs : ∑ v, (Γ.b v : ℤ) ≤ V) (j : ℕ) :
    0 ≤ (netOf Γ).cap.getD j 0 ∧ (netOf Γ).cap.getD j 0 ≤ V := by
  by_cases hj : j < m + n + n
  · by_cases h1 : j < m
    · have h' := cap_lo Γ ⟨j, h1⟩; simp only at h'
      rw [h']; exact ⟨by positivity, by exact_mod_cast hc _⟩
    · by_cases h2 : j < m + n
      · obtain ⟨w, rfl⟩ : ∃ w, j = m + w := ⟨j - m, by omega⟩
        have h' := cap_mid Γ ⟨w, by omega⟩; simp only at h'
        rw [h']; exact ⟨Finset.sum_nonneg (fun _ _ => by positivity), hs⟩
      · obtain ⟨w, rfl⟩ : ∃ w, j = m + n + w := ⟨j - m - n, by omega⟩
        have h' := cap_hi Γ ⟨w, by omega⟩; simp only at h'
        rw [h']; exact ⟨by positivity, by exact_mod_cast hb _⟩
  · rw [getD_out _ _ _ (by rw [netOf_size]; omega)]; exact ⟨le_rfl, by positivity⟩

def TTot (n m : ℕ) : ℕ :=
  TBuild n m + (maxCircFuel n m * (1 + TMMC (m + n + n) (n + 1) + (n + 1) * 5) + ((m + n + n) * 1))

lemma steps_lt_fuel (Γ : Game n m) (k : ℕ) (x : Array ℤ) (h : Steps (netOf Γ) k x) :
    k < maxCircFuel n m := by
  have := chain_bound _ k x h
  rw [netOf_N, netOf_size] at this
  unfold maxCircFuel
  have h1 : (n + 1) * Nat.size (n + 1) * (m + n + n + 1) ≤
      (m + 2 * n + 1) * (n + 2) * (Nat.size (n + 1) + 2) := by
    have e : (m + n + n + 1) = (m + 2 * n + 1) := by ring
    rw [e]
    calc (n + 1) * Nat.size (n + 1) * (m + 2 * n + 1)
        = (m + 2 * n + 1) * (n + 1) * Nat.size (n + 1) := by ring
      _ ≤ (m + 2 * n + 1) * (n + 2) * (Nat.size (n + 1) + 2) := by gcongr <;> omega
  have h2 : 1 ≤ (m + 2 * n + 1) * (n + 2) * (Nat.size (n + 1) + 2) :=
    Nat.one_le_iff_ne_zero.2 (by positivity)
  have e : 4 * (m + 2 * n + 1) * (n + 2) * (Nat.size (n + 1) + 2) =
      4 * ((m + 2 * n + 1) * (n + 2) * (Nat.size (n + 1) + 2)) := by ring
  rw [e]
  omega

theorem maxCirc_HT (Γ : Game n m) (V : ℕ) (hb : ∀ v, Γ.b v ≤ V) (hc : ∀ e, Γ.c e ≤ V)
    (hs : ∑ v, (Γ.b v : ℤ) ≤ V) (hn : n ≤ V)
    (hNV : 2 * (n + 1) * (n + 1) + 2 * (n + 1) ≤ V) :
    HT (maxCirc Γ) (IsMaxCirculation Γ) (TTot n m) (bnd V) := by
  unfold maxCirc TTot
  refine HT.bind_le (buildNet_HT Γ V (bnd V) (fun v => bitSize_le_bnd (hb v))
    (fun e => bitSize_le_bnd (hc e)) (fun e => bitSize_le_bnd (by have := (Γ.tail e).isLt; omega))
    (fun e => bitSize_le_bnd (by have := (Γ.head e).isLt; omega)) hs le_rfl) ?_ le_rfl
  rintro G rfl
  have hcap := netOf_cap Γ V hb hc hs
  have hx0 : FlowOK (netOf Γ) (Array.replicate (netOf Γ).cap.size 0) := by
    refine ⟨by simp, fun j => ?_, fun v => ?_⟩
    · have : (Array.replicate (netOf Γ).cap.size (0 : ℤ)).getD j 0 = 0 := by
        rw [getD_replicate]; split_ifs <;> rfl
      rw [this]; exact ⟨le_rfl, (hcap j).1⟩
    · unfold inSum outSum
      rw [Finset.sum_eq_zero, Finset.sum_eq_zero] <;> intro j hj <;> rw [getD_replicate] <;>
        split_ifs <;> rfl
  have hloop := cancelLoop_HT (netOf Γ) V (bnd V)
    (fun j => by have := hcap j; omega) (netOf_bounds Γ) (by rw [netOf_N]; exact hNV) le_rfl
    (maxCircFuel n m) _ hx0 (fun k hk => steps_lt_fuel Γ k _ hk)
  have eT : maxCircFuel n m * (1 + TMMC (netOf Γ).cap.size (netOf Γ).N + (netOf Γ).N * 5) =
      maxCircFuel n m * (1 + TMMC (m + n + n) (n + 1) + (n + 1) * 5) := by rw [netOf_size, netOf_N]
  rw [eT] at hloop
  refine HT.bind_le hloop ?_ le_rfl
  rintro x ⟨hx, π, hπ⟩
  have hxs : x.size = m + n + n := by rw [hx.1, netOf_size]
  refine HT.bind_le (T2 := 0) (HT.forIn_list (List.range x.size) PUnit.unit _ (fun _ _ => True) 1 (bnd V)
    trivial ?_) ?_ (by rw [List.length_range, hxs]; simp)
  · intro pre j suf b _ _
    refine HT.tick_bind_le (T := 0) ?_ (HT.pure_le ⟨_, rfl, trivial⟩) le_rfl
    have h1 := hx.2.1 j; have h2 := hcap j
    have := bitSizeZ_le (z := x.getD j 0) (V := V) (by omega)
    have := size_two_le_bnd V
    omega
  · intro _ _
    exact HT.pure_le (isMax_toCirc Γ x hx π hπ)

end FlowAllocationGames.UnitRanking.MC

namespace FlowAllocationGames.UnitRanking.MC

lemma TTot_le (n m : ℕ) : TTot n m ≤ 1788 * (n + m + 1) ^ 5 := by
  set L := n + m + 1 with hL
  have hL1 : 1 ≤ L := by omega
  have hs : Nat.size (n + 1) ≤ L := by
    rw [Nat.size_le]; have := Nat.lt_two_pow_self (n := n + 1)
    calc n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hF : maxCircFuel n m ≤ 48 * L ^ 3 := by
    unfold maxCircFuel
    calc 4 * (m + 2 * n + 1) * (n + 2) * (Nat.size (n + 1) + 2) ≤ 4 * (2 * L) * (2 * L) * (3 * L) := by
          gcongr <;> omega
      _ = 48 * L ^ 3 := by ring
  have hT : 1 + TMMC (m + n + n) (n + 1) + (n + 1) * 5 ≤ 37 * L ^ 2 := by
    unfold TMMC
    calc 1 + ((m + n + n) * 3 + (n + 1) * (1 + 2 * (m + n + n) * 3) +
          ((n + 1) * (1 + (n + 1) * 5 + 3) + (1 + (n + 1) * (1 + (n + 1))))) + (n + 1) * 5
        ≤ 1 + ((2 * L) * 3 + L * (1 + 2 * (2 * L) * 3) +
          (L * (1 + L * 5 + 3) + (1 + L * (1 + L)))) + L * 5 := by gcongr <;> omega
      _ ≤ 37 * L ^ 2 := by nlinarith
  have hB : TBuild n m ≤ 10 * L := by unfold TBuild; omega
  unfold TTot
  calc TBuild n m + (maxCircFuel n m * (1 + TMMC (m + n + n) (n + 1) + (n + 1) * 5) + (m + n + n) * 1)
      ≤ 10 * L + (48 * L ^ 3 * (37 * L ^ 2) + 2 * L) :=
        Nat.add_le_add hB (Nat.add_le_add (Nat.mul_le_mul hF hT) (by omega))
    _ ≤ 1788 * L ^ 5 := by
        have : L ≤ L ^ 5 := Nat.le_self_pow (by norm_num) L
        nlinarith

end FlowAllocationGames.UnitRanking.MC

namespace FlowAllocationGames.UnitRanking.MC

lemma le_two_pow_input {n m : ℕ} (Γ : Game n m) (k : ℕ) (hk : bitSize k ≤ inputSize Γ) :
    k < 2 ^ inputSize Γ := by
  calc k < 2 ^ Nat.size k := Nat.lt_size_self k
    _ ≤ 2 ^ inputSize Γ := Nat.pow_le_pow_right (by norm_num) (by unfold bitSize at hk; omega)

theorem maxCirc_spec' :
    ∃ C k : ℕ, ∀ {n m : ℕ} (Γ : Game n m),
      IsMaxCirculation Γ ((maxCirc Γ).run ⟨0, 0⟩).1 ∧
      ((maxCirc Γ).run ⟨0, 0⟩).2.bits ≤ C * (inputSize Γ + 1) ^ k ∧
      ((maxCirc Γ).run ⟨0, 0⟩).2.ops ≤ C * (n + m + 1) ^ k := by
  refine ⟨302172, 8, fun {n m} Γ => ?_⟩
  set I := inputSize Γ with hI
  have hnm : n + m ≤ I := by unfold inputSize at hI; omega
  have hbI : ∀ v, Γ.b v < 2 ^ I := fun v => le_two_pow_input Γ _ (by
    unfold inputSize at hI
    have := Finset.single_le_sum (f := fun v => bitSize (Γ.b v)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ v)
    omega)
  have hcI : ∀ e, Γ.c e < 2 ^ I := fun e => le_two_pow_input Γ _ (by
    unfold inputSize at hI
    have := Finset.single_le_sum (f := fun e => bitSize (Γ.c e)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ e)
    omega)
  set V := 2 ^ (2 * I + 3) with hV
  have hIV : 2 ^ I ≤ V := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hn2 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h2n : 2 ^ n ≤ 2 ^ I := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hs : ∑ v, (Γ.b v : ℤ) ≤ V := by
    have : ∑ v, Γ.b v ≤ V := by
      calc ∑ v, Γ.b v ≤ ∑ _v : Fin n, 2 ^ I := Finset.sum_le_sum (fun v _ => (hbI v).le)
        _ = n * 2 ^ I := by simp
        _ ≤ 2 ^ I * 2 ^ I := Nat.mul_le_mul (by omega) le_rfl
        _ = 2 ^ (2 * I) := by rw [← pow_add]; ring_nf
        _ ≤ V := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  have hNV : 2 * (n + 1) * (n + 1) + 2 * (n + 1) ≤ V := by
    have h1 : (n + 1) ≤ 2 ^ I := hn2.trans h2n
    calc 2 * (n + 1) * (n + 1) + 2 * (n + 1) ≤ 2 * 2 ^ I * 2 ^ I + 2 * 2 ^ I * 2 ^ I := by
          have : 1 ≤ 2 ^ I := Nat.one_le_two_pow
          gcongr; nlinarith
      _ = 2 ^ (2 * I + 2) := by rw [pow_add, mul_comm 2 I, pow_mul]; ring
      _ ≤ V := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hH := maxCirc_HT Γ V (fun v => (hbI v).le.trans hIV) (fun e => (hcI e).le.trans hIV) hs
    (by omega) hNV ⟨0, 0⟩
  obtain ⟨h1, h2, h3⟩ := hH
  have hbnd : bnd V = (4 * I + 13) ^ 2 := by
    unfold bnd; rw [hV, Nat.size_pow]; ring
  have hT := TTot_le n m
  have hL : n + m + 1 ≤ I + 1 := by omega
  refine ⟨h1, ?_, ?_⟩
  · simp only [zero_add] at h3
    calc _ ≤ TTot n m * bnd V := h3
      _ ≤ 1788 * (n + m + 1) ^ 5 * (169 * (I + 1) ^ 2) := by
          rw [hbnd]; gcongr; nlinarith
      _ ≤ 1788 * (I + 1) ^ 5 * (169 * (I + 1) ^ 2) := by gcongr
      _ = 302172 * (I + 1) ^ 7 := by ring
      _ ≤ 302172 * (I + 1) ^ 8 := by gcongr; omega; omega
  · simp only [zero_add] at h2
    calc _ ≤ TTot n m := h2
      _ ≤ 1788 * (n + m + 1) ^ 5 := hT
      _ ≤ 302172 * (n + m + 1) ^ 8 := by gcongr; norm_num; omega; omega

end FlowAllocationGames.UnitRanking.MC


open FlowAllocationGames.UnitRanking in
theorem solution :
    ∃ C k : ℕ, ∀ {n m : ℕ} (Γ : Game n m),
      IsMaxCirculation Γ ((maxCirc Γ).run ⟨0, 0⟩).1 ∧
      ((maxCirc Γ).run ⟨0, 0⟩).2.bits ≤ C * (inputSize Γ + 1) ^ k ∧
      ((maxCirc Γ).run ⟨0, 0⟩).2.ops ≤ C * (n + m + 1) ^ k :=
  FlowAllocationGames.UnitRanking.MC.maxCirc_spec'
