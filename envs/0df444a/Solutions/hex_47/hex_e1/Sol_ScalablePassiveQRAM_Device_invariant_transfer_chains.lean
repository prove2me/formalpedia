-- Prove2me | solution 1 for ScalablePassiveQRAM.Device.invariant_transfer_chains
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:00:29.784907+00:00
-- url     : https://prove2.me/submissions/79eb0962-559c-42c8-9c71-59904ce0f25c

import Definitions.hex_20.hex_d7.Def_ScalablePassiveQRAM_Device_Energy
import Theorems.hex_55.hex_2c.Thm_ScalablePassiveQRAM_Device_valid_states
import Theorems.hex_90.hex_77.Thm_ScalablePassiveQRAM_Device_unique_predecessor
import Mathlib
open scoped BigOperators Matrix
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device
local instance BRsolDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance BRsolDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

theorem BR_ket_apply {a : Type} [inst : DecidableEq a] (x y : a) :
    @ket a inst x y = if y = x then 1 else 0 := by
  unfold ket; split_ifs <;> simp_all

def BRel {n : ℕ} (q : Qubit n) (o i : Bool) : Op (Basis n) :=
  fun y c => if (∀ r, r ≠ q → y r = c r) ∧ y q = o ∧ c q = i then 1 else 0

theorem BR_onQubit_outer {n : ℕ} (q : Qubit n) (o i : Bool) [inst : DecidableEq Bool] :
    onQubit q (outer (@ket Bool inst o) (@ket Bool inst i)) = BRel q o i := by
  ext y c
  unfold onQubit outer BRel
  simp only [BR_ket_apply]
  split_ifs <;> simp_all

theorem BR_raising {n : ℕ} (q : Qubit n) : raising q = BRel q true false := by
  unfold raising; exact BR_onQubit_outer q true false

theorem BR_lowering {n : ℕ} (q : Qubit n) : lowering q = BRel q false true := by
  unfold lowering; rw [BR_raising]
  ext y c
  simp only [Matrix.conjTranspose_apply, BRel]
  have : ((∀ r, r ≠ q → c r = y r) ∧ c q = true ∧ y q = false) ↔
      ((∀ r, r ≠ q → y r = c r) ∧ y q = false ∧ c q = true) := by
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨fun r hr => (h1 r hr).symm, h3, h2⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨fun r hr => (h1 r hr).symm, h3, h2⟩
  by_cases h : (∀ r, r ≠ q → y r = c r) ∧ y q = false ∧ c q = true
  · rw [if_pos (this.2 h), if_pos h]; simp
  · rw [if_neg (fun h' => h (this.1 h')), if_neg h]; simp

def BRgm {n : ℕ} (g : List (Qubit n × Bool × Bool)) : Op (Basis n) :=
  (g.map fun e => BRel e.1 e.2.1 e.2.2).prod

def BRcond {n : ℕ} (g : List (Qubit n × Bool × Bool)) (y c : Basis n) : Prop :=
  (∀ r, r ∉ g.map Prod.fst → y r = c r) ∧ ∀ e ∈ g, y e.1 = e.2.1 ∧ c e.1 = e.2.2

theorem BRgm_apply {n : ℕ} (g : List (Qubit n × Bool × Bool)) (hg : (g.map Prod.fst).Nodup)
    (y c : Basis n) : BRgm g y c = if BRcond g y c then 1 else 0 := by
  induction g generalizing y with
  | nil =>
    simp only [BRgm, List.map_nil, List.prod_nil, Matrix.one_apply, BRcond, List.not_mem_nil,
      not_false_eq_true, forall_const, false_imp_iff, implies_true, and_true]
    have : (y = c) ↔ ∀ r, y r = c r := funext_iff
    by_cases h : y = c
    · rw [if_pos h, if_pos (this.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]
  | cons e g ih =>
    rw [List.map_cons, List.nodup_cons] at hg
    obtain ⟨hq, hg⟩ := hg
    have hrw : BRgm (e :: g) = BRel e.1 e.2.1 e.2.2 * BRgm g := by
      simp [BRgm, List.map_cons, List.prod_cons]
    rw [hrw, Matrix.mul_apply]
    set z0 : Basis n := Function.update y e.1 e.2.2 with hz0
    rw [Finset.sum_eq_single z0]
    · rw [ih hg z0]
      have hz0q : z0 e.1 = e.2.2 := by simp [hz0]
      have hz0r : ∀ r, r ≠ e.1 → z0 r = y r := fun r hr => by simp [hz0, hr]
      have hiff : (y e.1 = e.2.1 ∧ BRcond g z0 c) ↔ BRcond (e :: g) y c := by
        unfold BRcond
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨fun r hr => ?_, ?_⟩
          · simp only [List.map_cons, List.mem_cons, not_or] at hr
            rw [← hz0r r hr.1]; exact h2 r hr.2
          · intro e' he'
            rcases List.mem_cons.1 he' with rfl | he'
            · refine ⟨h1, ?_⟩
              have := h2 e'.1 hq; rw [hz0q] at this; exact this.symm
            · have hne : e'.1 ≠ e.1 := by
                intro h; apply hq; rw [← h]; exact List.mem_map_of_mem he'
              rw [← hz0r _ hne]; exact h3 e' he'
        · rintro ⟨h2, h3⟩
          refine ⟨(h3 e (List.mem_cons_self)).1, fun r hr => ?_, fun e' he' => ?_⟩
          · by_cases hre : r = e.1
            · subst hre; rw [hz0q]; exact (h3 e (List.mem_cons_self)).2.symm
            · rw [hz0r r hre]; apply h2
              simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨hre, hr⟩
          · have hne : e'.1 ≠ e.1 := by
              intro h; apply hq; rw [← h]; exact List.mem_map_of_mem he'
            rw [hz0r _ hne]; exact h3 e' (List.mem_cons_of_mem _ he')
      have hel : BRel e.1 e.2.1 e.2.2 y z0 = if y e.1 = e.2.1 then 1 else 0 := by
        unfold BRel
        by_cases h : y e.1 = e.2.1
        · rw [if_pos ⟨fun r hr => (hz0r r hr).symm, h, hz0q⟩, if_pos h]
        · rw [if_neg (fun h' => h h'.2.1), if_neg h]
      rw [hel]
      by_cases h1 : y e.1 = e.2.1
      · by_cases h2 : BRcond g z0 c
        · rw [if_pos h1, if_pos h2, if_pos (hiff.1 ⟨h1, h2⟩)]; simp
        · rw [if_pos h1, if_neg h2, if_neg (fun h' => h2 (hiff.2 h').2)]; simp
      · rw [if_neg h1, if_neg (fun h' => h1 (hiff.2 h').1)]; simp
    · intro z _ hz
      have : BRel e.1 e.2.1 e.2.2 y z = 0 := by
        unfold BRel
        rw [if_neg]
        rintro ⟨h1, _, h3⟩
        apply hz; funext r
        by_cases hr : r = e.1
        · subst hr; simp [hz0, h3]
        · rw [← h1 r hr]; simp [hz0, hr]
      rw [this, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

def BRLoc {n : ℕ} (S : Finset (Qubit n)) (M : Op (Basis n)) : Prop :=
  (∀ y c, M y c ≠ 0 → ∀ r ∉ S, y r = c r) ∧
  (∀ y c y' c', (∀ r ∈ S, y r = y' r) → (∀ r ∈ S, c r = c' r) → (∀ r ∉ S, y r = c r) →
    (∀ r ∉ S, y' r = c' r) → M y c = M y' c')

theorem BRLoc.transplant {n : ℕ} {S : Finset (Qubit n)} {M : Op (Basis n)} (h : BRLoc S M)
    {y c y' c' : Basis n} (hy : ∀ r ∈ S, y r = y' r) (hc : ∀ r ∈ S, c r = c' r)
    (hoff : ∀ r ∉ S, (y r = c r ↔ y' r = c' r)) : M y c = M y' c' := by
  by_cases ha : ∀ r ∉ S, y r = c r
  · exact h.2 y c y' c' hy hc ha (fun r hr => (hoff r hr).1 (ha r hr))
  · push Not at ha
    obtain ⟨r, hr, hne⟩ := ha
    have h1 : M y c = 0 := by
      by_contra h0; exact hne (h.1 y c h0 r hr)
    have h2 : M y' c' = 0 := by
      by_contra h0; exact hne ((hoff r hr).2 (h.1 y' c' h0 r hr))
    rw [h1, h2]

theorem BRLoc_add {n : ℕ} {S : Finset (Qubit n)} {M N : Op (Basis n)} (hM : BRLoc S M)
    (hN : BRLoc S N) : BRLoc S (M + N) := by
  refine ⟨fun y c h r hr => ?_, fun y c y' c' h1 h2 h3 h4 => ?_⟩
  · by_contra hne
    apply h
    have a : M y c = 0 := by by_contra h0; exact hne (hM.1 y c h0 r hr)
    have b : N y c = 0 := by by_contra h0; exact hne (hN.1 y c h0 r hr)
    simp [a, b]
  · simp only [Matrix.add_apply]; rw [hM.2 y c y' c' h1 h2 h3 h4, hN.2 y c y' c' h1 h2 h3 h4]

theorem BRLoc_zero {n : ℕ} (S : Finset (Qubit n)) : BRLoc S (0 : Op (Basis n)) :=
  ⟨fun y c h => absurd rfl h, fun _ _ _ _ _ _ _ _ => rfl⟩

theorem BRLoc_smul {n : ℕ} {S : Finset (Qubit n)} {M : Op (Basis n)} (a : ℂ) (hM : BRLoc S M) :
    BRLoc S (a • M) := by
  refine ⟨fun y c h r hr => ?_, fun y c y' c' h1 h2 h3 h4 => ?_⟩
  · apply hM.1 y c _ r hr; intro h0; apply h; simp [h0]
  · simp only [Matrix.smul_apply]; rw [hM.2 y c y' c' h1 h2 h3 h4]

theorem BRLoc_ct {n : ℕ} {S : Finset (Qubit n)} {M : Op (Basis n)} (hM : BRLoc S M) :
    BRLoc S M.conjTranspose := by
  refine ⟨fun y c h r hr => ?_, fun y c y' c' h1 h2 h3 h4 => ?_⟩
  · simp only [Matrix.conjTranspose_apply] at h
    exact (hM.1 c y (fun h0 => h (by simp [h0])) r hr).symm
  · simp only [Matrix.conjTranspose_apply]
    rw [hM.2 c y c' y' h2 h1 (fun r hr => (h3 r hr).symm) (fun r hr => (h4 r hr).symm)]

theorem BRLoc_gm {n : ℕ} {S : Finset (Qubit n)} (g : List (Qubit n × Bool × Bool))
    (hg : (g.map Prod.fst).Nodup) (hS : ∀ e ∈ g, e.1 ∈ S) : BRLoc S (BRgm g) := by
  refine ⟨fun y c h r hr => ?_, fun y c y' c' h1 h2 h3 h4 => ?_⟩
  · rw [BRgm_apply g hg] at h
    have hc : BRcond g y c := by by_contra h0; exact h (if_neg h0)
    apply hc.1
    intro hm
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
    exact hr (hS e he)
  · rw [BRgm_apply g hg, BRgm_apply g hg]
    have : BRcond g y c ↔ BRcond g y' c' := by
      unfold BRcond
      constructor
      · rintro ⟨a, b⟩
        refine ⟨fun r hr => ?_, fun e he => ?_⟩
        · by_cases hrS : r ∈ S
          · rw [← h1 r hrS, ← h2 r hrS]; exact a r hr
          · exact h4 r hrS
        · rw [← h1 _ (hS e he), ← h2 _ (hS e he)]; exact b e he
      · rintro ⟨a, b⟩
        refine ⟨fun r hr => ?_, fun e he => ?_⟩
        · by_cases hrS : r ∈ S
          · rw [h1 r hrS, h2 r hrS]; exact a r hr
          · exact h3 r hrS
        · rw [h1 _ (hS e he), h2 _ (hS e he)]; exact b e he
    by_cases hc : BRcond g y c
    · rw [if_pos hc, if_pos (this.1 hc)]
    · rw [if_neg hc, if_neg (fun h' => hc (this.2 h'))]

def BRsrc (n : ℕ) : Operation → ℕ
  | .exchange _ _ d => d
  | .route d down _ => if down then d else d + 1
  | .read => n

def BRchain (n : ℕ) : ℕ → List Operation → ℕ → Prop
  | a, [], b => a = b
  | a, op :: ops, b => BRsrc n op = a ∧ BRchain n (op.targetDepth n) ops b

theorem BRchain_append {n : ℕ} : ∀ {a m b : ℕ} {l1 l2 : List Operation},
    BRchain n a l1 m → BRchain n m l2 b → BRchain n a (l1 ++ l2) b
  | a, m, b, [], l2, h1, h2 => by simp only [BRchain] at h1; subst h1; simpa using h2
  | a, m, b, op :: ops, l2, h1, h2 => by
    simp only [BRchain, List.cons_append] at h1 ⊢
    exact ⟨h1.1, BRchain_append h1.2 h2⟩

theorem BRchain_flatMap {n a : ℕ} {α : Type} (f : α → List Operation) :
    ∀ (ks : List α), (∀ k ∈ ks, BRchain n a (f k) a) → BRchain n a (ks.flatMap f) a
  | [], _ => by simp [BRchain]
  | k :: ks, h => by
    rw [List.flatMap_cons]
    exact BRchain_append (h k List.mem_cons_self)
      (BRchain_flatMap f ks (fun k' hk' => h k' (List.mem_cons_of_mem _ hk')))

theorem BRchain_down {n : ℕ} (bit : Bool) : ∀ k : ℕ,
    BRchain n 0 ((List.range k).map fun d => Operation.route d true bit) k
  | 0 => by simp [BRchain]
  | k + 1 => by
    rw [List.range_succ, List.map_append]
    refine BRchain_append (BRchain_down bit k) ?_
    simp [BRchain, BRsrc, Operation.targetDepth]

theorem BRchain_up {n : ℕ} (bit : Bool) : ∀ k : ℕ,
    BRchain n k ((List.range k).reverse.map fun d => Operation.route d false bit) 0
  | 0 => by simp [BRchain]
  | k + 1 => by
    rw [List.range_succ, List.reverse_append, List.map_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append, BRchain, BRsrc, Operation.targetDepth]
    exact ⟨by simp, BRchain_up bit k⟩

theorem BRchain_load (n k : ℕ) : BRchain n 0 (load k) 0 := by
  unfold load
  refine BRchain_append (BRchain_append (BRchain_append ?_ (BRchain_down true k)) ?_) (BRchain_up false k)
  · simp [BRchain, BRsrc, Operation.targetDepth]
  · simp [BRchain, BRsrc, Operation.targetDepth]

theorem BRchain_query (n : ℕ) : BRchain n 0 (query n) 0 := by
  unfold query
  refine BRchain_append (BRchain_append (BRchain_append (BRchain_append ?_ (BRchain_down true n)) ?_)
    (BRchain_up true n)) ?_
  · simp [BRchain, BRsrc, Operation.targetDepth]
  · simp [BRchain, BRsrc, Operation.targetDepth]
  · simp [BRchain, BRsrc, Operation.targetDepth]

theorem BRchain_unload (n k : ℕ) : BRchain n 0 (unload n k) 0 := by
  unfold unload
  refine BRchain_append (BRchain_append (BRchain_append (BRchain_down false k) ?_) (BRchain_up true k)) ?_
  · simp [BRchain, BRsrc, Operation.targetDepth]
  · simp [BRchain, BRsrc, Operation.targetDepth]

theorem BRchain_schedule (n : ℕ) : BRchain n 0 (schedule n) 0 := by
  unfold schedule
  refine BRchain_append (BRchain_append ?_ (BRchain_query n)) ?_
  · exact BRchain_flatMap _ _ (fun k _ => BRchain_load n k)
  · exact BRchain_flatMap _ _ (fun k _ => BRchain_unload n k)

theorem BRchain_get {n : ℕ} : ∀ {a b : ℕ} {l : List Operation}, BRchain n a l b →
    ∀ k (hk : k < l.length), BRsrc n l[k] = if h : k = 0 then a else (l[k-1]'(by omega)).targetDepth n
  | a, b, [], _, k, hk => by simp at hk
  | a, b, op :: ops, h, 0, _ => by simp only [BRchain] at h; simpa using h.1
  | a, b, op :: ops, h, k + 1, hk => by
    simp only [BRchain] at h
    have := BRchain_get h.2 k (by simpa using hk)
    simp only [List.getElem_cons_succ, Nat.add_one_ne_zero, dite_false, Nat.add_sub_cancel]
    rw [this]
    rcases k with _ | k
    · simp
    · simp

theorem BR_layerDepth_src {n k : ℕ} {op : Operation} (h : (schedule n)[k]? = some op) :
    layerDepth n k = BRsrc n op := by
  have hk : k < (schedule n).length := by
    rcases (List.getElem?_eq_some_iff.1 h) with ⟨hk, _⟩; exact hk
  have hop : (schedule n)[k] = op := (List.getElem?_eq_some_iff.1 h).2
  have := BRchain_get (BRchain_schedule n) k hk
  rw [hop] at this
  rw [this]
  rcases k with _ | k
  · simp [layerDepth]
  · simp only [Nat.add_one_ne_zero, dite_false, Nat.add_sub_cancel, layerDepth]
    rw [List.getElem?_eq_getElem (by omega)]
    simp

theorem BR_layerDepth_tgt {n k : ℕ} {op : Operation} (h : (schedule n)[k]? = some op) :
    layerDepth n (k+1) = op.targetDepth n := by
  simp [layerDepth, h]

def BRexOK : Operation → Prop
  | .exchange (.address _) _ d => d = 0
  | .exchange .bus _ d => d = 0
  | .exchange (.switch d' _) _ d => d' = d
  | _ => True

theorem BR_exOK_schedule (n : ℕ) : ∀ op ∈ schedule n, BRexOK op := by
  intro op hop
  simp only [schedule, load, query, unload, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_range, List.mem_singleton, List.mem_reverse] at hop
  rcases hop with ((⟨k, _, (((h | ⟨d, _, h⟩) | h) | ⟨d, _, h⟩)⟩ |
      ((((h | ⟨d, _, h⟩) | h) | ⟨d, _, h⟩) | h)) | ⟨k, _, (((⟨d, _, h⟩ | h) | ⟨d, _, h⟩) | h)⟩) <;>
    subst h <;> simp [BRexOK]

theorem BR_get_some {n k : ℕ} (hk : k < length n) : ∃ op, (schedule n)[k]? = some op :=
  ⟨_, List.getElem?_eq_getElem hk⟩

theorem BR_get_mem {n k : ℕ} {op : Operation} (h : (schedule n)[k]? = some op) : op ∈ schedule n :=
  List.mem_of_getElem? h

theorem BR_mem_trans {n k : ℕ} {t : Transition n} (ht : t ∈ transitions n k) :
    (∃ (r : ExchangePort) (d : ℕ) (v : Address d) (c : Bool) (q : Qubit n), (schedule n)[k]? = some (.exchange r true d) ∧
      exchangeQ n (bits d v) r c = some q ∧
      t = monomial [(carrierQ n (k+1) (bits d v) (bitFlavor c),true),
          (carrierQ n k (bits d v) 0,false), (q,false)]) ∨
    (∃ (r : ExchangePort) (d : ℕ) (v : Address d) (c : Bool) (q : Qubit n), (schedule n)[k]? = some (.exchange r false d) ∧
      exchangeQ n (bits d v) r c = some q ∧
      t = monomial [(carrierQ n (k+1) (bits d v) 0,true),
          (carrierQ n k (bits d v) (bitFlavor c),false), (q,true)]) ∨
    (∃ (d : ℕ) (down bit : Bool) (v : Address d) (c : Bool) (s : Fin 3) (old new : Qubit n) (ch : ℕ → Bool),
      (schedule n)[k]? = some (.route d down bit) ∧ s ∈ flavors bit ∧
      (∀ i, i ≠ d → ch i = bits d v i) ∧ ch d = c ∧
      switchQ n d (routeCount n k d) (bits d v) c = some old ∧
      switchQ n d (routeCount n k d + 1) (bits d v) c = some new ∧
      t = monomial [(carrierQ n (k+1) (if down then ch else bits d v) s,true),
            (carrierQ n k (if down then bits d v else ch) s,false), (old,false), (new,true)]) ∨
    (∃ (x' : Address n) (c : Bool), (schedule n)[k]? = some .read ∧
      t.operator = raising (carrierQ n (k+1) (bits n x') (bitFlavor c)) *
          lowering (carrierQ n k (bits n x') (bitFlavor c)) * BRel (memoryQ n x') false false +
        raising (carrierQ n (k+1) (bits n x') (bitFlavor (!c))) *
          lowering (carrierQ n k (bits n x') (bitFlavor c)) * BRel (memoryQ n x') true true ∧
      ∀ q, q ∈ t.support ↔ (q = carrierQ n k (bits n x') (bitFlavor c) ∨
        q = carrierQ n (k+1) (bits n x') 1 ∨ q = carrierQ n (k+1) (bits n x') 2 ∨ q = memoryQ n x')) := by
  unfold transitions at ht
  rcases hs : (schedule n)[k]? with _ | op
  · rw [hs] at ht; simp at ht
  rw [hs] at ht
  rcases op with ⟨r, into, d⟩ | ⟨d, down, bit⟩ | _
  · simp only [List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff] at ht
    obtain ⟨v, _, c, _, q, hq, rfl⟩ := ht
    cases into
    · right; left; exact ⟨r, d, v, c, q, rfl, hq, by simp⟩
    · left; exact ⟨r, d, v, c, q, rfl, hq, by simp⟩
  · simp only [List.mem_flatMap, List.mem_filterMap] at ht
    obtain ⟨v, _, c, _, s, hs', ht⟩ := ht
    right; right; left
    rcases ho : switchQ n d (routeCount n k d) (bits d v) c with _ | old
    · rw [ho] at ht; simp at ht
    rcases hn' : switchQ n d (routeCount n k d + 1) (bits d v) c with _ | new
    · rw [ho, hn'] at ht; simp at ht
    rw [ho, hn'] at ht
    simp only [Option.some.injEq] at ht
    exact ⟨d, down, bit, v, c, s, old, new, _, rfl, hs', fun i hi => if_neg hi, if_pos rfl, ho, hn',
      ht.symm⟩
  · simp only [List.mem_flatMap, List.mem_map] at ht
    obtain ⟨x', _, c, _, rfl⟩ := ht
    right; right; right
    refine ⟨x', c, rfl, ?_, ?_⟩
    · simp only [BR_onQubit_outer]
    · intro q; simp

def BRkind {n : ℕ} : Qubit n → ℕ
  | .inl _ => 0
  | .inr (.inl (.inl _)) => 1
  | .inr (.inl (.inr _)) => 2
  | .inr (.inr _) => 3

def BRlayer {n : ℕ} : Qubit n → ℕ
  | .inr (.inl (.inl ⟨j, _⟩)) => j.val
  | _ => 0

def BRslice {n : ℕ} : Qubit n → ℕ
  | .inr (.inl (.inr ⟨_, _, r, _⟩)) => r.val
  | _ => 0

theorem BR_kind_carrier {n k : ℕ} (p : ℕ → Bool) (s : Fin 3) : BRkind (carrierQ n k p s) = 1 := rfl
theorem BR_kind_mem {n : ℕ} (a : Address n) : BRkind (memoryQ n a) = 3 := rfl
theorem BR_layer_carrier {n k : ℕ} (hk : k ≤ length n) (p : ℕ → Bool) (s : Fin 3) :
    BRlayer (carrierQ n k p s) = k := by
  simp [BRlayer, carrierQ, Nat.mod_eq_of_lt (show k < length n + 1 by omega)]

theorem BR_switch_some {n d r : ℕ} {p : ℕ → Bool} {c : Bool} {q : Qubit n}
    (h : switchQ n d r p c = some q) :
    ∃ hd : d < n, q = .inr (.inl (.inr ⟨⟨d,hd⟩, (fun i => p i,
      ⟨r % (visits n d + 1), Nat.mod_lt _ (by omega)⟩, c)⟩)) := by
  unfold switchQ at h
  split_ifs at h with hd
  exact ⟨hd, (Option.some.inj h).symm⟩

theorem BR_kind_switch {n d r : ℕ} {p : ℕ → Bool} {c : Bool} {q : Qubit n}
    (h : switchQ n d r p c = some q) : BRkind q = 2 := by
  obtain ⟨_, rfl⟩ := BR_switch_some h; rfl

theorem BR_slice_switch {n d r : ℕ} {p : ℕ → Bool} {c : Bool} {q : Qubit n}
    (h : switchQ n d r p c = some q) : BRslice q = r % (visits n d + 1) := by
  obtain ⟨_, rfl⟩ := BR_switch_some h; rfl

theorem BR_visits_ge {n d : ℕ} (hd : d < n) : 2 ≤ visits n d := by
  unfold visits; omega

theorem BR_mod_succ_ne {r m : ℕ} (hm : 2 ≤ m) : r % m ≠ (r + 1) % m := by
  rw [Nat.add_mod]
  have h1 : r % m < m := Nat.mod_lt _ (by omega)
  have h2 : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h2]
  by_cases h : r % m + 1 < m
  · rw [Nat.mod_eq_of_lt h]; omega
  · have : r % m + 1 = m := by omega
    rw [this, Nat.mod_self]; omega

theorem BR_exchangeQ_kind {n : ℕ} {p : ℕ → Bool} {r : ExchangePort} {c : Bool} {q : Qubit n}
    (h : exchangeQ n p r c = some q) :
    ((∃ pp, q = Sum.inl pp) ∧ ((∃ k, r = .address k) ∨ r = .bus)) ∨
    (∃ d s, r = .switch d s ∧ switchQ n d s p c = some q) := by
  cases r with
  | address k => left; simp only [exchangeQ, Option.some.injEq] at h; exact ⟨⟨_, by rw [← h]; rfl⟩, Or.inl ⟨k, rfl⟩⟩
  | bus => left; simp only [exchangeQ, Option.some.injEq] at h; exact ⟨⟨_, by rw [← h]; rfl⟩, Or.inr rfl⟩
  | switch d s => right; exact ⟨d, s, rfl, h⟩

theorem BR_carrier_fp {n k : ℕ} (hk : k ≤ length n) (x : Address n) (p : ℕ → Bool) (s : Fin 3) :
    carrierQ n k p s ∈ footprint n x ↔ ∀ i < layerDepth n k, p i = bits n x i := by
  have hm : k % (length n + 1) = k := Nat.mod_eq_of_lt (by omega)
  unfold footprint carrierQ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, Fin.forall_iff]
  rw [hm]

theorem BR_switch_fp {n d r : ℕ} {p : ℕ → Bool} {c : Bool} {q : Qubit n}
    (h : switchQ n d r p c = some q) (x : Address n) :
    q ∈ footprint n x ↔ ∀ i < d, p i = bits n x i := by
  obtain ⟨hd, rfl⟩ := BR_switch_some h
  unfold footprint
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, Fin.forall_iff]

theorem BR_port_nfp {n : ℕ} (x : Address n) (pp : Ports n) : (Sum.inl pp : Qubit n) ∉ footprint n x := by
  unfold footprint; simp

theorem BR_mem_nfp {n : ℕ} (x a : Address n) : memoryQ n a ∉ footprint n x := by
  unfold footprint memoryQ; simp

def BRinB (n : ℕ) (x : Address n) (q : Qubit n) : Prop := (∃ p, q = Sum.inl p) ∨ q ∈ footprint n x
def BRinB' (n : ℕ) (x : Address n) (q : Qubit n) : Prop := BRinB n x q ∨ q = memoryQ n x

def BRwrong (n : ℕ) (x : Address n) (q : Qubit n) : Prop :=
  ∃ (d : Fin n) (v : Fin d.val → Bool) (r : Fin (visits n d + 1)) (c : Bool),
    q = .inr (.inl (.inr ⟨d, (v, r, c)⟩)) ∧ c ≠ bits n x d

theorem BR_switch_wrong {n d r : ℕ} {p : ℕ → Bool} {c : Bool} {q : Qubit n}
    (h : switchQ n d r p c = some q) (x : Address n) (hc : c ≠ bits n x d) : BRwrong n x q := by
  obtain ⟨hd, rfl⟩ := BR_switch_some h
  exact ⟨⟨d, hd⟩, _, _, c, rfl, hc⟩

theorem BR_inB_aux {n : ℕ} (x : Address n) (q : Qubit n) (hq : BRkind q = 1 ∨ BRkind q = 2) :
    (BRinB n x q ↔ q ∈ footprint n x) ∧ (BRinB' n x q ↔ q ∈ footprint n x) := by
  have h1 : ¬ ∃ p, q = Sum.inl p := by
    rintro ⟨p, rfl⟩; simp [BRkind] at hq
  have h2 : q ≠ memoryQ n x := by
    rintro rfl; simp [BRkind, memoryQ] at hq
  unfold BRinB' BRinB
  constructor
  · constructor
    · rintro (h | h); exact absurd h h1; exact h
    · exact Or.inr
  · constructor
    · rintro ((h | h) | h); exact absurd h h1; exact h; exact absurd h h2
    · exact fun h => Or.inl (Or.inr h)

theorem BR_monomial_op {n : ℕ} (qs : List (Qubit n × Bool)) :
    (monomial qs).operator = BRgm (qs.map fun e => (e.1, e.2, !e.2)) := by
  unfold monomial BRgm
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  rcases e with ⟨q, _ | _⟩
  · simp [BR_lowering]
  · simp [BR_raising]

theorem BR_monomial_supp {n : ℕ} (qs : List (Qubit n × Bool)) (q : Qubit n) :
    q ∈ (monomial qs).support ↔ q ∈ qs.map Prod.fst := by
  unfold monomial; simp

def BRwsum {n : ℕ} (g : List (Qubit n × Bool × Bool)) : ℝ :=
  (g.map fun e => pinningWeight e.1 * ((if e.2.1 then (1:ℝ) else 0) - (if e.2.2 then 1 else 0))).sum

def BRgoodG (n k : ℕ) (t : Transition n) (g : List (Qubit n × Bool × Bool)) : Prop :=
  (g.map Prod.fst).Nodup ∧ (∀ e ∈ g, e.1 ∈ t.support) ∧
  (∀ e ∈ g, ∀ a, e.1 = memoryQ n a → e.2.1 = e.2.2) ∧
  (∃ p s, (carrierQ n k p s, false, true) ∈ g) ∧ (∃ p s, (carrierQ n (k+1) p s, true, false) ∈ g) ∧
  BRwsum g = 0

def BRgood (n k : ℕ) (x : Address n) (t : Transition n) : Prop :=
  ∃ gs : List (List (Qubit n × Bool × Bool)), t.operator = (gs.map BRgm).sum ∧
    (∀ g ∈ gs, BRgoodG n k t g) ∧
    ((∀ q ∈ t.support, BRinB' n x q) ∨ (∀ q ∈ t.support, ¬ BRinB n x q) ∨
     (∀ g ∈ gs, (∃ q, (q, false, true) ∈ g ∧ q ∈ footprint n x ∧ BRwrong n x q) ∧
       (∃ q, (q, true, false) ∈ g ∧ q ∈ footprint n x ∧ BRwrong n x q)))

theorem BR_pw_carrier {n k : ℕ} (p : ℕ → Bool) (s : Fin 3) :
    pinningWeight (carrierQ n k p s) = if s = 0 then 1 else 2 := rfl

theorem BR_pw_kind {n : ℕ} (q : Qubit n) (h : BRkind q = 0 ∨ BRkind q = 2) : pinningWeight q = 1 := by
  rcases q with q | (q | q) | q
  · rfl
  · simp [BRkind] at h
  · rfl
  · simp [BRkind] at h

theorem BR_bitFlavor_ne {c : Bool} : bitFlavor c ≠ 0 := by cases c <;> decide

theorem BR_good_exch {n k d : ℕ} (hk : k < length n) (x : Address n) (p : ℕ → Bool)
    (s1 s0 : Fin 3) (q : Qubit n) (b : Bool) (t : Transition n)
    (ht : t = monomial [(carrierQ n (k+1) p s1, true), (carrierQ n k p s0, false), (q, b)])
    (hq : BRkind q = 0 ∨ BRkind q = 2)
    (hd0 : layerDepth n k = d) (hd1 : layerDepth n (k+1) = d)
    (hqB : BRinB n x q ↔ ∀ i < d, p i = bits n x i)
    (hw : pinningWeight (carrierQ n (k+1) p s1) - pinningWeight (carrierQ n k p s0) +
      (if b then 1 else -1) = 0) : BRgood n k x t := by
  subst ht
  set g : List (Qubit n × Bool × Bool) :=
    [(carrierQ n (k+1) p s1, true, false), (carrierQ n k p s0, false, true), (q, b, !b)] with hg
  have hne01 : carrierQ n (k+1) p s1 ≠ carrierQ n k p s0 := by
    intro h; have := congrArg BRlayer h
    rw [BR_layer_carrier (by omega), BR_layer_carrier (by omega)] at this; omega
  have hne0q : carrierQ n k p s0 ≠ q := by
    intro h; have := congrArg BRkind h; rw [BR_kind_carrier] at this; omega
  have hne1q : carrierQ n (k+1) p s1 ≠ q := by
    intro h; have := congrArg BRkind h; rw [BR_kind_carrier] at this; omega
  refine ⟨[g], ?_, ?_, ?_⟩
  · rw [BR_monomial_op]; simp [hg]
  · intro g' hg'
    simp only [List.mem_singleton] at hg'
    subst hg'
    refine ⟨?_, ?_, ?_, ⟨p, s0, by simp [hg]⟩, ⟨p, s1, by simp [hg]⟩, ?_⟩
    · simp [hg, hne01, hne0q, hne1q]
    · intro e he; rw [BR_monomial_supp]; simp only [hg, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> simp
    · intro e he a ha; simp only [hg, List.mem_cons, List.not_mem_nil, or_false] at he
      exfalso
      rcases he with rfl | rfl | rfl
      · have := congrArg BRkind ha; simp [BR_kind_carrier, BR_kind_mem] at this
      · have := congrArg BRkind ha; simp [BR_kind_carrier, BR_kind_mem] at this
      · have := congrArg BRkind ha; dsimp only at this; rw [BR_kind_mem] at this; omega
    · have := BR_pw_kind q hq
      unfold BRwsum; cases b <;> simp [hg] at hw ⊢ <;> linarith
  · have hc1 := BR_carrier_fp (show k+1 ≤ length n by omega) x p s1
    have hc0 := BR_carrier_fp (show k ≤ length n by omega) x p s0
    rw [hd1] at hc1; rw [hd0] at hc0
    have a1 := BR_inB_aux x (carrierQ n (k+1) p s1) (Or.inl (BR_kind_carrier _ _))
    have a0 := BR_inB_aux x (carrierQ n k p s0) (Or.inl (BR_kind_carrier _ _))
    by_cases hP : ∀ i < d, p i = bits n x i
    · left
      intro q' hq'
      rw [BR_monomial_supp] at hq'; simp only [List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl
      · exact a1.2.2 (hc1.2 hP)
      · exact a0.2.2 (hc0.2 hP)
      · exact Or.inl (hqB.2 hP)
    · right; left
      intro q' hq'
      rw [BR_monomial_supp] at hq'; simp only [List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl
      · rw [a1.1, hc1]; exact hP
      · rw [a0.1, hc0]; exact hP
      · rw [hqB]; exact hP

theorem BR_good_route {n k d R : ℕ} (hk : k < length n) (x : Address n) (pp p1 p0 : ℕ → Bool)
    (c : Bool) (s : Fin 3) (old new : Qubit n) (t : Transition n)
    (ht : t = monomial [(carrierQ n (k+1) p1 s, true), (carrierQ n k p0 s, false), (old, false),
      (new, true)])
    (ho : switchQ n d R pp c = some old) (hnw : switchQ n d (R+1) pp c = some new)
    (hA : (carrierQ n (k+1) p1 s ∈ footprint n x → ∀ i < d, pp i = bits n x i) ∧
      (carrierQ n k p0 s ∈ footprint n x → ∀ i < d, pp i = bits n x i))
    (hB : (∀ i < d, pp i = bits n x i) → c = bits n x d →
      carrierQ n (k+1) p1 s ∈ footprint n x ∧ carrierQ n k p0 s ∈ footprint n x) :
    BRgood n k x t := by
  subst ht
  set C1 := carrierQ n (k+1) p1 s with hC1
  set C0 := carrierQ n k p0 s with hC0
  set g : List (Qubit n × Bool × Bool) :=
    [(C1, true, false), (C0, false, true), (old, false, true), (new, true, false)] with hg
  have h1 : BRkind C1 = 1 := BR_kind_carrier _ _
  have h0 : BRkind C0 = 1 := BR_kind_carrier _ _
  have hl1 : BRlayer C1 = k + 1 := BR_layer_carrier (by omega) _ _
  have hl0 : BRlayer C0 = k := BR_layer_carrier (by omega) _ _
  have ko := BR_kind_switch ho
  have kn := BR_kind_switch hnw
  have hne01 : C1 ≠ C0 := by intro h; have := congrArg BRlayer h; omega
  have hne1o : C1 ≠ old := by intro h; have := congrArg BRkind h; omega
  have hne1n : C1 ≠ new := by intro h; have := congrArg BRkind h; omega
  have hne0o : C0 ≠ old := by intro h; have := congrArg BRkind h; omega
  have hne0n : C0 ≠ new := by intro h; have := congrArg BRkind h; omega
  have hd : d < n := (BR_switch_some ho).1
  have hneon : old ≠ new := by
    intro h; have := congrArg BRslice h
    rw [BR_slice_switch ho, BR_slice_switch hnw] at this
    exact BR_mod_succ_ne (by have := BR_visits_ge hd; omega) this
  have a1 := BR_inB_aux x C1 (Or.inl h1)
  have a0 := BR_inB_aux x C0 (Or.inl h0)
  have ao := BR_inB_aux x old (Or.inr ko)
  have an := BR_inB_aux x new (Or.inr kn)
  have fo := BR_switch_fp ho x
  have fn := BR_switch_fp hnw x
  refine ⟨[g], ?_, ?_, ?_⟩
  · rw [BR_monomial_op]; simp [hg]
  · intro g' hg'
    simp only [List.mem_singleton] at hg'
    subst hg'
    refine ⟨?_, ?_, ?_, ⟨p0, s, by simp [hg, hC0]⟩, ⟨p1, s, by simp [hg, hC1]⟩, ?_⟩
    · simp [hg, hne01, hne1o, hne1n, hne0o, hne0n, hneon]
    · intro e he; rw [BR_monomial_supp]; simp only [hg, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp
    · intro e he a ha; simp only [hg, List.mem_cons, List.not_mem_nil, or_false] at he
      exfalso
      rcases he with rfl | rfl | rfl | rfl <;>
      · have := congrArg BRkind ha; dsimp only at this; rw [BR_kind_mem] at this; omega
    · unfold BRwsum; simp [hg, hC1, hC0, BR_pw_carrier, BR_pw_kind old (Or.inr ko), BR_pw_kind new (Or.inr kn)]
  · by_cases hP : ∀ i < d, pp i = bits n x i
    · by_cases hc : c = bits n x d
      · left
        intro q hq
        rw [BR_monomial_supp] at hq
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact a1.2.2 (hB hP hc).1
        · exact a0.2.2 (hB hP hc).2
        · exact ao.2.2 (fo.2 hP)
        · exact an.2.2 (fn.2 hP)
      · right; right
        intro g' hg'
        simp only [List.mem_singleton] at hg'
        subst hg'
        exact ⟨⟨old, by simp [hg], fo.2 hP, BR_switch_wrong ho x hc⟩,
          ⟨new, by simp [hg], fn.2 hP, BR_switch_wrong hnw x hc⟩⟩
    · right; left
      intro q hq
      rw [BR_monomial_supp] at hq
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · rw [a1.1]; exact fun h => hP (hA.1 h)
      · rw [a0.1]; exact fun h => hP (hA.2 h)
      · rw [ao.1, fo]; exact hP
      · rw [an.1, fn]; exact hP

theorem BR_bits_eq_iff {n : ℕ} (x x' : Address n) : (∀ i < n, bits n x' i = bits n x i) ↔ x' = x := by
  constructor
  · intro h; funext i; have := h i.val i.2; simpa [bits] using this
  · rintro rfl _ _; rfl

theorem BR_good_read {n k : ℕ} (hk : k < length n) (x x' : Address n) (c : Bool) (t : Transition n)
    (hop : t.operator = raising (carrierQ n (k+1) (bits n x') (bitFlavor c)) *
          lowering (carrierQ n k (bits n x') (bitFlavor c)) * BRel (memoryQ n x') false false +
        raising (carrierQ n (k+1) (bits n x') (bitFlavor (!c))) *
          lowering (carrierQ n k (bits n x') (bitFlavor c)) * BRel (memoryQ n x') true true)
    (hsupp : ∀ q, q ∈ t.support ↔ (q = carrierQ n k (bits n x') (bitFlavor c) ∨
        q = carrierQ n (k+1) (bits n x') 1 ∨ q = carrierQ n (k+1) (bits n x') 2 ∨ q = memoryQ n x'))
    (hd0 : layerDepth n k = n) (hd1 : layerDepth n (k+1) = n) : BRgood n k x t := by
  set p := bits n x' with hp
  set C1 := carrierQ n (k+1) p (bitFlavor c) with hC1
  set C1' := carrierQ n (k+1) p (bitFlavor (!c)) with hC1'
  set C0 := carrierQ n k p (bitFlavor c) with hC0
  set m := memoryQ n x' with hm
  set ga : List (Qubit n × Bool × Bool) := [(C1, true, false), (C0, false, true), (m, false, false)]
    with hga
  set gb : List (Qubit n × Bool × Bool) := [(C1', true, false), (C0, false, true), (m, true, true)]
    with hgb
  have hl1 : ∀ s, BRlayer (carrierQ n (k+1) p s) = k + 1 := fun s => BR_layer_carrier (by omega) _ _
  have hl0 : BRlayer C0 = k := BR_layer_carrier (by omega) _ _
  have hk1 : ∀ s, BRkind (carrierQ n (k+1) p s) = 1 := fun s => BR_kind_carrier _ _
  have hk0 : BRkind C0 = 1 := BR_kind_carrier _ _
  have hkm : BRkind m = 3 := BR_kind_mem _
  have hne10 : ∀ s, carrierQ n (k+1) p s ≠ C0 := by
    intro s h; have := congrArg BRlayer h; rw [hl1, hl0] at this; omega
  have hne1m : ∀ s, carrierQ n (k+1) p s ≠ m := by
    intro s h; have := congrArg BRkind h; rw [hk1, hkm] at this; omega
  have hne0m : C0 ≠ m := by intro h; have := congrArg BRkind h; omega
  have hsupp1 : ∀ s, s ≠ 0 → carrierQ n (k+1) p s ∈ t.support := by
    intro s hs; rw [hsupp]; right
    match s, hs with
    | 1, _ => left; rfl
    | 2, _ => right; left; rfl
  have hgood : ∀ (s : Fin 3) (b : Bool), s ≠ 0 →
      BRgoodG n k t [(carrierQ n (k+1) p s, true, false), (C0, false, true), (m, b, b)] := by
    intro s b hs
    refine ⟨?_, ?_, ?_, ⟨p, bitFlavor c, by simp [hC0]⟩, ⟨p, s, by simp⟩, ?_⟩
    · simp [hne10 s, hne1m s, hne0m]
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact hsupp1 s hs
      · rw [hsupp]; left; rfl
      · rw [hsupp]; right; right; right; rfl
    · intro e he a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · have := congrArg BRkind ha; dsimp only at this; rw [hk1, BR_kind_mem] at this; omega
      · have := congrArg BRkind ha; dsimp only at this; rw [hk0, BR_kind_mem] at this; omega
      · rfl
    · unfold BRwsum
      simp [hC0, BR_pw_carrier, hs, BR_bitFlavor_ne]
  refine ⟨[ga, gb], ?_, ?_, ?_⟩
  · rw [hop]; simp [hga, hgb, BRgm, BR_raising, BR_lowering, mul_assoc]
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact hgood _ false BR_bitFlavor_ne
    · exact hgood _ true BR_bitFlavor_ne
  · have hcf : ∀ j (s : Fin 3), j ≤ length n → layerDepth n j = n →
        (carrierQ n j p s ∈ footprint n x ↔ x' = x) := by
      intro j s hj hdj
      rw [BR_carrier_fp hj, hdj, hp, BR_bits_eq_iff]
    by_cases hx : x' = x
    · left
      intro q hq
      rw [hsupp] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact (BR_inB_aux x _ (Or.inl (BR_kind_carrier _ _))).2.2 ((hcf k _ (by omega) hd0).2 hx)
      · exact (BR_inB_aux x _ (Or.inl (BR_kind_carrier _ _))).2.2 ((hcf (k+1) _ (by omega) hd1).2 hx)
      · exact (BR_inB_aux x _ (Or.inl (BR_kind_carrier _ _))).2.2 ((hcf (k+1) _ (by omega) hd1).2 hx)
      · right; rw [hm, hx]
    · right; left
      intro q hq
      rw [hsupp] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · rw [(BR_inB_aux x _ (Or.inl (BR_kind_carrier _ _))).1, hcf k _ (by omega) hd0]; exact hx
      · rw [(BR_inB_aux x _ (Or.inl (BR_kind_carrier _ _))).1, hcf (k+1) _ (by omega) hd1]; exact hx
      · rw [(BR_inB_aux x _ (Or.inl (BR_kind_carrier _ _))).1, hcf (k+1) _ (by omega) hd1]; exact hx
      · rintro (⟨pp, hpp⟩ | h)
        · simp [hm, memoryQ] at hpp
        · exact BR_mem_nfp x x' h

theorem BR_ch_fp {n d : ℕ} (ch pp : ℕ → Bool) (c : Bool) (hch : ∀ i, i ≠ d → ch i = pp i)
    (hchd : ch d = c) (x : Address n) :
    (∀ i < d + 1, ch i = bits n x i) ↔ (∀ i < d, pp i = bits n x i) ∧ c = bits n x d := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [← hch i (by omega)]; exact h i (by omega)
    · rw [← hchd]; exact h d (by omega)
  · rintro ⟨h1, h2⟩ i hi
    by_cases hid : i = d
    · subst hid; rw [hchd]; exact h2
    · rw [hch i hid]; exact h1 i (by omega)

theorem BR_all_good {n k : ℕ} (hk : k < length n) (x : Address n) {t : Transition n}
    (ht : t ∈ transitions n k) : BRgood n k x t := by
  rcases BR_mem_trans ht with ⟨r, d, v, c, q, hs, hq, rfl⟩ | ⟨r, d, v, c, q, hs, hq, rfl⟩ |
    ⟨d, down, bit, v, c, s, old, new, ch, hs, _, hch, hchd, ho, hnw, rfl⟩ | ⟨x', c, hs, hop, hsupp⟩
  · have hd0 : layerDepth n k = d := by rw [BR_layerDepth_src hs]; rfl
    have hd1 : layerDepth n (k+1) = d := by rw [BR_layerDepth_tgt hs]; rfl
    have hex := BR_exOK_schedule n _ (BR_get_mem hs)
    rcases BR_exchangeQ_kind hq with ⟨⟨pp, rfl⟩, hr⟩ | ⟨d', s', rfl, hsw⟩
    · have h0 : d = 0 := by rcases hr with ⟨k', rfl⟩ | rfl <;> exact hex
      refine BR_good_exch hk x _ _ _ _ false _ rfl (Or.inl rfl) hd0 hd1 ?_ ?_
      · subst h0; simp [BRinB]
      · simp [BR_pw_carrier, BR_bitFlavor_ne]; norm_num
    · have h0 : d' = d := hex
      subst h0
      have kq := BR_kind_switch hsw
      refine BR_good_exch hk x _ _ _ _ false _ rfl (Or.inr kq) hd0 hd1 ?_ ?_
      · rw [(BR_inB_aux x q (Or.inr kq)).1, BR_switch_fp hsw]
      · simp [BR_pw_carrier, BR_bitFlavor_ne, BR_pw_kind q (Or.inr kq)]; norm_num
  · have hd0 : layerDepth n k = d := by rw [BR_layerDepth_src hs]; rfl
    have hd1 : layerDepth n (k+1) = d := by rw [BR_layerDepth_tgt hs]; rfl
    have hex := BR_exOK_schedule n _ (BR_get_mem hs)
    rcases BR_exchangeQ_kind hq with ⟨⟨pp, rfl⟩, hr⟩ | ⟨d', s', rfl, hsw⟩
    · have h0 : d = 0 := by rcases hr with ⟨k', rfl⟩ | rfl <;> exact hex
      refine BR_good_exch hk x _ _ _ _ true _ rfl (Or.inl rfl) hd0 hd1 ?_ ?_
      · subst h0; simp [BRinB]
      · simp [BR_pw_carrier, BR_bitFlavor_ne]; norm_num
    · have h0 : d' = d := hex
      subst h0
      have kq := BR_kind_switch hsw
      refine BR_good_exch hk x _ _ _ _ true _ rfl (Or.inr kq) hd0 hd1 ?_ ?_
      · rw [(BR_inB_aux x q (Or.inr kq)).1, BR_switch_fp hsw]
      · simp [BR_pw_carrier, BR_bitFlavor_ne, BR_pw_kind q (Or.inr kq)]; norm_num
  · have hd0 := BR_layerDepth_src hs
    have hd1 := BR_layerDepth_tgt hs
    have hcf := BR_ch_fp ch (bits d v) c hch hchd x
    cases down
    · simp only [Bool.false_eq_true, if_false, ↓reduceIte]
      simp only [BRsrc, Bool.false_eq_true, if_false, ↓reduceIte] at hd0
      simp only [Operation.targetDepth, Bool.false_eq_true, if_false, ↓reduceIte] at hd1
      refine BR_good_route hk x (bits d v) _ _ c s old new _ rfl ho hnw ?_ ?_
      · rw [BR_carrier_fp (by omega), BR_carrier_fp (by omega), hd0, hd1, hcf]
        exact ⟨id, fun h => h.1⟩
      · intro hP hc
        rw [BR_carrier_fp (by omega), BR_carrier_fp (by omega), hd0, hd1, hcf]
        exact ⟨hP, hP, hc⟩
    · simp only [if_true, ↓reduceIte]
      simp only [BRsrc, if_true, ↓reduceIte] at hd0
      simp only [Operation.targetDepth, if_true, ↓reduceIte] at hd1
      refine BR_good_route hk x (bits d v) _ _ c s old new _ rfl ho hnw ?_ ?_
      · rw [BR_carrier_fp (by omega), BR_carrier_fp (by omega), hd0, hd1, hcf]
        exact ⟨fun h => h.1, id⟩
      · intro hP hc
        rw [BR_carrier_fp (by omega), BR_carrier_fp (by omega), hd0, hd1, hcf]
        exact ⟨⟨hP, hc⟩, hP⟩
  · have hd0 : layerDepth n k = n := by rw [BR_layerDepth_src hs]; rfl
    have hd1 : layerDepth n (k+1) = n := by rw [BR_layerDepth_tgt hs]; rfl
    exact BR_good_read hk x x' c t hop hsupp hd0 hd1

theorem BR_mulVec_ket {α : Type} [Fintype α] [DecidableEq α] (M : Matrix α α ℂ) (c y : α) :
    (M *ᵥ ket c) y = M y c := by
  simp [Matrix.mulVec, dotProduct, BR_ket_apply]

theorem BR_lsum_apply {α β : Type} (l : List α) (f : α → Op β) (y c : β) :
    (l.map f).sum y c = (l.map fun a => f a y c).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.map_cons, List.sum_cons, Matrix.add_apply, ih]

theorem BR_lsum_ne {α M : Type} [AddCommMonoid M] (l : List α) (f : α → M)
    (h : (l.map f).sum ≠ 0) : ∃ a ∈ l, f a ≠ 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : f a = 0
    · simp only [List.map_cons, List.sum_cons, ha, zero_add] at h
      obtain ⟨b, hb, hb'⟩ := ih h
      exact ⟨b, List.mem_cons_of_mem _ hb, hb'⟩
    · exact ⟨a, List.mem_cons_self, ha⟩

theorem BR_op_cond {n k : ℕ} {t : Transition n} {gs : List (List (Qubit n × Bool × Bool))}
    (hop : t.operator = (gs.map BRgm).sum) (hG : ∀ g ∈ gs, BRgoodG n k t g) {y c : Basis n}
    (h : t.operator y c ≠ 0) : ∃ g ∈ gs, BRcond g y c := by
  rw [hop, BR_lsum_apply] at h
  obtain ⟨g, hg, hne⟩ := BR_lsum_ne _ _ h
  refine ⟨g, hg, ?_⟩
  rw [BRgm_apply g (hG g hg).1] at hne
  by_contra hc; exact hne (if_neg hc)

theorem BR_op_loc {n k : ℕ} {t : Transition n} {gs : List (List (Qubit n × Bool × Bool))}
    (hop : t.operator = (gs.map BRgm).sum) (hG : ∀ g ∈ gs, BRgoodG n k t g) :
    BRLoc t.support t.operator := by
  rw [hop]; clear hop
  induction gs with
  | nil => simpa using BRLoc_zero t.support
  | cons g gs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact BRLoc_add (BRLoc_gm g (hG g List.mem_cons_self).1 (hG g List.mem_cons_self).2.1)
      (ih (fun g' hg' => hG g' (List.mem_cons_of_mem _ hg')))

theorem BR_int_apply {n : ℕ} (Ω : ℝ) (k : ℕ) (t : Transition n) (y c : Basis n) :
    interaction n Ω k t y c = (coupling n Ω k : ℂ) * (t.operator y c + star (t.operator c y)) := by
  simp [interaction, Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply]

theorem BR_int_ne {n : ℕ} {Ω : ℝ} {k : ℕ} {t : Transition n} {y c : Basis n}
    (h : interaction n Ω k t y c ≠ 0) : t.operator y c ≠ 0 ∨ t.operator c y ≠ 0 := by
  rw [BR_int_apply] at h
  by_contra h'
  push Not at h'
  apply h; rw [h'.1, h'.2]; simp

theorem BR_int_loc {n k : ℕ} (Ω : ℝ) {t : Transition n} (hl : BRLoc t.support t.operator) :
    BRLoc t.support (interaction n Ω k t) :=
  BRLoc_smul _ (BRLoc_add hl (BRLoc_ct hl))

theorem BR_cond_mem {n k : ℕ} {t : Transition n} {g : List (Qubit n × Bool × Bool)}
    (hg : BRgoodG n k t g) {y c : Basis n} (h : BRcond g y c) (a : Address n) :
    y (memoryQ n a) = c (memoryQ n a) := by
  by_cases hm : memoryQ n a ∈ g.map Prod.fst
  · obtain ⟨e, he, hea⟩ := List.mem_map.1 hm
    have h1 := h.2 e he
    rw [← hea, h1.1, h1.2]
    exact hg.2.2.1 e he a hea
  · exact h.1 _ hm

theorem BR_int_mem {n k : ℕ} {Ω : ℝ} {t : Transition n} {gs : List (List (Qubit n × Bool × Bool))}
    (hop : t.operator = (gs.map BRgm).sum) (hG : ∀ g ∈ gs, BRgoodG n k t g) {y c : Basis n}
    (h : interaction n Ω k t y c ≠ 0) (a : Address n) : y (memoryQ n a) = c (memoryQ n a) := by
  rcases BR_int_ne h with h | h
  · obtain ⟨g, hg, hc⟩ := BR_op_cond hop hG h
    exact BR_cond_mem (hG g hg) hc a
  · obtain ⟨g, hg, hc⟩ := BR_op_cond hop hG h
    exact (BR_cond_mem (hG g hg) hc a).symm

def BRgraft (n : ℕ) (x : Address n) (u a : Basis n) : Basis n :=
  fun q => if BRinB' n x q then a q else u q

def BRungraft (n : ℕ) (x : Address n) (hc y : Basis n) : Basis n :=
  fun q => if BRinB' n x q then y q else hc q

def BRGam (n : ℕ) (x : Address n) (u hc : Basis n) (φ : Vector (Basis n)) : Vector (Basis n) :=
  fun y => if (∀ r, ¬ BRinB' n x r → y r = u r) then φ (BRungraft n x hc y) else 0

theorem BRGam_add {n : ℕ} (x : Address n) (u hc : Basis n) (φ ψ : Vector (Basis n)) :
    BRGam n x u hc (φ + ψ) = BRGam n x u hc φ + BRGam n x u hc ψ := by
  funext y; simp only [BRGam, Pi.add_apply]; split_ifs <;> simp

theorem BRGam_zero {n : ℕ} (x : Address n) (u hc : Basis n) : BRGam n x u hc 0 = 0 := by
  funext y; simp only [BRGam, Pi.zero_apply]; split_ifs <;> rfl

theorem BRGam_smul {n : ℕ} (x : Address n) (u hc : Basis n) (a : ℂ) (φ : Vector (Basis n)) :
    BRGam n x u hc (a • φ) = a • BRGam n x u hc φ := by
  funext y; simp only [BRGam, Pi.smul_apply]; split_ifs <;> simp

theorem BRGam_ket {n : ℕ} (x : Address n) (u hc a : Basis n)
    (ha : ∀ r, ¬ BRinB' n x r → a r = hc r) :
    BRGam n x u hc (ket a) = ket (BRgraft n x u a) := by
  funext y
  simp only [BRGam, BR_ket_apply]
  by_cases hy : ∀ r, ¬ BRinB' n x r → y r = u r
  · rw [if_pos hy]
    have : BRungraft n x hc y = a ↔ y = BRgraft n x u a := by
      constructor
      · intro h; funext q
        by_cases hq : BRinB' n x q
        · simp only [BRgraft, if_pos hq]; rw [← h]; simp [BRungraft, hq]
        · simp only [BRgraft, if_neg hq]; exact hy q hq
      · intro h; funext q
        by_cases hq : BRinB' n x q
        · simp only [BRungraft, if_pos hq]; rw [h]; simp [BRgraft, hq]
        · simp only [BRungraft, if_neg hq]; exact (ha q hq).symm
    exact if_congr this rfl rfl
  · rw [if_neg hy]; symm; rw [if_neg]
    intro h; apply hy; intro r hr; rw [h]; simp [BRgraft, hr]

theorem BR_in_term {n : ℕ} (x : Address n) (u : Basis n) (M : Op (Basis n)) (S : Finset (Qubit n))
    (hM : BRLoc S M) (hS : ∀ q ∈ S, BRinB' n x q) (a hc : Basis n)
    (ha : ∀ r, ¬ BRinB' n x r → a r = hc r) :
    M *ᵥ ket (BRgraft n x u a) = BRGam n x u hc (M *ᵥ ket a) := by
  funext y
  rw [BR_mulVec_ket]
  simp only [BRGam]
  split_ifs with hy
  · rw [BR_mulVec_ket]
    apply hM.transplant
    · intro r hr; simp [BRungraft, hS r hr]
    · intro r hr; simp [BRgraft, hS r hr]
    · intro r _
      by_cases hB : BRinB' n x r
      · simp [BRgraft, BRungraft, hB]
      · simp [BRgraft, BRungraft, hB, hy r hB, ha r hB]
  · push Not at hy
    obtain ⟨r, hr, hne⟩ := hy
    by_contra h0
    have := hM.1 _ _ h0 r (fun hrS => hr (hS r hrS))
    simp [BRgraft, hr] at this
    exact hne this

def BRbr (n : ℕ) (x : Address n) (b : Bool) (k : ℕ) (v : Basis n) : Basis n :=
  fun q => if BRinB n x q then historyConfig n k x b (fun a => v (memoryQ n a)) q else v q

theorem BR_mem_notB {n : ℕ} (x a : Address n) : ¬ BRinB n x (memoryQ n a) := by
  rintro (⟨p, hp⟩ | h)
  · simp [memoryQ] at hp
  · exact BR_mem_nfp x a h

theorem BR_out_term {n : ℕ} (x : Address n) (b : Bool) (M : Op (Basis n)) (S : Finset (Qubit n))
    (hM : BRLoc S M) (hS : ∀ q ∈ S, ¬ BRinB n x q)
    (hmem : ∀ y c, M y c ≠ 0 → ∀ a, y (memoryQ n a) = c (memoryQ n a)) (u : Basis n) (j : ℕ) :
    M *ᵥ ket (BRbr n x b j u) = ∑ v, M v u • ket (BRbr n x b j v) := by
  funext y
  rw [BR_mulVec_ket, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, BR_ket_apply]
  set v0 : Basis n := fun q => if BRinB n x q then u q else y q with hv0
  have hv0mem : ∀ a, v0 (memoryQ n a) = y (memoryQ n a) := fun a => by
    simp [hv0, BR_mem_notB]
  rw [Finset.sum_eq_single v0]
  · by_cases hym : ∀ a, y (memoryQ n a) = u (memoryQ n a)
    · have hD : (fun a => v0 (memoryQ n a)) = (fun a => u (memoryQ n a)) := by
        funext a; rw [hv0mem, hym]
      by_cases hyB : ∀ q, BRinB n x q → y q = historyConfig n j x b (fun a => u (memoryQ n a)) q
      · have hbr : BRbr n x b j v0 = y := by
          funext q
          simp only [BRbr, hD]
          split_ifs with hq
          · exact (hyB q hq).symm
          · simp [hv0, hq]
        rw [if_pos hbr.symm, mul_one]
        apply hM.transplant
        · intro r hr; simp [hv0, hS r hr]
        · intro r hr; simp [BRbr, hS r hr]
        · intro r _
          by_cases hB : BRinB n x r
          · simp only [BRbr, hv0, if_pos hB, iff_true]
            exact hyB r hB
          · simp [BRbr, hv0, hB]
      · push Not at hyB
        obtain ⟨q, hqB, hq⟩ := hyB
        rw [if_neg]
        · rw [mul_zero]
          by_contra h0
          have := hM.1 _ _ h0 q (fun hqS => hS q hqS hqB)
          simp only [BRbr, if_pos hqB] at this
          exact hq this
        · intro h; apply hq; rw [h]; simp [BRbr, hqB, hD]
    · push Not at hym
      obtain ⟨a, ha⟩ := hym
      have h1 : M y (BRbr n x b j u) = 0 := by
        by_contra h0
        have := hmem _ _ h0 a
        simp [BRbr, BR_mem_notB] at this
        exact ha this
      have h2 : M v0 u = 0 := by
        by_contra h0
        have := hmem _ _ h0 a
        rw [hv0mem] at this; exact ha this
      rw [h1, h2, zero_mul]
  · intro v _ hv
    by_contra h0
    have hMv : M v u ≠ 0 := fun h => h0 (by rw [h, zero_mul])
    have hyv : y = BRbr n x b j v := by
      by_contra h; exact h0 (by rw [if_neg h, mul_zero])
    apply hv; funext q
    by_cases hB : BRinB n x q
    · simp only [hv0, if_pos hB]; exact hM.1 v u hMv q (fun hqS => hS q hqS hB)
    · simp only [hv0, if_neg hB]; rw [hyv]; simp [BRbr, hB]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem BR_hist_facts {n : ℕ} (hn : 1 ≤ n) (x : Address n) (b : Bool) (D : Database n) (j : ℕ)
    (hj : j ≤ length n) :
    (∀ k p s, k ≤ length n → k ≠ j → historyConfig n j x b D (carrierQ n k p s) = false) ∧
    (∀ q, (BRkind q = 1 ∨ BRkind q = 2) → q ∉ footprint n x → historyConfig n j x b D q = false) ∧
    (∀ a, historyConfig n j x b D (memoryQ n a) = D a) ∧
    (∀ q, BRwrong n x q → historyConfig n j x b D q = false) := by
  obtain ⟨⟨s, hcar⟩, hsw, _, hmemv⟩ := (valid_states n hn x b D).1 j hj
  refine ⟨?_, ?_, hmemv, ?_⟩
  · intro k p s' hk hne
    unfold carrierQ
    rw [hcar]
    simp [Nat.mod_eq_of_lt (show k < length n + 1 by omega), hne]
  · intro q hq hnf
    rcases q with _ | ((⟨k, v, c⟩ | ⟨d, v, r, c⟩) | _)
    · simp [BRkind] at hq
    · rw [hcar]
      have : ¬ v = fun i => bits n x i.val := by
        intro h; apply hnf; unfold footprint; simp [h]
      simp [this]
    · rw [hsw]
      have : ¬ v = fun i => bits n x i.val := by
        intro h; apply hnf; unfold footprint; simp [h]
      simp [switchContents, this]
    · simp [BRkind] at hq
  · rintro q ⟨d, v, r, c, rfl, hc⟩
    rw [hsw]
    simp [switchContents, hc]

theorem BR_hist_offB {n : ℕ} (hn : 1 ≤ n) (x : Address n) (b : Bool) (D : Database n) (j1 j2 : ℕ)
    (h1 : j1 ≤ length n) (h2 : j2 ≤ length n) (r : Qubit n) (hr : ¬ BRinB' n x r) :
    historyConfig n j1 x b D r = historyConfig n j2 x b D r := by
  have F1 := BR_hist_facts hn x b D j1 h1
  have F2 := BR_hist_facts hn x b D j2 h2
  rcases r with p | ((c | s) | a)
  · exact absurd (Or.inl (Or.inl ⟨p, rfl⟩)) hr
  · have hnf : (.inr (.inl (.inl c)) : Qubit n) ∉ footprint n x := fun h => hr (Or.inl (Or.inr h))
    rw [F1.2.1 _ (Or.inl rfl) hnf, F2.2.1 _ (Or.inl rfl) hnf]
  · have hnf : (.inr (.inl (.inr s)) : Qubit n) ∉ footprint n x := fun h => hr (Or.inl (Or.inr h))
    rw [F1.2.1 _ (Or.inr rfl) hnf, F2.2.1 _ (Or.inr rfl) hnf]
  · exact (F1.2.2.1 a).trans (F2.2.2.1 a).symm

theorem BR_graft_hist {n : ℕ} (hn : 1 ≤ n) (x : Address n) (b : Bool) (u : Basis n) (j : ℕ)
    (hj : j ≤ length n) :
    BRgraft n x u (historyConfig n j x b (fun a => u (memoryQ n a))) = BRbr n x b j u := by
  have F := BR_hist_facts hn x b (fun a => u (memoryQ n a)) j hj
  funext q
  simp only [BRgraft, BRbr, BRinB']
  by_cases hB : BRinB n x q
  · simp [hB]
  · by_cases hm : q = memoryQ n x
    · subst hm; simp [hB, F.2.2.1]
    · simp [hB, hm]

theorem BR_in_vanish {n k : ℕ} {x : Address n} {t : Transition n}
    {gs : List (List (Qubit n × Bool × Bool))}
    (hop : t.operator = (gs.map BRgm).sum) (hG : ∀ g ∈ gs, BRgoodG n k t g)
    (hS : ∀ q ∈ t.support, BRinB' n x q) (u : Basis n) (hu : ∀ q ∈ footprint n x, u q = false)
    (Ω : ℝ) (v : Basis n) : interaction n Ω k t v u = 0 := by
  by_contra h
  rcases BR_int_ne h with h | h
  · obtain ⟨g, hg, hc⟩ := BR_op_cond hop hG h
    obtain ⟨p, s, hm⟩ := (hG g hg).2.2.2.1
    have h1 : u (carrierQ n k p s) = true := (hc.2 _ hm).2
    have hCS : carrierQ n k p s ∈ t.support := (hG g hg).2.1 _ hm
    have hfp := (BR_inB_aux x _ (Or.inl (BR_kind_carrier _ _))).2.1 (hS _ hCS)
    rw [hu _ hfp] at h1; exact absurd h1 (by simp)
  · obtain ⟨g, hg, hc⟩ := BR_op_cond hop hG h
    obtain ⟨p, s, hm⟩ := (hG g hg).2.2.2.2.1
    have h1 : u (carrierQ n (k+1) p s) = true := (hc.2 _ hm).1
    have hCS : carrierQ n (k+1) p s ∈ t.support := (hG g hg).2.1 _ hm
    have hfp := (BR_inB_aux x _ (Or.inl (BR_kind_carrier _ _))).2.1 (hS _ hCS)
    rw [hu _ hfp] at h1; exact absurd h1 (by simp)

theorem BR_cross_vanish {n k : ℕ} {x : Address n} {t : Transition n}
    {gs : List (List (Qubit n × Bool × Bool))}
    (hop : t.operator = (gs.map BRgm).sum) (hG : ∀ g ∈ gs, BRgoodG n k t g)
    (hX : ∀ g ∈ gs, (∃ q, (q, false, true) ∈ g ∧ q ∈ footprint n x ∧ BRwrong n x q) ∧
       (∃ q, (q, true, false) ∈ g ∧ q ∈ footprint n x ∧ BRwrong n x q))
    (c : Basis n) (hc0 : ∀ q ∈ footprint n x, BRwrong n x q → c q = false)
    (Ω : ℝ) (y : Basis n) : interaction n Ω k t y c = 0 := by
  by_contra h
  rcases BR_int_ne h with h | h
  · obtain ⟨g, hg, hc⟩ := BR_op_cond hop hG h
    obtain ⟨q, hm, hfp, hw⟩ := (hX g hg).1
    have h1 : c q = true := (hc.2 _ hm).2
    rw [hc0 q hfp hw] at h1; exact absurd h1 (by simp)
  · obtain ⟨g, hg, hc⟩ := BR_op_cond hop hG h
    obtain ⟨q, hm, hfp, hw⟩ := (hX g hg).2
    have h1 : c q = true := (hc.2 _ hm).1
    rw [hc0 q hfp hw] at h1; exact absurd h1 (by simp)

theorem BR_out_vanish {n k : ℕ} {x : Address n} {t : Transition n}
    {gs : List (List (Qubit n × Bool × Bool))}
    (hop : t.operator = (gs.map BRgm).sum) (hG : ∀ g ∈ gs, BRgoodG n k t g)
    (hS : ∀ q ∈ t.support, ¬ BRinB n x q) (c : Basis n)
    (hc0 : ∀ q, (BRkind q = 1 ∨ BRkind q = 2) → q ∉ footprint n x → c q = false)
    (Ω : ℝ) (y : Basis n) : interaction n Ω k t y c = 0 := by
  by_contra h
  rcases BR_int_ne h with h | h
  · obtain ⟨g, hg, hc⟩ := BR_op_cond hop hG h
    obtain ⟨p, s, hm⟩ := (hG g hg).2.2.2.1
    have h1 : c (carrierQ n k p s) = true := (hc.2 _ hm).2
    have hCS : carrierQ n k p s ∈ t.support := (hG g hg).2.1 _ hm
    have hnf : carrierQ n k p s ∉ footprint n x := fun hf =>
      hS _ hCS ((BR_inB_aux x _ (Or.inl (BR_kind_carrier _ _))).1.2 hf)
    rw [hc0 _ (Or.inl (BR_kind_carrier _ _)) hnf] at h1; exact absurd h1 (by simp)
  · obtain ⟨g, hg, hc⟩ := BR_op_cond hop hG h
    obtain ⟨p, s, hm⟩ := (hG g hg).2.2.2.2.1
    have h1 : c (carrierQ n (k+1) p s) = true := (hc.2 _ hm).1
    have hCS : carrierQ n (k+1) p s ∈ t.support := (hG g hg).2.1 _ hm
    have hnf : carrierQ n (k+1) p s ∉ footprint n x := fun hf =>
      hS _ hCS ((BR_inB_aux x _ (Or.inl (BR_kind_carrier _ _))).1.2 hf)
    rw [hc0 _ (Or.inl (BR_kind_carrier _ _)) hnf] at h1; exact absurd h1 (by simp)

theorem BR_term {n k : ℕ} (hn : 1 ≤ n) (hk : k < length n) {t : Transition n}
    (ht : t ∈ transitions n k) (x : Address n) (b : Bool) (u : Basis n) (j : ℕ)
    (hj : j ≤ length n) (hu : ∀ q ∈ footprint n x, u q = false) (Ω : ℝ) :
    interaction n Ω k t *ᵥ ket (BRbr n x b j u) =
      BRGam n x u (historyConfig n j x b (fun a => u (memoryQ n a)))
        (interaction n Ω k t *ᵥ ket (historyConfig n j x b (fun a => u (memoryQ n a)))) +
      ∑ v, interaction n Ω k t v u • ket (BRbr n x b j v) := by
  set hc := historyConfig n j x b (fun a => u (memoryQ n a)) with hhc
  have F := BR_hist_facts hn x b (fun a => u (memoryQ n a)) j hj
  have hw : BRbr n x b j u = BRgraft n x u hc := (BR_graft_hist hn x b u j hj).symm
  obtain ⟨gs, hop, hG, hcls⟩ := BR_all_good hk x ht
  have hloc := BR_int_loc (k := k) Ω (BR_op_loc hop hG)
  rcases hcls with hS | hS | hX
  · rw [hw, BR_in_term x u _ _ hloc hS hc hc (fun _ _ => rfl)]
    have : ∑ v, interaction n Ω k t v u • ket (BRbr n x b j v) = 0 :=
      Finset.sum_eq_zero (fun v _ => by rw [BR_in_vanish hop hG hS u hu Ω v, zero_smul])
    rw [this, add_zero]
  · rw [BR_out_term x b _ _ hloc hS (fun y c h a => BR_int_mem hop hG h a) u j]
    have : interaction n Ω k t *ᵥ ket hc = 0 := by
      funext y; rw [BR_mulVec_ket, BR_out_vanish hop hG hS hc F.2.1 Ω y]; rfl
    rw [this, BRGam_zero, zero_add]
  · have h1 : interaction n Ω k t *ᵥ ket (BRbr n x b j u) = 0 := by
      funext y; rw [BR_mulVec_ket]
      refine BR_cross_vanish hop hG hX _ (fun q hq hwq => ?_) Ω y
      simp only [BRbr]; rw [if_pos (show BRinB n x q from Or.inr hq)]; exact F.2.2.2 q hwq
    have h2 : interaction n Ω k t *ᵥ ket hc = 0 := by
      funext y; rw [BR_mulVec_ket]
      exact BR_cross_vanish hop hG hX _ (fun q _ hwq => F.2.2.2 q hwq) Ω y
    have h3 : ∑ v, interaction n Ω k t v u • ket (BRbr n x b j v) = 0 :=
      Finset.sum_eq_zero (fun v _ => by
        rw [BR_cross_vanish hop hG hX u (fun q hq _ => hu q hq) Ω v, zero_smul])
    rw [h1, h2, BRGam_zero, h3, add_zero]

theorem BR_list_split {n : ℕ} {α : Type} (l : List α) (f : α → Op (Basis n))
    (F G K : Op (Basis n) → Vector (Basis n))
    (hF : ∀ A B, F (A + B) = F A + F B) (hF0 : F 0 = 0)
    (hG : ∀ A B, G (A + B) = G A + G B) (hG0 : G 0 = 0)
    (hK : ∀ A B, K (A + B) = K A + K B) (hK0 : K 0 = 0)
    (h : ∀ a ∈ l, F (f a) = G (f a) + K (f a)) :
    F (l.map f).sum = G (l.map f).sum + K (l.map f).sum := by
  induction l with
  | nil => simp [hF0, hG0, hK0]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, hF, hG, hK]
    rw [h a List.mem_cons_self, ih (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))]
    abel

theorem BR_H_split {n : ℕ} (hn : 1 ≤ n) (x : Address n) (b : Bool) (u : Basis n) (j : ℕ)
    (hj : j ≤ length n) (hu : ∀ q ∈ footprint n x, u q = false) (Ω : ℝ) :
    hamiltonian n Ω *ᵥ ket (BRbr n x b j u) =
      BRGam n x u (historyConfig n j x b (fun a => u (memoryQ n a)))
        (hamiltonian n Ω *ᵥ ket (historyConfig n j x b (fun a => u (memoryQ n a)))) +
      ∑ v, hamiltonian n Ω v u • ket (BRbr n x b j v) := by
  set hc := historyConfig n j x b (fun a => u (memoryQ n a)) with hhc
  have hFa : ∀ A B : Op (Basis n), (A + B) *ᵥ ket (BRbr n x b j u) =
      A *ᵥ ket (BRbr n x b j u) + B *ᵥ ket (BRbr n x b j u) := fun A B => Matrix.add_mulVec _ _ _
  have hF0 : (0 : Op (Basis n)) *ᵥ ket (BRbr n x b j u) = 0 := Matrix.zero_mulVec _
  have hGa : ∀ A B : Op (Basis n), BRGam n x u hc ((A + B) *ᵥ ket hc) =
      BRGam n x u hc (A *ᵥ ket hc) + BRGam n x u hc (B *ᵥ ket hc) := fun A B => by
    rw [Matrix.add_mulVec, BRGam_add]
  have hG0 : BRGam n x u hc ((0 : Op (Basis n)) *ᵥ ket hc) = 0 := by
    rw [Matrix.zero_mulVec, BRGam_zero]
  have hKa : ∀ A B : Op (Basis n), ∑ v, (A + B) v u • ket (BRbr n x b j v) =
      ∑ v, A v u • ket (BRbr n x b j v) + ∑ v, B v u • ket (BRbr n x b j v) := fun A B => by
    rw [← Finset.sum_add_distrib]; simp [Matrix.add_apply, add_smul]
  have hK0 : ∑ v, (0 : Op (Basis n)) v u • ket (BRbr n x b j v) = 0 := by simp
  unfold hamiltonian
  refine BR_list_split _ _ (fun M => M *ᵥ ket (BRbr n x b j u)) (fun M => BRGam n x u hc (M *ᵥ ket hc))
    (fun M => ∑ v, M v u • ket (BRbr n x b j v)) hFa hF0 hGa hG0 hKa hK0 ?_
  intro k hk
  rw [List.mem_range] at hk
  refine BR_list_split _ _ (fun M => M *ᵥ ket (BRbr n x b j u)) (fun M => BRGam n x u hc (M *ᵥ ket hc))
    (fun M => ∑ v, M v u • ket (BRbr n x b j v)) hFa hF0 hGa hG0 hKa hK0 ?_
  intro t ht
  exact BR_term hn hk ht x b u j hj hu Ω

theorem BR_history_eq (n j : ℕ) (x : Address n) (b : Bool) (D : Database n) :
    history n j x b D = ket (historyConfig n j x b D) := by
  funext y; unfold history; simp only [BR_ket_apply]

theorem BR_lsum_mulVec {α β : Type} [Fintype β] (l : List α) (f : α → Op β) (v : Vector β) :
    (l.map f).sum *ᵥ v = (l.map fun a => f a *ᵥ v).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Matrix.add_mulVec, ih]

theorem BR_layer_T {n : ℕ} (hn : 1 ≤ n) (x : Address n) (b : Bool) (D : Database n) (j : ℕ)
    (hj : j ≤ length n) (k : ℕ) (hk : k < length n) (hkj : k ≠ j) {t : Transition n}
    (ht : t ∈ transitions n k) : t.operator *ᵥ ket (historyConfig n j x b D) = 0 := by
  funext y; rw [BR_mulVec_ket, Pi.zero_apply]
  by_contra h0
  obtain ⟨gs, hop, hG, -⟩ := BR_all_good hk x ht
  obtain ⟨g, hg, hc⟩ := BR_op_cond hop hG h0
  obtain ⟨p, s, hm⟩ := (hG g hg).2.2.2.1
  have h1 : historyConfig n j x b D (carrierQ n k p s) = true := (hc.2 _ hm).2
  rw [(BR_hist_facts hn x b D j hj).1 k p s hk.le hkj] at h1
  exact absurd h1 (by simp)

theorem BR_layer_Tct {n : ℕ} (hn : 1 ≤ n) (x : Address n) (b : Bool) (D : Database n) (j : ℕ)
    (hj : j ≤ length n) (k : ℕ) (hk : k < length n) (hkj : k + 1 ≠ j) {t : Transition n}
    (ht : t ∈ transitions n k) : t.operator.conjTranspose *ᵥ ket (historyConfig n j x b D) = 0 := by
  funext y; rw [BR_mulVec_ket, Pi.zero_apply, Matrix.conjTranspose_apply]
  by_contra h0
  have h0' : t.operator (historyConfig n j x b D) y ≠ 0 := fun h => h0 (by rw [h, star_zero])
  obtain ⟨gs, hop, hG, -⟩ := BR_all_good hk x ht
  obtain ⟨g, hg, hc⟩ := BR_op_cond hop hG h0'
  obtain ⟨p, s, hm⟩ := (hG g hg).2.2.2.2.1
  have h1 : historyConfig n j x b D (carrierQ n (k+1) p s) = true := (hc.2 _ hm).1
  rw [(BR_hist_facts hn x b D j hj).1 (k+1) p s (by omega) hkj] at h1
  exact absurd h1 (by simp)

theorem BR_layer_sum {n : ℕ} (hn : 1 ≤ n) (x : Address n) (b : Bool) (D : Database n) (j : ℕ)
    (hj : j ≤ length n) (Ω : ℝ) (k : ℕ) (hk : k < length n) :
    ((transitions n k).map (interaction n Ω k)).sum *ᵥ ket (historyConfig n j x b D) =
      (coupling n Ω k : ℂ) • ((if k = j then ket (historyConfig n (j+1) x b D) else 0) +
        (if k + 1 = j then ket (historyConfig n (j-1) x b D) else 0)) := by
  rw [BR_lsum_mulVec]
  have e1 : ∀ t : Transition n, interaction n Ω k t *ᵥ ket (historyConfig n j x b D) =
      (coupling n Ω k : ℂ) • (t.operator *ᵥ ket (historyConfig n j x b D) +
        t.operator.conjTranspose *ᵥ ket (historyConfig n j x b D)) := by
    intro t; simp [interaction, Matrix.smul_mulVec, Matrix.add_mulVec]
  simp only [e1]
  rw [← Fin.sum_univ_fun_getElem, ← Finset.smul_sum, Finset.sum_add_distrib]
  congr 2
  · split_ifs with hkj
    · subst hkj
      obtain ⟨_, _, i0, hi0, hoth⟩ := (valid_states n hn x b D).2 k hk
      rw [Finset.sum_eq_single i0]
      · rw [BR_history_eq, BR_history_eq] at hi0; exact hi0
      · intro i _ hi; have := hoth i hi; rw [BR_history_eq] at this; exact this
      · intro h; exact absurd (Finset.mem_univ _) h
    · exact Finset.sum_eq_zero (fun i _ => BR_layer_T hn x b D j hj k hk hkj (List.getElem_mem _))
  · split_ifs with hkj
    · subst hkj
      obtain ⟨i0, _, hct, hoth⟩ := unique_predecessor n hn x b D k hk
      simp only [Nat.add_sub_cancel]
      rw [Finset.sum_eq_single i0]
      · rw [BR_history_eq, BR_history_eq] at hct; exact hct
      · intro i _ hi; have := hoth i hi; rw [BR_history_eq] at this; exact this
      · intro h; exact absurd (Finset.mem_univ _) h
    · exact Finset.sum_eq_zero (fun i _ => BR_layer_Tct hn x b D j hj k hk hkj (List.getElem_mem _))

theorem BR_list_range_sum {M : Type} [AddCommMonoid M] (L : ℕ) (f : ℕ → M) :
    ((List.range L).map f).sum = ∑ k ∈ Finset.range L, f k := by
  induction L with
  | zero => simp
  | succ L ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem BR_range_sum {M : Type} [AddCommGroup M] [Module ℂ M] (L j : ℕ) (hj : j ≤ L) (c : ℕ → ℂ)
    (A B : M) :
    ((List.range L).map fun k => c k • ((if k = j then A else 0) + (if k + 1 = j then B else 0))).sum =
      (if j < L then c j • A else 0) + (if 0 < j then c (j-1) • B else 0) := by
  rw [BR_list_range_sum]
  simp only [smul_add, Finset.sum_add_distrib, smul_ite, smul_zero]
  congr 1
  · rw [Finset.sum_ite_eq']; simp [Finset.mem_range]
  · rcases j with _ | j
    · simp
    · have : j < L := by omega
      simp [Finset.sum_ite_eq', this]

theorem BR_H_hist {n : ℕ} (hn : 1 ≤ n) (x : Address n) (b : Bool) (D : Database n) (j : ℕ)
    (hj : j ≤ length n) (Ω : ℝ) :
    hamiltonian n Ω *ᵥ ket (historyConfig n j x b D) =
      (if j < length n then (coupling n Ω j : ℂ) • ket (historyConfig n (j+1) x b D) else 0) +
      (if 0 < j then (coupling n Ω (j-1) : ℂ) • ket (historyConfig n (j-1) x b D) else 0) := by
  unfold hamiltonian
  rw [BR_lsum_mulVec, List.map_congr_left (fun k hk => BR_layer_sum hn x b D j hj Ω k
    (List.mem_range.1 hk))]
  exact BR_range_sum _ _ hj _ _ _

def BRWt {n : ℕ} (c : Basis n) : ℝ := ∑ q, pinningWeight q * (if c q then 1 else 0)

theorem BR_pinning_ket {n : ℕ} (Δ : ℝ) (c : Basis n) :
    pinning n Δ *ᵥ ket c = ((Δ * BRWt c : ℝ) : ℂ) • ket c := by
  funext y
  rw [BR_mulVec_ket]
  unfold pinning
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, number, BR_onQubit_outer, Pi.smul_apply, BR_ket_apply]
  by_cases hyc : y = c
  · subst hyc
    simp only [if_true, mul_one, BRWt]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    cases hq : y q <;> simp [BRel, hq]
  · rw [if_neg hyc, mul_zero]
    apply Finset.sum_eq_zero
    intro q _
    simp only [BRel]
    rw [if_neg, mul_zero]
    rintro ⟨h1, h2, h3⟩
    apply hyc; funext r
    by_cases hr : r = q
    · subst hr; rw [h2, h3]
    · exact h1 r hr

theorem BR_pinning_diag {n : ℕ} (Δ : ℝ) (c : Basis n) :
    pinning n Δ c c = ((Δ * BRWt c : ℝ) : ℂ) := by
  have := congrFun (BR_pinning_ket Δ c) c
  rw [BR_mulVec_ket] at this
  rw [this]; simp [BR_ket_apply]

theorem BR_cond_Wt {n k : ℕ} {t : Transition n} {g : List (Qubit n × Bool × Bool)}
    (hg : BRgoodG n k t g) {y c : Basis n} (h : BRcond g y c) : BRWt y = BRWt c := by
  have e : BRWt y - BRWt c = ∑ q, pinningWeight q * ((if y q then (1:ℝ) else 0) -
      (if c q then 1 else 0)) := by
    unfold BRWt; rw [← Finset.sum_sub_distrib]; congr 1; funext q; ring
  have e2 : ∑ q, pinningWeight q * ((if y q then (1:ℝ) else 0) - (if c q then 1 else 0)) =
      ∑ q ∈ (g.map Prod.fst).toFinset,
        pinningWeight q * ((if y q then (1:ℝ) else 0) - (if c q then 1 else 0)) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro q _ hq
    rw [List.mem_toFinset] at hq
    rw [h.1 q hq]; ring
  rw [e2, List.sum_toFinset _ hg.1, List.map_map] at e
  have e3 : (g.map ((fun q => pinningWeight q * ((if y q then (1:ℝ) else 0) -
      (if c q then 1 else 0))) ∘ Prod.fst)) =
      g.map (fun e => pinningWeight e.1 * ((if e.2.1 then (1:ℝ) else 0) -
        (if e.2.2 then 1 else 0))) := by
    apply List.map_congr_left
    intro e he
    simp only [Function.comp_apply, (h.2 e he).1, (h.2 e he).2]
  rw [e3] at e
  have := hg.2.2.2.2.2
  unfold BRwsum at this
  linarith

theorem BR_auxbeq (n : ℕ) (a a' : Auxiliary n) :
    ((Sum.inr (Sum.inl a) : Qubit n) == (Sum.inr (Sum.inl a') : Qubit n)) = true ↔ a = a' := by
  rcases a with c | s <;> rcases a' with c' | s'
  · show (c == c') = true ↔ _
    simp
  · show false = true ↔ _
    simp
  · show false = true ↔ _
    simp
  · show (s == s') = true ↔ _
    simp

theorem BR_Wt_endpoint {n : ℕ} (x : Address n) (b : Bool) (D : Database n) :
    BRWt (endpoint n 0 x b D) = n + 2 := by
  unfold BRWt
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hP : ∑ p : Ports n, pinningWeight (Sum.inl p : Qubit n) *
      (if endpoint n 0 x b D (Sum.inl p) then (1:ℝ) else 0) = n + 1 := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    have : ∀ k : Fin (n+1), (pinningWeight (Sum.inl (k, true) : Qubit n) *
        (if endpoint n 0 x b D (Sum.inl (k, true)) then (1:ℝ) else 0) +
        pinningWeight (Sum.inl (k, false) : Qubit n) *
        (if endpoint n 0 x b D (Sum.inl (k, false)) then (1:ℝ) else 0)) = 1 := by
      intro k
      simp only [endpoint, pinningWeight, one_mul]
      obtain ⟨v, hv⟩ : ∃ v, (if h : k.val < n then x ⟨k.val, h⟩ else b) = v := ⟨_, rfl⟩
      simp only [hv]
      cases v <;> simp
    rw [Finset.sum_congr rfl (fun k _ => this k)]
    simp
  have hA : ∑ a : Auxiliary n, pinningWeight (Sum.inr (Sum.inl a) : Qubit n) *
      (if endpoint n 0 x b D (Sum.inr (Sum.inl a)) then (1:ℝ) else 0) = 1 := by
    have hc : carrierQ n 0 (fun _ => false) 0 = (Sum.inr (Sum.inl (Sum.inl
        ⟨⟨0 % (length n + 1), Nat.mod_lt _ (by omega)⟩, (fun _ => false, 0)⟩)) : Qubit n) := rfl
    have hval : ∀ a, endpoint n 0 x b D (Sum.inr (Sum.inl a)) = true ↔
        a = Sum.inl ⟨⟨0 % (length n + 1), Nat.mod_lt _ (by omega)⟩, (fun _ => false, 0)⟩ := by
      intro a; simp only [endpoint]; rw [hc]; exact BR_auxbeq n _ _
    simp only [hval, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    simp [pinningWeight]
  have hM : ∑ a : Address n, pinningWeight (Sum.inr (Sum.inr a) : Qubit n) *
      (if endpoint n 0 x b D (Sum.inr (Sum.inr a)) then (1:ℝ) else 0) = 0 := by
    simp [pinningWeight]
  rw [hP, hA, hM]; ring

theorem BR_Wt_hist {n : ℕ} (hn : 1 ≤ n) (x : Address n) (b : Bool) (D : Database n) :
    ∀ j, j ≤ length n → BRWt (historyConfig n j x b D) = n + 2 := by
  intro j
  induction j with
  | zero =>
    intro _
    have : historyConfig n 0 x b D = endpoint n 0 x b D := by simp [historyConfig]
    rw [this, BR_Wt_endpoint]
  | succ j ih =>
    intro hj
    obtain ⟨_, _, i0, hi0, _⟩ := (valid_states n hn x b D).2 j (by omega)
    rw [BR_history_eq, BR_history_eq] at hi0
    have h1 := congrFun hi0 (historyConfig n (j+1) x b D)
    rw [BR_mulVec_ket] at h1
    have hne : ((transitions n j)[i0]).operator (historyConfig n (j+1) x b D)
        (historyConfig n j x b D) ≠ 0 := by
      rw [h1]; simp [BR_ket_apply]
    obtain ⟨gs, hop, hG, -⟩ := BR_all_good (by omega : j < length n) x (List.getElem_mem (l := transitions n j) i0.2)
    obtain ⟨g, hg, hc⟩ := BR_op_cond hop hG hne
    rw [BR_cond_Wt (hG g hg) hc, ih (by omega)]

theorem BR_Wt_split {n : ℕ} (hn : 1 ≤ n) (x : Address n) (b : Bool) (u : Basis n) (j : ℕ)
    (hj : j ≤ length n) (hu : ∀ q ∈ footprint n x, u q = false)
    (hp : ∀ q : Ports n, u (.inl q) = false) :
    BRWt (BRbr n x b j u) = BRWt (historyConfig n j x b (fun a => u (memoryQ n a))) + BRWt u := by
  have F := BR_hist_facts hn x b (fun a => u (memoryQ n a)) j hj
  unfold BRWt
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  by_cases hB : BRinB n x q
  · simp only [BRbr, if_pos hB]
    have : u q = false := by
      rcases hB with ⟨p, rfl⟩ | h
      · exact hp p
      · exact hu q h
    simp [this]
  · simp only [BRbr, if_neg hB]
    rcases q with p | ((c | s) | a)
    · exact absurd (Or.inl ⟨p, rfl⟩) hB
    · rw [F.2.1 _ (Or.inl rfl) (fun h => hB (Or.inr h))]; simp
    · rw [F.2.1 _ (Or.inr rfl) (fun h => hB (Or.inr h))]; simp
    · simp [pinningWeight]

theorem BR_main (n : ℕ) (hn : 1 ≤ n) (Ω Δ : ℝ) (x : Address n) (b : Bool)
    (u : Basis n) (hu : ∀ q ∈ footprint n x, u q = false) (hp : ∀ q : Ports n, u (.inl q) = false)
    (j : ℕ) (hj : j ≤ length n) :
    hamiltonian n Ω *ᵥ ket (BRbr n x b j u) =
      (if j < length n then (coupling n Ω j : ℂ) • ket (BRbr n x b (j+1) u) else 0) +
      (if 0 < j then (coupling n Ω (j-1) : ℂ) • ket (BRbr n x b (j-1) u) else 0) +
      ∑ v : Basis n, hamiltonian n Ω v u • ket (BRbr n x b j v) ∧
    (∀ v : Basis n, hamiltonian n Ω v u ≠ 0 →
      (∀ q ∈ footprint n x, v q = false) ∧ (∀ q : Ports n, v (.inl q) = false) ∧
      ∀ a, v (memoryQ n a) = u (memoryQ n a)) ∧
    pinning n Δ *ᵥ ket (BRbr n x b j u) =
      ((((n+2 : ℕ) : ℝ)*Δ : ℝ) : ℂ) • ket (BRbr n x b j u) + pinning n Δ u u • ket (BRbr n x b j u) := by
  set D : Database n := fun a => u (memoryQ n a) with hD
  refine ⟨?_, ?_, ?_⟩
  · rw [BR_H_split hn x b u j hj hu Ω, BR_H_hist hn x b D j hj Ω, BRGam_add]
    congr 2
    · split_ifs with h1
      · rw [BRGam_smul, BRGam_ket x u _ _ (fun r hr => BR_hist_offB hn x b D (j+1) j (by omega) hj r hr),
          BR_graft_hist hn x b u (j+1) (by omega)]
      · exact BRGam_zero x u _
    · split_ifs with h1
      · rw [BRGam_smul, BRGam_ket x u _ _ (fun r hr => BR_hist_offB hn x b D (j-1) j (by omega) hj r hr),
          BR_graft_hist hn x b u (j-1) (by omega)]
      · exact BRGam_zero x u _
  · intro v hv
    unfold hamiltonian at hv
    rw [BR_lsum_apply] at hv
    obtain ⟨k, hk, hk'⟩ := BR_lsum_ne _ _ hv
    rw [BR_lsum_apply] at hk'
    obtain ⟨t, ht, ht'⟩ := BR_lsum_ne _ _ hk'
    obtain ⟨gs, hop, hG, hcls⟩ := BR_all_good (List.mem_range.1 hk) x ht
    have hmem := fun a => BR_int_mem hop hG ht' a
    rcases hcls with hS | hS | hX
    · exact absurd (BR_in_vanish hop hG hS u hu Ω v) ht'
    · have hl := BR_int_loc (k := k) Ω (BR_op_loc hop hG)
      refine ⟨fun q hq => ?_, fun q => ?_, hmem⟩
      · rw [hl.1 v u ht' q (fun hqS => hS q hqS (Or.inr hq))]; exact hu q hq
      · rw [hl.1 v u ht' _ (fun hqS => hS _ hqS (Or.inl ⟨q, rfl⟩))]; exact hp q
    · exact absurd (BR_cross_vanish hop hG hX u (fun q hq _ => hu q hq) Ω v) ht'
  · rw [BR_pinning_ket, BR_pinning_diag, BR_Wt_split hn x b u j hj hu hp, BR_Wt_hist hn x b D j hj,
      ← add_smul]
    congr 1
    push_cast; ring

theorem IT_ket_apply {a : Type} [inst : DecidableEq a] (x y : a) :
    @ket a inst x y = if y = x then 1 else 0 := by
  unfold ket; split_ifs <;> simp_all

theorem IT_outer_ket {α : Type} [inst : DecidableEq α] (a b j' j : α) :
    outer (@ket α inst a) (@ket α inst b) j' j = if j' = a ∧ j = b then 1 else 0 := by
  unfold outer; simp only [IT_ket_apply]; split_ifs <;> simp_all

theorem IT_pathH_apply (L : ℕ) (Ω : ℝ) (j' j : Fin (L+1)) :
    pathHamiltonian L Ω j' j =
      (if j'.val = j.val + 1 then ((Ω / 2 * Real.sqrt (((j.val+1 : ℕ) : ℝ) * ((L - j.val : ℕ) : ℝ)) : ℝ) : ℂ)
        else 0) +
      (if j.val = j'.val + 1 then ((Ω / 2 * Real.sqrt (((j'.val+1 : ℕ) : ℝ) * ((L - j'.val : ℕ) : ℝ)) : ℝ) : ℂ)
        else 0) := by
  unfold pathHamiltonian
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, Matrix.add_apply, IT_outer_ket, smul_eq_mul, mul_add, mul_ite, mul_one,
    mul_zero, Finset.sum_add_distrib]
  congr 1
  · by_cases h : j'.val = j.val + 1
    · have hlt : j.val < L := by have := j'.2; omega
      rw [if_pos h, Finset.sum_eq_single ⟨j.val, hlt⟩]
      · rw [if_pos ⟨Fin.ext h, Fin.ext rfl⟩]
      · intro i _ hi
        rw [if_neg]; rintro ⟨_, hj⟩; apply hi; ext; simp only [Fin.ext_iff] at hj; simp; omega
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro i _
      rw [if_neg]; rintro ⟨h1, h2⟩; apply h; simp [Fin.ext_iff] at h1 h2; omega
  · by_cases h : j.val = j'.val + 1
    · have hlt : j'.val < L := by have := j.2; omega
      rw [if_pos h, Finset.sum_eq_single ⟨j'.val, hlt⟩]
      · rw [if_pos ⟨Fin.ext rfl, Fin.ext h⟩]
      · intro i _ hi
        rw [if_neg]; rintro ⟨hj, _⟩; apply hi; ext; simp only [Fin.ext_iff] at hj; simp; omega
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro i _
      rw [if_neg]; rintro ⟨h1, h2⟩; apply h; simp [Fin.ext_iff] at h1 h2; omega

theorem IT_hist_inj {n : ℕ} (hn : 1 ≤ n) (x : Address n) (b : Bool) (D : Database n) {j k : ℕ}
    (hj : j ≤ length n) (hk : k ≤ length n)
    (h : historyConfig n j x b D = historyConfig n k x b D) : j = k := by
  obtain ⟨s, hs⟩ := ((valid_states n hn x b D).1 j hj).1
  obtain ⟨s', hs'⟩ := ((valid_states n hn x b D).1 k hk).1
  have e1 := hs ⟨j, by omega⟩ (fun i => bits n x i.val) s
  have e2 := hs' ⟨j, by omega⟩ (fun i => bits n x i.val) s
  rw [h] at e1
  rw [e1] at e2
  simp at e2
  exact e2.1.symm ▸ rfl

theorem IT_sum_up {L : ℕ} (f : Fin (L+1) → ℂ) (k : Fin (L+1)) (a : ℂ) :
    ∑ j : Fin (L+1), f j * (if j.val = k.val + 1 then a else 0) =
      if h : k.val < L then f ⟨k.val+1, by omega⟩ * a else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k.val+1, by omega⟩]
    · rw [if_pos rfl]
    · intro i _ hi; rw [if_neg, mul_zero]; intro h'; apply hi; ext; exact h'
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · apply Finset.sum_eq_zero
    intro i _
    rw [if_neg, mul_zero]; intro h'; have := i.2; omega

theorem IT_sum_down {L : ℕ} (f : Fin (L+1) → ℂ) (k : Fin (L+1)) (a : ℕ → ℂ) :
    ∑ j : Fin (L+1), f j * (if k.val = j.val + 1 then a j.val else 0) =
      if h : 0 < k.val then f ⟨k.val-1, by omega⟩ * a (k.val-1) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k.val-1, by omega⟩]
    · rw [if_pos (by simp; omega)]
    · intro i _ hi; rw [if_neg, mul_zero]; intro h'; apply hi; ext; simp; omega
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · apply Finset.sum_eq_zero
    intro i _
    rw [if_neg, mul_zero]; omega

theorem IT_main (n : ℕ) (hn : 1 ≤ n) (Ω : ℝ) (x : Address n) (b : Bool) (D : Database n) :
    (historyEmbedding n x b D).conjTranspose * historyEmbedding n x b D = 1 ∧
    hamiltonian n Ω * historyEmbedding n x b D =
      historyEmbedding n x b D * pathHamiltonian (length n) Ω := by
  have hE : ∀ (i : Basis n) (j : Path n), historyEmbedding n x b D i j =
      if i = historyConfig n j x b D then 1 else 0 := by
    intro i j; unfold historyEmbedding; rw [BR_history_eq, IT_ket_apply]
  constructor
  · ext j k
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply, hE]
    have e : ∀ i : Basis n, star (if i = historyConfig n j x b D then (1:ℂ) else 0) *
        (if i = historyConfig n k x b D then 1 else 0) =
        if i = historyConfig n j x b D then (if historyConfig n j x b D = historyConfig n k x b D then 1 else 0)
        else 0 := by
      intro i; split_ifs <;> simp_all
    simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases hjk : j = k
    · subst hjk; simp
    · rw [if_neg hjk, if_neg]
      intro h; apply hjk; exact Fin.ext (IT_hist_inj hn x b D (by omega) (by omega) h)
  · ext i k
    have h1 : (hamiltonian n Ω * historyEmbedding n x b D) i k =
        (hamiltonian n Ω *ᵥ ket (historyConfig n k x b D)) i := by
      rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      apply Finset.sum_congr rfl; intro c _; rw [hE, IT_ket_apply]
    rw [h1, BR_H_hist hn x b D k (by omega) Ω, Matrix.mul_apply]
    simp only [IT_pathH_apply, mul_add, Finset.sum_add_distrib]
    rw [IT_sum_up (fun j => historyEmbedding n x b D i j) k,
      IT_sum_down (fun j => historyEmbedding n x b D i j) k
        (fun m => ((Ω / 2 * Real.sqrt (((m+1 : ℕ) : ℝ) * ((length n - m : ℕ) : ℝ)) : ℝ) : ℂ))]
    simp only [Pi.add_apply]
    congr 1
    · by_cases h : k.val < length n
      · rw [if_pos h, dif_pos h, Pi.smul_apply, hE, IT_ket_apply, smul_eq_mul, mul_comm]
        unfold coupling; rfl
      · rw [if_neg h, dif_neg h]; rfl
    · by_cases h : 0 < k.val
      · rw [if_pos h, dif_pos h, Pi.smul_apply, hE, IT_ket_apply, smul_eq_mul, mul_comm]
        unfold coupling; rfl
      · rw [if_neg h, dif_neg h]; rfl

end ScalablePassiveQRAM.Device

open ScalablePassiveQRAM.Device
local instance BRtopDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance BRtopDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

theorem solution (n : ℕ) (hn : 1 ≤ n) (Ω : ℝ) (hΩ : 0 < Ω)
    (x : Address n) (b : Bool) (D : Database n) :
    (historyEmbedding n x b D).conjTranspose * historyEmbedding n x b D = 1 ∧
    hamiltonian n Ω * historyEmbedding n x b D =
      historyEmbedding n x b D * pathHamiltonian (length n) Ω := by
  exact IT_main n hn Ω x b D
