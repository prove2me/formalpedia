-- Prove2me | solution 1 for CrashLocal.ConsNbhd.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-03T07:42:14.03881+00:00
-- url     : https://prove2.me/submissions/b011950f-4e84-412d-b2ab-1d90c6e25c14

import Mathlib
import Definitions.hex_e0.hex_4a.Def_CrashLocal_ConsNbhd_Algorithms
import Definitions.hex_c2.hex_61.Def_CrashLocal_ConsNbhd_Problem

open Classical
open CrashLocal.ConsNbhd
namespace M11
namespace M8
section
variable {V L O : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (P : NodeProgram L O) (a : Adversary V)
private theorem live_cfg (t : ℕ) (v : V) : (∃ s, config G id lab P a t v = some s) ↔ a.alive t v := by
  classical
  induction t with
  | zero => by_cases h : a.crashTime v = some 0
            · simp [config,h,Adversary.alive]
            · simp [config,h,Adversary.alive]; intro s hs; cases s <;> simp_all
  | succ t ih =>
    have step : a.alive (t+1) v ↔ a.crashTime v ≠ some (t+1) ∧ a.alive t v := by
      unfold Adversary.alive; constructor
      · intro h; exact ⟨fun e => (Nat.lt_irrefl _ (h _ e)),fun s hs => Nat.lt_trans (Nat.lt_succ_self _) (h _ hs)⟩
      · rintro ⟨ne,h⟩ s e; have := h s e; by_contra! hh; exact ne (by convert e using 2 <;> omega)
    rw [step,← ih]; by_cases h : a.crashTime v = some (t+1) <;> simp [config,h]
end

section
variable {W : Type} (H : SimpleGraph W) (id : W → ℕ) (X : Set W) (adv : Adversary W)
private theorem aliveEarlier {i j} {w : W} (h : adv.alive j w) (ij : i ≤ j) : adv.alive i w := fun s e => lt_of_le_of_lt ij (h s e)
end
section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (a : Adversary V) (t : ℕ)
private noncomputable abbrev cfg := gatherCfg G id lab a t
private def has (r : ℕ) (v : V) (σ : CrashLocal.ConsNbhd.Star L) := ∃ s, cfg G id lab a t r v = some s ∧ σ ∈ s.K
private theorem clock {r v s} (rt : r ≤ t) (h : cfg G id lab a t r v = some s) : s.round = r := by
  classical
  induction r generalizing s with
  | zero => unfold cfg gatherCfg config at h; split at h <;> simp_all [gather,gatherThen] <;> subst s <;> rfl
  | succ r ih =>
    change (if a.crashTime v = some (r+1) then none else (cfg G id lab a t r v).map _) = some s at h
    split at h
    · contradiction
    · cases hz : cfg G id lab a t r v with
      | none => rw [hz] at h; contradiction
      | some z => rw [hz] at h; injection h with h; subst s; have eq := ih (by omega) hz; simp [gather,gatherThen,eq,show r<t by omega]
private theorem initHas (v : V) (σ : CrashLocal.ConsNbhd.Star L) : has G id lab a t 0 v σ ↔ a.alive 0 v ∧ σ = starOf G id lab v := by
  classical
  unfold has cfg gatherCfg config; by_cases e : a.crashTime v = some 0
  · simp [e,Adversary.alive]
  · have live : a.alive 0 v := by intro s hs; cases s <;> simp_all
    simp [e,live,gather,gatherThen,starOf]
private def edgeOK (r : ℕ) (u v : V) := G.Adj u v ∧ (a.crashTime u = some r → a.delivered u v)
private theorem msgHas {r u v σ} (rt : r < t) :
    (∃ M : Set (CrashLocal.ConsNbhd.Star L), msgFrom G id (gather (L:=L) t) a (cfg G id lab a t r) (r+1) u v = some M ∧ σ ∈ M) ↔ edgeOK G a (r+1) u v ∧ has G id lab a t r u σ := by
  classical
  unfold msgFrom edgeOK has
  split
  next he =>
    cases hs : cfg G id lab a t r u with
    | none => simp [he.1,he.2,Option.map]
    | some s => simp [he.1,he.2,Option.map,gather,gatherThen,clock G id lab a t rt.le hs,rt]; exact fun _ => he.2
  next he => simp [he]
private theorem hasStep (inj : Function.Injective id) {r v σ} (rt : r<t) :
    has G id lab a t (r+1) v σ ↔ a.alive (r+1) v ∧ (has G id lab a t r v σ ∨ ∃ u, edgeOK G a (r+1) u v ∧ has G id lab a t r u σ) := by
  classical
  let c := cfg G id lab a t r
  have inb : (∃ (i : ℕ) (M : Set (CrashLocal.ConsNbhd.Star L)), inbox G id (gather t) a c (r+1) v i = some M ∧ σ ∈ M) ↔ ∃ u, edgeOK G a (r+1) u v ∧ has G id lab a t r u σ := by
    unfold inbox; constructor
    · rintro ⟨i,M,hi,hm⟩; split at hi
      next h => exact ⟨h.choose,(msgHas G id lab a t rt).mp ⟨M,hi,hm⟩⟩
      next => contradiction
    · rintro ⟨u,hu⟩; obtain ⟨M,hh,hm⟩ := (msgHas G id lab a t rt).mpr hu
      refine ⟨id u,M,?_,hm⟩; split
      next h => rwa [inj h.choose_spec]
      next h => exact (h ⟨_,rfl⟩).elim
  by_cases hv : a.alive (r+1) v
  · have ne : a.crashTime v ≠ some (r+1) := fun e => Nat.lt_irrefl _ (hv _ e)
    obtain ⟨s,hs⟩ := (live_cfg G id lab (gather t) a r v).mpr (aliveEarlier a hv (Nat.le_succ _)); change c v = some s at hs
    have current : has G id lab a t r v σ ↔ σ ∈ s.K := by unfold has; change (∃ z,c v = some z ∧ _) ↔ _; rw [hs]; exact ⟨fun ⟨_,e,h⟩ => Option.some.inj e ▸ h,fun h => ⟨_,rfl,h⟩⟩
    have nextCfg : cfg G id lab a t (r+1) v = some ((gather t).update s (inbox G id (gather t) a c (r+1) v)) := by change (if _ then none else (c v).map _) = _; simp [ne,hs]; rfl
    rw [← inb,current]; unfold has; simp [nextCfg,hv,gather,gatherThen,clock G id lab a t rt.le hs,rt]
  · exact ⟨fun ⟨s,hs,_⟩ => (hv ((live_cfg G id lab (gather t) a _ _).mp ⟨s,hs⟩)).elim,fun h => (hv h.1).elim⟩
end

section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (a : Adversary V) (t : ℕ) (inj : Function.Injective id)
include inj in
private theorem zeroStar {v x} : holdsStar G id lab a t 0 v x ↔ a.alive 0 v ∧ x=v := by
  change has _ _ _ _ _ _ _ _ ↔ _; rw [initHas]; constructor
  · rintro ⟨h,e⟩; exact ⟨h,inj (congrArg CrashLocal.ConsNbhd.Star.root e)⟩
  · rintro ⟨h,rfl⟩; exact ⟨h,rfl⟩
include inj in
private theorem keepStar {i k v x} (h : holdsStar G id lab a t i v x) (ik : i ≤ k) (kt : k ≤ t) (alive : a.alive k v) : holdsStar G id lab a t k v x := by
  induction k,ik using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact (hasStep G id lab a t inj (by omega)).mpr ⟨alive,Or.inl (ih (by omega) (aliveEarlier a alive (by omega)))⟩
include inj in
private theorem owns {k v} (kt : k ≤ t) (av : a.alive k v) : holdsStar G id lab a t k v v := keepStar G id lab a t inj ((zeroStar G id lab a t inj).mpr ⟨aliveEarlier a av (Nat.zero_le _),rfl⟩) (Nat.zero_le _) kt av
private theorem starLive {k v x} (h : holdsStar G id lab a t k v x) : a.alive k v := (live_cfg G id lab (gather t) a k v).mp ⟨_,h.choose_spec.1⟩
include inj in
private theorem deliverStar {k u v x} (kt : k<t) (e : edgeOK G a (k+1) u v) (hv : a.alive (k+1) v) (h : holdsStar G id lab a t k u x) : holdsStar G id lab a t (k+1) v x := (hasStep G id lab a t inj kt).mpr ⟨hv,Or.inr ⟨u,e,h⟩⟩
private theorem goodEdge {k u v} (e : G.Adj u v) (hu : a.alive k u) : edgeOK G a k u v := ⟨e,fun hh => (Nat.lt_irrefl _ (hu _ hh)).elim⟩
include inj in
private theorem chain {r v x} (rt : r ≤ t) (h : firstLearns G id lab a t r v x) :
    ∃ p : ℕ → V, p 0 = x ∧ p r = v ∧ (∀ i ≤ r, firstLearns G id lab a t i (p i) x) ∧
      (∀ i < r, G.Adj (p i) (p (i+1))) ∧ (∀ i, 1 ≤ i → i ≤ r → receivesStar G id lab a t i (p (i-1)) (p i) x) ∧
      ∀ i ≤ r, holdsStar G id lab a t r v (p i) := by
  induction r generalizing v with
  | zero =>
    obtain ⟨av,eq⟩ := (zeroStar G id lab a t inj).mp h.1; subst x
    refine ⟨fun _ => v,rfl,rfl,?_,by simp,by omega,?_⟩
    · intro i hi; obtain rfl : i=0 := by omega
      exact h
    · intro i _; exact h.1
  | succ r ih =>
    have lt : r<t := by omega
    obtain ⟨av,st⟩ := (hasStep G id lab a t inj lt).mp h.1
    obtain ⟨u,edge,hu⟩ := st.resolve_left (h.2 r (Nat.lt_succ_self _))
    have au := starLive G id lab a t hu
    have fu : firstLearns G id lab a t r u x := ⟨hu,fun j jr hj => h.2 (j+1) (by omega) (deliverStar G id lab a t inj (by omega) (goodEdge G a edge.1 (aliveEarlier a au jr)) (aliveEarlier a av (by omega)) hj)⟩
    obtain ⟨p,head,tail,first,adj,recs,known⟩ := ih lt.le fu
    let q i := if i ≤ r then p i else v
    have old i (hi : i≤r) : q i = p i := if_pos hi
    have last : q (r+1) = v := if_neg (by omega)
    have recV : receivesStar G id lab a t (r+1) u v x := ⟨edge.1,av,(msgHas G id lab a t lt).mpr ⟨edge,hu⟩⟩
    refine ⟨q,(old 0 (by omega)).trans head,last,?_,?_,?_,?_⟩
    · intro i hi; by_cases e : i≤r; rw [old i e]; exact first i e
      obtain rfl : i = r+1 := by omega
      rwa [last]
    · intro i hi; by_cases e : i<r; rw [old i e.le,old (i+1) e]; exact adj i e
      have eq : i=r := by omega
      subst i; rw [old r le_rfl,tail,last]; exact edge.1
    · intro i lo hi; by_cases e : i≤r; rw [old i e,old (i-1) (by omega)]; exact recs i lo e
      obtain rfl : i=r+1 := by omega
      simpa only [Nat.add_sub_cancel,last,old r le_rfl,tail] using recV
    · intro i hi; by_cases e : i≤r; rw [old i e]; exact deliverStar G id lab a t inj lt edge av (known i e)
      obtain rfl : i=r+1 := by omega
      rw [last]; exact owns G id lab a t inj rt av
end

section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (a : Adversary V) (t : ℕ) (inj : Function.Injective id)
include inj in
private theorem genuine {r v σ} (rt : r ≤ t) (h : has G id lab a t r v σ) : ∃ x, σ = starOf G id lab x := by
  induction r generalizing v with
  | zero => exact ⟨v,((initHas G id lab a t v σ).mp h).2⟩
  | succ r ih => rcases ((hasStep G id lab a t inj (by omega)).mp h).2 with old|⟨_,_,old⟩ <;> exact ih (by omega) old
include inj in
private theorem decode (v : V) (hv : a.alive t v) : Represents id lab (reconstruct (Kset G id lab a t v)) ((⊤ : G.Subgraph).induce (Qset G id lab a t v)) := by
  classical
  obtain ⟨s,hs⟩ := (live_cfg G id lab (gather t) a t v).mpr hv
  change gatherCfg G id lab a t t v = some s at hs
  let Q := Qset G id lab a t v
  have spec σ : has G id lab a t t v σ ↔ σ ∈ s.K := by
    unfold has cfg; rw [hs]; constructor
    · rintro ⟨z,e,h⟩; obtain rfl := Option.some.inj e; exact h
    · intro h; exact ⟨_,rfl,h⟩
  have image : s.K = starOf G id lab '' Q := by
    ext σ; constructor
    · intro h; obtain ⟨x,rfl⟩ := genuine G id lab a t inj le_rfl ((spec _).mpr h); exact ⟨x,(spec _).mpr h,rfl⟩
    · rintro ⟨x,h,rfl⟩; exact (spec _).mp h
  have keq : Kset G id lab a t v = starOf G id lab '' Q := by simpa [Kset,hs] using image
  rw [keq]; change Represents id lab (reconstruct (starOf G id lab '' Q)) ((⊤ : G.Subgraph).induce Q)
  refine ⟨?_,?_,?_⟩
  · ext j; constructor
    · rintro ⟨_,⟨u,hu,rfl⟩,e⟩; exact ⟨u,hu,e⟩
    · rintro ⟨u,hu,rfl⟩; exact ⟨_,⟨u,hu,rfl⟩,rfl⟩
  · ext e; constructor
    · rintro ⟨_,⟨u,hu,rfl⟩,_,⟨w,hw,rfl⟩,⟨j,hj,he⟩,rfl⟩
      have ej : j=w := inj he
      subst j
      exact ⟨s(u,w),⟨hu,hw,hj⟩,rfl⟩
    · rintro ⟨e,he,rfl⟩; induction e using Sym2.inductionOn with
      | _ u w => exact ⟨_,⟨u,he.1,rfl⟩,_,⟨w,he.2.1,rfl⟩,⟨w,he.2.2,rfl⟩,rfl⟩
  · intro u hu; unfold reconstruct; dsimp only; split
    next h =>
      obtain ⟨w,hw,eq⟩ := h.choose_spec.1
      have same : w=u := inj ((congrArg CrashLocal.ConsNbhd.Star.root eq).trans h.choose_spec.2)
      rw [← eq,same]; rfl
    next h => exact (h ⟨_,⟨u,hu,rfl⟩,rfl⟩).elim
end

private theorem pathWalk {V : Type} (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) (e : ∀ j<n, G.Adj (p j) (p (j+1))) :
    ∃ walk : G.Walk (p n) (p 0), walk.length = n ∧ ∀ z ∈ walk.support, ∃ i ≤ n, p i=z := by
  induction n with
  | zero => exact ⟨.nil,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨w,len,mem⟩ := ih (fun j hj => e j (by omega)); refine ⟨.cons (e n (by omega)).symm w,by simp [len],?_⟩
    intro z hz; rcases List.mem_cons.mp hz with eq|old
    · exact ⟨_,le_rfl,eq.symm⟩
    · obtain ⟨i,hi,rfl⟩ := mem z old; exact ⟨_,by omega,rfl⟩


theorem checked {V L : Type} [Fintype V] (n cID : ℕ) (G : SimpleGraph V)
    (id : V → ℕ) (lab : V → L) (hG : StandingGraph n cID id) (t : ℕ) (adv : Adversary V) :
    (∀ v, adv.alive t v →
      (ballIn G {w | adv.alive t w} v t ⊆ Qset G id lab adv t v ∧
        Qset G id lab adv t v ⊆ gBall G v t) ∧
      (∀ x r, r ≤ t → firstLearns G id lab adv t r v x →
        ∃ p : ℕ → V, p 0 = x ∧ p r = v ∧ Set.InjOn p (Set.Iic r) ∧
          (∀ i < r, G.Adj (p i) (p (i + 1))) ∧
          (∀ i, 1 ≤ i → i ≤ r → firstLearns G id lab adv t i (p i) x ∧
            receivesStar G id lab adv t i (p (i - 1)) (p i) x) ∧
          (∀ i ≤ r, p i ∈ Qset G id lab adv t v)) ∧
      (∀ x ∈ Qset G id lab adv t v, x ∈ ballIn G (Qset G id lab adv t v) v t)) ∧
    (∀ v x r, r ≤ t → firstLearns G id lab adv t r v x →
      ∃ p : ℕ → V, p 0 = x ∧ p r = v ∧ Set.InjOn p (Set.Iic r) ∧
        (∀ i < r, G.Adj (p i) (p (i + 1))) ∧
        (∀ i, 1 ≤ i → i ≤ r → firstLearns G id lab adv t i (p i) x ∧
          receivesStar G id lab adv t i (p (i - 1)) (p i) x)) ∧
    (∀ v, adv.alive t v →
      Represents id lab (reconstruct (Kset G id lab adv t v))
        ((⊤ : G.Subgraph).induce (Qset G id lab adv t v))) ∧
    ((∀ v, adv.crashTime v = none) → ∀ v, Qset G id lab adv t v = gBall G v t) := by
  classical
  have inj := hG.2.1
  let Q := Qset G id lab adv t
  have overlap {v x} (h : x ∈ ballIn G {w | adv.alive t w} v t) : x ∈ Q v := by
    obtain ⟨p,pt,live⟩ := h
    have go {v x} (w : G.Walk v x) (wt : w.length ≤ t) (alive : ∀ z ∈ w.support, adv.alive t z) : holdsStar G id lab adv t w.length v x := by
      induction w with
      | nil => exact owns G id lab adv t inj (Nat.zero_le _) (aliveEarlier _ (alive _ (by simp)) (Nat.zero_le _))
      | @cons v u x edge w ih =>
        have lt : w.length < t := by simpa using wt
        have au := alive u (by simp [w.start_mem_support]); have av := alive v (by simp)
        exact deliverStar G id lab adv t inj lt (goodEdge G adv edge.symm (aliveEarlier _ au lt)) (aliveEarlier _ av lt) (ih lt.le (fun z hz => alive z (by simp [hz])))
    exact keepStar G id lab adv t inj (go p pt live) pt le_rfl (live _ p.start_mem_support)
  have getsWalk {v x} (hv : adv.alive t v) (hx : x ∈ Q v) : x ∈ ballIn G (Q v) v t := by
    have ex : ∃ j, holdsStar G id lab adv t j v x := ⟨t,hx⟩
    have lim : Nat.find ex ≤ t := Nat.find_min' ex hx
    obtain ⟨p,head,tail,_,adj,_,known⟩ := chain G id lab adv t inj lim ⟨Nat.find_spec ex,fun i hi => Nat.find_min ex hi⟩
    obtain ⟨w,len,mem⟩ := pathWalk G p _ adj
    have res : p 0 ∈ ballIn G (Q v) (p (Nat.find ex)) t := by
      refine ⟨w,by simpa only [len] using lim,?_⟩; intro z hz; obtain ⟨i,hi,rfl⟩ := mem z hz
      exact keepStar G id lab adv t inj (known i hi) lim le_rfl hv
    simpa only [head,tail] using res
  have outer {v x} (hv : adv.alive t v) (hx : x ∈ Q v) : x ∈ gBall G v t := by
    obtain ⟨w,le,_⟩ := getsWalk hv hx; exact (G.edist_le w).trans (by exact_mod_cast le)
  have nodup {p : ℕ → V} {r x} (all : ∀ i≤r, firstLearns G id lab adv t i (p i) x) : Set.InjOn p (Set.Iic r) := by
    intro i hi j hj eq; have u := all i hi; have v := all j hj; rcases lt_trichotomy i j with lt|e|gt
    · exact (v.2 i lt (eq ▸ u.1)).elim
    · exact e
    · exact (u.2 j gt (eq.symm ▸ v.1)).elim
  refine ⟨?_,?_,fun v hv => decode G id lab adv t inj v hv,?_⟩
  · intro v hv; refine ⟨⟨fun _ hx => overlap hx,fun _ hx => outer hv hx⟩,?_,fun _ hx => getsWalk hv hx⟩
    intro x r rt h; obtain ⟨p,head,tail,first,adj,rec,known⟩ := chain G id lab adv t inj rt h
    exact ⟨p,head,tail,nodup first,adj,fun i il ir => ⟨first i ir,rec i il ir⟩,fun i hi => keepStar G id lab adv t inj (known i hi) rt le_rfl hv⟩
  · intro v x r rt h; obtain ⟨p,head,tail,first,adj,rec,_⟩ := chain G id lab adv t inj rt h
    exact ⟨p,head,tail,nodup first,adj,fun i il ir => ⟨first i ir,rec i il ir⟩⟩
  · intro safe v; have alive (z : V) : adv.alive t z := by intro s hs; simp [safe z] at hs
    ext x; constructor
    · exact outer (alive v)
    · intro hx; change G.edist v x ≤ (t:ℕ∞) at hx
      have ne : G.edist v x ≠ ⊤ := ne_top_of_le_ne_top (by simp) hx
      obtain ⟨w,eq⟩ := SimpleGraph.exists_walk_of_edist_ne_top ne
      exact overlap ⟨w,by rw [← eq] at hx; exact_mod_cast hx, fun z _ => alive z⟩


end M8
namespace M9
section
variable {V L O : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (P : NodeProgram L O) (a : Adversary V)
private theorem live_cfg (t : ℕ) (v : V) : (∃ s, config G id lab P a t v = some s) ↔ a.alive t v := by
  classical
  induction t with
  | zero => by_cases h : a.crashTime v = some 0
            · simp [config,h,Adversary.alive]
            · simp [config,h,Adversary.alive]; intro s hs; cases s <;> simp_all
  | succ t ih =>
    have step : a.alive (t+1) v ↔ a.crashTime v ≠ some (t+1) ∧ a.alive t v := by
      unfold Adversary.alive; constructor
      · intro h; exact ⟨fun e => (Nat.lt_irrefl _ (h _ e)),fun s hs => Nat.lt_trans (Nat.lt_succ_self _) (h _ hs)⟩
      · rintro ⟨ne,h⟩ s e; have := h s e; by_contra! hh; exact ne (by convert e using 2 <;> omega)
    rw [step,← ih]; by_cases h : a.crashTime v = some (t+1) <;> simp [config,h]
end

section
variable {W : Type} (H : SimpleGraph W) (id : W → ℕ) (X : Set W) (adv : Adversary W)
private theorem aliveEarlier {i j} {w : W} (h : adv.alive j w) (ij : i ≤ j) : adv.alive i w := fun s e => lt_of_le_of_lt ij (h s e)
private theorem knowsLive {r w} (h : informed H id X adv r w) : adv.alive r w := (live_cfg H id _ flood adv r w).mp ⟨true,h⟩
private theorem survivesLive {w : W} (hw : w ∈ adv.survivors) (r) : adv.alive r w := by intro s e; change adv.crashTime w = none at hw; simp [hw] at e
private theorem startKnow {w} (h : informed H id X adv 0 w) : w ∈ X := by
  classical
  by_contra no; by_cases e : adv.crashTime w = some 0 <;> simp [informed,config,flood,no,e] at h
private theorem floodStep (inj : Function.Injective id) (r : ℕ) (v : W) :
    informed H id X adv (r+1) v ↔ adv.alive (r+1) v ∧ (informed H id X adv r v ∨
      ∃ u, H.Adj u v ∧ (adv.crashTime u = some (r+1) → adv.delivered u v) ∧ informed H id X adv r u) := by
  classical
  let c := config H id (fun w => decide (w ∈ X)) flood adv r
  have msg (u) : msgFrom H id flood adv c (r+1) u v = some true ↔ H.Adj u v ∧ (adv.crashTime u = some (r+1) → adv.delivered u v) ∧ informed H id X adv r u := by
    unfold msgFrom; by_cases e : H.Adj u v ∧ (adv.crashTime u = some (r+1) → adv.delivered u v)
    · simp [e,e.1,e.2,flood,c,informed]
    · simp [e]; tauto
  have messages : (∃ i, inbox H id flood adv c (r+1) v i = some true) ↔ ∃ u, H.Adj u v ∧ (adv.crashTime u = some (r+1) → adv.delivered u v) ∧ informed H id X adv r u := by
    unfold inbox; constructor
    · rintro ⟨i,hi⟩; split at hi
      next h => exact ⟨h.choose,(msg _).mp hi⟩
      next => contradiction
    · rintro ⟨u,hu⟩; refine ⟨id u,?_⟩; split
      next h => rw [inj h.choose_spec]; exact (msg _).mpr hu
      next h => exact (h ⟨u,rfl⟩).elim
  by_cases alive : adv.alive (r+1) v
  · have ne : adv.crashTime v ≠ some (r+1) := fun e => Nat.lt_irrefl _ (alive _ e)
    obtain ⟨s,hs⟩ := (live_cfg H id _ flood adv r v).mpr (aliveEarlier adv alive (Nat.le_succ _))
    change c v = some s at hs
    change (if adv.crashTime v = some (r+1) then none else (c v).map (fun s => flood.update s (inbox H id flood adv c (r+1) v))) = some true ↔ _
    simp only [ne,if_false,hs,Option.map_some,Option.some.injEq,alive,true_and,← messages]; change _ ↔ c v = some true ∨ _; rw [hs]; cases s <;> simp [flood]
  · exact ⟨fun h => (alive (knowsLive H id X adv h)).elim,fun h => (alive h.1).elim⟩
end

theorem checked {W : Type} [Fintype W] (n cID : ℕ) (H : SimpleGraph W)
    (id : W → ℕ) (hG : StandingGraph n cID id) (X : Set W) (adv : Adversary W) (Lb : ℕ)
    (hL : ∀ a ∈ X, ∀ b (p : H.Walk a b), p.IsPath → p.length ≤ Lb) :
    (∀ w r, Lb ≤ r → informed H id X adv r w → informed H id X adv Lb w) ∧
    (∀ u ∈ adv.survivors, ∀ w ∈ adv.survivors, ReachIn H adv.survivors u w →
      (informed H id X adv Lb u ∧ informed H id X adv Lb w) ∨
      (∀ r, ¬ informed H id X adv r u ∧ ¬ informed H id X adv r w)) ∧
    (Nonempty W → ∀ u ∈ adv.survivors, ∀ w ∈ adv.survivors, ReachIn H adv.survivors u w →
      (informed H id X adv (Fintype.card W - 1) u ↔
        informed H id X adv (Fintype.card W - 1) w)) := by
  classical
  let F := informed H id X adv
  have step := floodStep H id X adv hG.2.1
  have keep {t k v} (h : F t v) (tk : t ≤ k) (alive : adv.alive k v) : F k v := by
    induction k,tk using Nat.le_induction with
    | base => exact h
    | succ k _ ih => exact (step k v).mpr ⟨alive,Or.inl (ih (aliveEarlier adv alive (Nat.le_succ _)))⟩
  have send {t u v} (hu : F t u) (uv : H.Adj u v) (au : adv.alive (t+1) u) (av : adv.alive (t+1) v) : F (t+1) v :=
    (step t v).mpr ⟨av, Or.inr ⟨u,uv,fun e => (Nat.lt_irrefl _ (au _ e)).elim,hu⟩⟩
  let First t v := F t v ∧ ∀ j < t, ¬F j v
  have trail {t v} (h : First t v) : ∃ x ∈ X, ∃ p : H.Walk x v, p.IsPath ∧ p.length = t ∧ ∀ u ∈ p.support, ∃ j ≤ t, F j u := by
    induction t generalizing v with
    | zero => exact ⟨v,startKnow H id X adv h.1,.nil,by simp, rfl,by simpa using h.1⟩
    | succ t ih =>
      obtain ⟨av,hstep⟩ := (step t v).mp h.1
      obtain ⟨u,uv,_,hu⟩ := hstep.resolve_left (h.2 t (Nat.lt_succ_self _))
      have au := knowsLive H id X adv hu
      have firstU : First t u := ⟨hu,fun j jt hj => h.2 (j+1) (by omega) (send hj uv (aliveEarlier adv au jt) (aliveEarlier adv av (by omega)))⟩
      obtain ⟨x,hx,p,path,len,known⟩ := ih firstU
      have fresh : v ∉ p.support := by intro hv; obtain ⟨j,hj,hk⟩ := known v hv; exact h.2 j (by omega) hk
      refine ⟨x,hx,p.concat uv,path.concat fresh uv,by simp [len],?_⟩
      intro w hw; rw [SimpleGraph.Walk.support_concat,List.mem_append] at hw
      rcases hw with old|last
      · obtain ⟨j,hj,hk⟩ := known w old; exact ⟨j,by omega,hk⟩
      · have eq : w = v := by simpa using last
        exact ⟨_,le_rfl,eq.symm ▸ h.1⟩
  have cutoff (b : ℕ) (bound : ∀ x ∈ X, ∀ v (p : H.Walk x v), p.IsPath → p.length ≤ b) {v r} (br : b ≤ r) (h : F r v) : F b v := by
    have ex : ∃ j, F j v := ⟨r,h⟩
    have first : First (Nat.find ex) v := ⟨Nat.find_spec ex,fun j hj => Nat.find_min ex hj⟩
    obtain ⟨x,hx,p,path,len,_⟩ := trail first
    apply keep first.1 (len ▸ bound x hx v p path) (aliveEarlier adv (knowsLive H id X adv h) br)
  have spread {u v} (r : ℕ) (h : F r u) (p : H.Walk u v) (live : ∀ w ∈ p.support, w ∈ adv.survivors) : ∃ k, r ≤ k ∧ F k v := by
    induction p generalizing r with
    | nil => exact ⟨r,le_rfl,h⟩
    | @cons u y v uy p ih =>
      have rest : ∀ w ∈ p.support, w ∈ adv.survivors := fun w hw => live w (by simp [hw])
      have hy := send h uy (survivesLive adv (live u (by simp)) _) (survivesLive adv (rest y p.start_mem_support) _)
      obtain ⟨k,hk,kh⟩ := ih (r+1) hy rest; exact ⟨k,by omega,kh⟩
  have transfer (b : ℕ) (bound : ∀ x ∈ X, ∀ v (p : H.Walk x v), p.IsPath → p.length ≤ b) {u v} (reach : ReachIn H adv.survivors u v) {r} (h : F r u) : F b v := by
    obtain ⟨p,live⟩ := reach; obtain ⟨k,_,hk⟩ := spread r h p live
    rcases le_total b k with le|le
    · exact cutoff b bound le hk
    · exact keep hk le (survivesLive adv (live v p.end_mem_support) _)
  have back {u v} (h : ReachIn H adv.survivors u v) : ReachIn H adv.survivors v u := by
    obtain ⟨p,live⟩ := h; exact ⟨p.reverse,fun w hw => live w (by simpa using hw)⟩
  refine ⟨fun w r le h => cutoff Lb hL le h,?_,?_⟩
  · intro u hu w hw reach; by_cases h : ∃ r, F r u
    · obtain ⟨r,h⟩ := h; have fw := transfer Lb hL reach h; exact Or.inl ⟨transfer Lb hL (back reach) fw,fw⟩
    · exact Or.inr (fun r => ⟨fun hr => h ⟨r,hr⟩,fun hr => h ⟨_,transfer Lb hL (back reach) hr⟩⟩)
  · intro _ u hu w hw reach
    have cb : ∀ x ∈ X, ∀ v (p : H.Walk x v), p.IsPath → p.length ≤ Fintype.card W - 1 := by
      intro x _ v p path; have := path.length_lt; omega
    exact ⟨transfer _ cb reach,transfer _ cb (back reach)⟩

end M9
section
variable {L : Type} (H : View L)
private theorem ballGrow (x r : ℕ) : H.ballSet x r ⊆ H.ballSet x (r+1) := fun _ h => Or.inl h
private theorem ballMono (x : ℕ) {i j : ℕ} (h : i ≤ j) : H.ballSet x i ⊆ H.ballSet x j := by
  induction j,h using Nat.le_induction with
  | base => rfl
  | succ k _ ih => exact ih.trans (ballGrow H x k)
private theorem selfBall {x : ℕ} (h : x ∈ H.nodes) (r : ℕ) : x ∈ H.ballSet x r := ballMono H x (Nat.zero_le r) ⟨rfl,h⟩
private theorem ballNodes (x k : ℕ) : H.ballSet x k ⊆ H.nodes := by
  induction k with
  | zero => rintro _ ⟨rfl,h⟩; exact h
  | succ k ih => rintro _ (h|h); exact ih h; exact h.1
private theorem neighborBall {x y : ℕ} (hx : x ∈ H.nodes) (e : s(x,y) ∈ H.edges) (r : ℕ) : H.ballSet y r ⊆ H.ballSet x (r+1) := by
  induction r with
  | zero => rintro z ⟨rfl,hz⟩; exact Or.inr ⟨hz,x,⟨rfl,hx⟩,e⟩
  | succ r ih =>
    rintro z (old|⟨hz,b,hb,edge⟩); exact Or.inl (ih old); exact Or.inr ⟨hz,b,ih hb,edge⟩
private theorem trimBall (S : Set ℕ) (x k : ℕ) (keep : H.ballSet x k ⊆ S) : (H.induce S).ballSet x k = H.ballSet x k := by
  induction k with
  | zero => ext z; change (z=x ∧ x ∈ H.nodes ∩ S) ↔ (z=x ∧ x ∈ H.nodes); exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,keep ⟨rfl,h.2⟩⟩⟩
  | succ k ih =>
    have small := (ballGrow H x k).trans keep
    simp only [View.ballSet,ih small]; ext z; constructor
    · rintro (h|⟨hz,b,hb,he⟩); exact Or.inl h; exact Or.inr ⟨hz.1,b,hb,he.1⟩
    · rintro (h|⟨hz,b,hb,he⟩); exact Or.inl h
      have sz := keep (Or.inr ⟨hz,b,hb,he⟩); exact Or.inr ⟨⟨hz,sz⟩,b,hb,he,by simpa using And.intro (small hb) sz⟩
private theorem doubleTrim {S T : Set ℕ} (ts : T ⊆ S) : (H.induce S).induce T = H.induce T := by
  unfold View.induce; congr 1
  · ext i; change ((_ ∧ _) ∧ _) ↔ _ ∧ _; exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,ts h.2⟩,h.2⟩⟩
  · ext e; change ((_ ∧ _) ∧ _) ↔ _ ∧ _; exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun i hi => ts (h.2 i hi)⟩,h.2⟩⟩
private theorem compareTrim {x y R : ℕ} (hr : 1 ≤ R) (hx : x ∈ H.nodes) (hy : y ∈ H.nodes) (edge : s(x,y) ∈ H.edges) :
    let U := H.induce (H.ballSet x R); let V := H.induce (H.ballSet y R)
    View.LabEq (U.induce (U.compSet R x y)) (V.induce (V.compSet R x y)) := by
  have k : R-1+1 = R := by omega
  have xx := ballMono H x (Nat.sub_le R 1); have yy := ballMono H y (Nat.sub_le R 1)
  have xy := neighborBall H hx edge (R-1); have yx := neighborBall H hy (by rw [Sym2.eq_swap]; exact edge : s(y,x) ∈ H.edges) (R-1)
  rw [k] at xy yx; dsimp only; simp only [View.compSet,trimBall H _ _ _ xx,trimBall H _ _ _ yy,trimBall H _ _ _ xy,trimBall H _ _ _ yx,
    doubleTrim H (Set.union_subset xx xy),doubleTrim H (Set.union_subset yx yy)]
  exact ⟨rfl,rfl,fun _ _ => rfl⟩
end

section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (H : View L) (U : Set V) (inj : Function.Injective id)
private abbrev induced (A : Set V) := (⊤ : G.Subgraph).induce A
variable (rep : Represents id lab H (induced G U))
include rep inj in
private theorem codedEdge {u v} : s(id u,id v) ∈ H.edges ↔ u ∈ U ∧ v ∈ U ∧ G.Adj u v := by
  rw [rep.2.1]; constructor
  · rintro ⟨e,he,eq⟩; have eq' : e = s(u,v) := Sym2.map.injective inj eq; subst e; exact he
  · intro h; exact ⟨s(u,v),h,rfl⟩
include rep inj in
private theorem repCut (S : Set ℕ) : Represents id lab (H.induce S) (induced G (U ∩ id ⁻¹' S)) := by
  refine ⟨?_,?_,fun v hv => rep.2.2 v hv.1⟩
  · ext k; change (k ∈ H.nodes ∧ k ∈ S) ↔ ∃ v ∈ U ∩ id ⁻¹' S, id v = k
    rw [rep.1]; constructor
    · rintro ⟨⟨v,hv,rfl⟩,hk⟩; exact ⟨v,⟨hv,hk⟩,rfl⟩
    · rintro ⟨v,⟨hv,hk⟩,rfl⟩; exact ⟨⟨v,hv,rfl⟩,hk⟩
  · ext e; constructor
    · rintro ⟨he,cut⟩; rw [rep.2.1] at he; obtain ⟨b,hb,rfl⟩ := he
      induction b using Sym2.inductionOn with
      | _ u v => exact ⟨s(u,v),⟨⟨hb.1,cut (id u) (by simp)⟩,⟨hb.2.1,cut (id v) (by simp)⟩,hb.2.2⟩,rfl⟩
    · rintro ⟨b,hb,rfl⟩; induction b using Sym2.inductionOn with
      | _ u v => exact ⟨(codedEdge G id lab H U inj rep).mpr ⟨hb.1.1,hb.2.1.1,hb.2.2⟩,by simpa using And.intro hb.1.2 hb.2.1.2⟩
include rep inj in
private theorem ballModel (v : V) (k : ℕ) : H.ballSet (id v) k = id '' ballIn G U v k := by
  induction k with
  | zero =>
    ext j; constructor
    · rintro ⟨rfl,hv⟩; rw [rep.1] at hv; obtain ⟨u,hu,eq⟩ := hv; have e := inj eq; subst u; exact ⟨v,⟨.nil,by simp,by simpa using hu⟩,rfl⟩
    · rintro ⟨w,⟨p,hp,inside⟩,rfl⟩; cases p with
      | nil => exact ⟨rfl,rep.1 ▸ Set.mem_image_of_mem _ (inside _ (by simp))⟩
      | cons => simp at hp
  | succ k ih =>
    ext j; constructor
    · rintro (old|⟨hj,b,hb,edge⟩)
      · rw [ih] at old; obtain ⟨z,⟨p,pl,mem⟩,rfl⟩ := old; exact ⟨z,⟨p,by omega,mem⟩,rfl⟩
      · rw [rep.1] at hj; obtain ⟨z,hz,rfl⟩ := hj; rw [ih] at hb; obtain ⟨u,⟨p,pl,mem⟩,rfl⟩ := hb
        obtain ⟨_,_,e⟩ := (codedEdge G id lab H U inj rep).mp edge
        exact ⟨z,⟨p.concat e,by simp; omega,by intro y hy; rw [SimpleGraph.Walk.support_concat,List.mem_append] at hy; rcases hy with h|h; exact mem y h; simpa [List.mem_singleton.mp h] using hz⟩,rfl⟩
    · rintro ⟨w,⟨p,pl,mem⟩,rfl⟩
      induction p using SimpleGraph.Walk.concatRec with
      | Hnil => exact Or.inl (selfBall H (rep.1 ▸ ⟨_,mem _ (by simp),rfl⟩) k)
      | Hconcat p e _ =>
        rw [SimpleGraph.Walk.support_concat] at mem; simp only [SimpleGraph.Walk.length_concat] at pl
        have old : ∀ z ∈ p.support, z ∈ U := fun z hz => mem z (List.mem_append_left _ hz)
        have h1 := old _ p.end_mem_support; have h2 := mem _ (List.mem_append_right _ (List.mem_singleton_self _))
        exact Or.inr ⟨rep.1 ▸ ⟨_,h2,rfl⟩,_,ih ▸ ⟨_,⟨p,by omega,old⟩,rfl⟩,(codedEdge G id lab H U inj rep).mpr ⟨h1,h2,e⟩⟩
end

section
variable {V L Out : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (a : Adversary V) (t : ℕ) (fin : ℕ → Set (CrashLocal.ConsNbhd.Star L) → Out)
private theorem gatherAgree (r : ℕ) : config G id lab (gatherThen t fin) a r = gatherCfg G id lab a t r := by
  induction r with
  | zero => rfl
  | succ r ih => funext v; unfold gatherCfg; simp only [config,ih]; rfl
private theorem myID {r v s} (h : gatherCfg G id lab a t r v = some s) : s.me = id v := by
  classical
  induction r generalizing s with
  | zero => unfold gatherCfg config at h; split at h <;> simp_all [gather,gatherThen] <;> subst s <;> rfl
  | succ r ih =>
    change (if a.crashTime v = some (r+1) then none else (gatherCfg G id lab a t r v).map _) = some s at h
    split at h; · contradiction
    cases hz : gatherCfg G id lab a t r v with
    | none => rw [hz] at h; contradiction
    | some z => rw [hz] at h; injection h with he; subst s; have h := ih hz; dsimp [gather,gatherThen]; split <;> exact h
private theorem gatherResult {r v} (rt : r ≤ t) (alive : a.alive r v) : outputAt G id lab (gatherThen t fin) a r v =
    if r=t then some (fin (id v) (Kset G id lab a t v)) else none := by
  classical
  obtain ⟨s,hs⟩ := (M8.live_cfg G id lab (gather t) a r v).mpr alive
  change gatherCfg G id lab a t r v = some s at hs
  unfold outputAt; rw [gatherAgree,hs]; change (if s.round=t then some (fin s.me s.K) else none) = _
  rw [M8.clock G id lab a t rt hs,myID G id lab a t hs]; by_cases h : r=t; subst r; simp [Kset,hs]; simp [h]
end
section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (a : Adversary V) (t : ℕ) (inj : Function.Injective id)
include inj in
private theorem singletonFlood {r v x} (rt : r≤t) : holdsStar G id lab a t r v x ↔ informed G id {x} a r v := by
  classical
  induction r generalizing v with
  | zero => rw [M8.zeroStar G id lab a t inj]; by_cases he : a.crashTime v = some 0
            · simp [informed,config,he,Adversary.alive]
            · have al : a.alive 0 v := by intro s hs; cases s <;> simp_all
              simp [informed,config,flood,he,al,eq_comm]
  | succ r ih =>
    change M8.has G id lab a t (r+1) v (starOf G id lab x) ↔ _
    rw [M8.hasStep G id lab a t inj (by omega),M9.floodStep G id {x} a inj]; have eq (w : V) : M8.has G id lab a t r w (starOf G id lab x) ↔ informed G id {x} a r w := ih (by omega)
    simp only [eq,M8.edgeOK,and_assoc]
include inj in
private theorem starsFromQ {v} (al : a.alive t v) : Kset G id lab a t v = starOf G id lab '' Qset G id lab a t v := by
  classical
  obtain ⟨s,hs⟩ := (M8.live_cfg G id lab (gather t) a t v).mpr al; change gatherCfg G id lab a t t v = some s at hs
  have eq (σ) : M8.has G id lab a t t v σ ↔ σ ∈ s.K := by unfold M8.has M8.cfg; rw [hs]; constructor; rintro ⟨z,e,h⟩; obtain rfl := Option.some.inj e; exact h; intro h; exact ⟨_,rfl,h⟩
  simp only [Kset,hs]; ext σ; constructor
  · intro h; obtain ⟨x,rfl⟩ := M8.genuine G id lab a t inj le_rfl ((eq _).mpr h); exact ⟨x,(eq _).mpr h,rfl⟩
  · rintro ⟨_,h,rfl⟩; exact (eq _).mp h
end

theorem checked {V L : Type} [Fintype V] (n cID R : ℕ) (hR : 1 ≤ R)
    (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (hG : StandingGraph n cID id) :
    SolvesCNWithin G id lab (alg4 n R) R (n - 1) (fun _ => True) := by
  classical
  intro a _; let t := n-1
  let Q := Qset G id lab a t
  let J v := reconstruct (Kset G id lab a t v)
  let S v := (J v).ballSet (id v) R
  let H v := (J v).induce (S v)
  let B v := Q v ∩ id ⁻¹' S v
  have live {v} (hv : v ∈ a.survivors) := M9.survivesLive a hv
  have full {v} (hv : v ∈ a.survivors) : Represents id lab (J v) (induced G (Q v)) := M8.decode G id lab a t hG.2.1 v (live hv t)
  have cut {v} (hv : v ∈ a.survivors) : Represents id lab (H v) (induced G (B v)) := repCut G id lab _ _ hG.2.1 (full hv) _
  have own {v} (hv : v ∈ a.survivors) : v ∈ Q v := M8.owns G id lab a t hG.2.1 le_rfl (live hv t)
  have node {v} (hv : v ∈ a.survivors) : id v ∈ (J v).nodes := (full hv).1 ▸ ⟨_,own hv,rfl⟩
  have agree {u v} (hu : u ∈ a.survivors) (hv : v ∈ a.survivors) (e : G.Adj u v) : Q u = Q v := by
    ext x; change holdsStar _ _ _ _ _ _ _ _ ↔ holdsStar _ _ _ _ _ _ _ _
    rw [singletonFlood G id lab a t hG.2.1 le_rfl,singletonFlood G id lab a t hG.2.1 le_rfl]
    have plen : ∀ z ∈ ({x} : Set V), ∀ b (p : G.Walk z b), p.IsPath → p.length ≤ t := by intro z _ b p path; dsimp [t]; have := path.length_lt; have := hG.1; omega
    have reach : ReachIn G a.survivors u v := ⟨e.toWalk,by simpa using And.intro hu hv⟩
    rcases (M9.checked n cID G id hG {x} a t plen).2.1 u hu v hv reach with h|h
    · exact iff_of_true h.1 h.2
    · exact iff_of_false (h t).1 (h t).2
  have jeq {u v} (hu : u ∈ a.survivors) (hv : v ∈ a.survivors) (e : G.Adj u v) : J u = J v := by
    unfold J; rw [starsFromQ G id lab a t hG.2.1 (live hu t),starsFromQ G id lab a t hG.2.1 (live hv t)]; rw [show Qset G id lab a t u = Qset G id lab a t v from agree hu hv e]
  have rad {v} (hv : v ∈ a.survivors) : B v ⊆ gBall G v R := by
    rintro z ⟨_,hz⟩; change id z ∈ (J v).ballSet _ _ at hz; rw [ballModel G id lab _ _ hG.2.1 (full hv)] at hz
    obtain ⟨y,⟨w,le,_⟩,eq⟩ := hz; have ez := hG.2.1 eq; subst y; exact (G.edist_le w).trans (by exact_mod_cast le)
  have edged {u v} (hu : u ∈ a.survivors) (hv : v ∈ a.survivors) (e : G.Adj u v) : s(id u,id v) ∈ (J u).edges :=
    (codedEdge G id lab _ _ hG.2.1 (full hu)).mpr ⟨own hu,(agree hu hv e).symm ▸ own hv,e⟩
  have kept {u v} (hu : u ∈ a.survivors) (hv : v ∈ a.survivors) (e : G.Adj u v) : s(id u,id v) ∈ (H u).edges := by
    have ed := edged hu hv e; have nv : id v ∈ (J u).nodes := jeq hu hv e ▸ node hv
    have near : id v ∈ (J u).ballSet (id u) 1 := Or.inr ⟨nv,id u,⟨rfl,node hu⟩,ed⟩
    exact ⟨ed,by simpa using And.intro (selfBall _ (node hu) R) (ballMono _ _ hR near)⟩
  refine ⟨fun v => some (H v),?_,?_,?_,?_,?_⟩
  · intro v hv; refine ⟨t,le_rfl,?_,?_⟩
    · exact (gatherResult G id lab a t _ le_rfl (live hv t)).trans (if_pos rfl)
    · intro s st; exact (gatherResult G id lab a t _ st.le (live hv s)).trans (if_neg st.ne)
  · intro v hv; exact ⟨_,rfl,_,cut hv,⟨own hv,selfBall _ (node hv) _⟩,rad hv⟩
  · intro u hu v hv e A B ha hb; cases Option.some.inj ha; cases Option.some.inj hb; exact ⟨kept hu hv e,by rw [Sym2.eq_swap]; exact kept hv hu e.symm⟩
  · intro u hu v hv e A B ha hb; cases Option.some.inj ha; cases Option.some.inj hb; dsimp only [H,S]; rw [← jeq hu hv e]; exact compareTrim _ hR (node hu) (jeq hu hv e ▸ node hv) (edged hu hv e)
  · intro free v; have surv (z : V) : z ∈ a.survivors := free z; refine ⟨_,rfl,?_⟩
    suffices eq : B v = gBall G v R by rw [← eq]; exact cut (surv v)
    have allQ := (M8.checked n cID G id lab hG t a).2.2.2 free v
    have reachableQ {z} (reach : G.Reachable v z) : z ∈ Q v := by
      change z ∈ Qset _ _ _ _ _ _; rw [allQ]; obtain ⟨w,path⟩ := reach.exists_isPath
      apply (G.edist_le w).trans; exact_mod_cast (show w.length ≤ t by dsimp [t]; have := path.length_lt; have := hG.1; omega)
    refine Set.Subset.antisymm (rad (surv v)) ?_; intro z hz; change G.edist v z ≤ (R:ℕ∞) at hz
    obtain ⟨w,eq⟩ := SimpleGraph.exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by simp) hz)
    refine ⟨reachableQ ⟨w⟩,?_⟩; change id z ∈ (J v).ballSet (id v) R; rw [ballModel G id lab _ _ hG.2.1 (full (surv v))]
    exact ⟨z,⟨w,by rw [← eq] at hz; exact_mod_cast hz,fun b hb => reachableQ ⟨w.takeUntil b hb⟩⟩,rfl⟩


end M11
namespace M15
namespace M13
namespace M9
section
variable {V L O : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (P : NodeProgram L O) (a : Adversary V)
private theorem live_cfg (t : ℕ) (v : V) : (∃ s, config G id lab P a t v = some s) ↔ a.alive t v := by
  classical
  induction t with
  | zero => by_cases h : a.crashTime v = some 0
            · simp [config,h,Adversary.alive]
            · simp [config,h,Adversary.alive]; intro s hs; cases s <;> simp_all
  | succ t ih =>
    have step : a.alive (t+1) v ↔ a.crashTime v ≠ some (t+1) ∧ a.alive t v := by
      unfold Adversary.alive; constructor
      · intro h; exact ⟨fun e => (Nat.lt_irrefl _ (h _ e)),fun s hs => Nat.lt_trans (Nat.lt_succ_self _) (h _ hs)⟩
      · rintro ⟨ne,h⟩ s e; have := h s e; by_contra! hh; exact ne (by convert e using 2 <;> omega)
    rw [step,← ih]; by_cases h : a.crashTime v = some (t+1) <;> simp [config,h]
end

section
variable {W : Type} (H : SimpleGraph W) (id : W → ℕ) (X : Set W) (adv : Adversary W)
private theorem aliveEarlier {i j} {w : W} (h : adv.alive j w) (ij : i ≤ j) : adv.alive i w := fun s e => lt_of_le_of_lt ij (h s e)
private theorem knowsLive {r w} (h : informed H id X adv r w) : adv.alive r w := (live_cfg H id _ flood adv r w).mp ⟨true,h⟩
private theorem survivesLive {w : W} (hw : w ∈ adv.survivors) (r) : adv.alive r w := by intro s e; change adv.crashTime w = none at hw; simp [hw] at e
private theorem startKnow {w} (h : informed H id X adv 0 w) : w ∈ X := by
  classical
  by_contra no; by_cases e : adv.crashTime w = some 0 <;> simp [informed,config,flood,no,e] at h
private theorem floodStep (inj : Function.Injective id) (r : ℕ) (v : W) :
    informed H id X adv (r+1) v ↔ adv.alive (r+1) v ∧ (informed H id X adv r v ∨
      ∃ u, H.Adj u v ∧ (adv.crashTime u = some (r+1) → adv.delivered u v) ∧ informed H id X adv r u) := by
  classical
  let c := config H id (fun w => decide (w ∈ X)) flood adv r
  have msg (u) : msgFrom H id flood adv c (r+1) u v = some true ↔ H.Adj u v ∧ (adv.crashTime u = some (r+1) → adv.delivered u v) ∧ informed H id X adv r u := by
    unfold msgFrom; by_cases e : H.Adj u v ∧ (adv.crashTime u = some (r+1) → adv.delivered u v)
    · simp [e,e.1,e.2,flood,c,informed]
    · simp [e]; tauto
  have messages : (∃ i, inbox H id flood adv c (r+1) v i = some true) ↔ ∃ u, H.Adj u v ∧ (adv.crashTime u = some (r+1) → adv.delivered u v) ∧ informed H id X adv r u := by
    unfold inbox; constructor
    · rintro ⟨i,hi⟩; split at hi
      next h => exact ⟨h.choose,(msg _).mp hi⟩
      next => contradiction
    · rintro ⟨u,hu⟩; refine ⟨id u,?_⟩; split
      next h => rw [inj h.choose_spec]; exact (msg _).mpr hu
      next h => exact (h ⟨u,rfl⟩).elim
  by_cases alive : adv.alive (r+1) v
  · have ne : adv.crashTime v ≠ some (r+1) := fun e => Nat.lt_irrefl _ (alive _ e)
    obtain ⟨s,hs⟩ := (live_cfg H id _ flood adv r v).mpr (aliveEarlier adv alive (Nat.le_succ _))
    change c v = some s at hs
    change (if adv.crashTime v = some (r+1) then none else (c v).map (fun s => flood.update s (inbox H id flood adv c (r+1) v))) = some true ↔ _
    simp only [ne,if_false,hs,Option.map_some,Option.some.injEq,alive,true_and,← messages]; change _ ↔ c v = some true ∨ _; rw [hs]; cases s <;> simp [flood]
  · exact ⟨fun h => (alive (knowsLive H id X adv h)).elim,fun h => (alive h.1).elim⟩
end

theorem checked {W : Type} [Fintype W] (n cID : ℕ) (H : SimpleGraph W)
    (id : W → ℕ) (hG : StandingGraph n cID id) (X : Set W) (adv : Adversary W) (Lb : ℕ)
    (hL : ∀ a ∈ X, ∀ b (p : H.Walk a b), p.IsPath → p.length ≤ Lb) :
    (∀ w r, Lb ≤ r → informed H id X adv r w → informed H id X adv Lb w) ∧
    (∀ u ∈ adv.survivors, ∀ w ∈ adv.survivors, ReachIn H adv.survivors u w →
      (informed H id X adv Lb u ∧ informed H id X adv Lb w) ∨
      (∀ r, ¬ informed H id X adv r u ∧ ¬ informed H id X adv r w)) ∧
    (Nonempty W → ∀ u ∈ adv.survivors, ∀ w ∈ adv.survivors, ReachIn H adv.survivors u w →
      (informed H id X adv (Fintype.card W - 1) u ↔
        informed H id X adv (Fintype.card W - 1) w)) := by
  classical
  let F := informed H id X adv
  have step := floodStep H id X adv hG.2.1
  have keep {t k v} (h : F t v) (tk : t ≤ k) (alive : adv.alive k v) : F k v := by
    induction k,tk using Nat.le_induction with
    | base => exact h
    | succ k _ ih => exact (step k v).mpr ⟨alive,Or.inl (ih (aliveEarlier adv alive (Nat.le_succ _)))⟩
  have send {t u v} (hu : F t u) (uv : H.Adj u v) (au : adv.alive (t+1) u) (av : adv.alive (t+1) v) : F (t+1) v :=
    (step t v).mpr ⟨av, Or.inr ⟨u,uv,fun e => (Nat.lt_irrefl _ (au _ e)).elim,hu⟩⟩
  let First t v := F t v ∧ ∀ j < t, ¬F j v
  have trail {t v} (h : First t v) : ∃ x ∈ X, ∃ p : H.Walk x v, p.IsPath ∧ p.length = t ∧ ∀ u ∈ p.support, ∃ j ≤ t, F j u := by
    induction t generalizing v with
    | zero => exact ⟨v,startKnow H id X adv h.1,.nil,by simp, rfl,by simpa using h.1⟩
    | succ t ih =>
      obtain ⟨av,hstep⟩ := (step t v).mp h.1
      obtain ⟨u,uv,_,hu⟩ := hstep.resolve_left (h.2 t (Nat.lt_succ_self _))
      have au := knowsLive H id X adv hu
      have firstU : First t u := ⟨hu,fun j jt hj => h.2 (j+1) (by omega) (send hj uv (aliveEarlier adv au jt) (aliveEarlier adv av (by omega)))⟩
      obtain ⟨x,hx,p,path,len,known⟩ := ih firstU
      have fresh : v ∉ p.support := by intro hv; obtain ⟨j,hj,hk⟩ := known v hv; exact h.2 j (by omega) hk
      refine ⟨x,hx,p.concat uv,path.concat fresh uv,by simp [len],?_⟩
      intro w hw; rw [SimpleGraph.Walk.support_concat,List.mem_append] at hw
      rcases hw with old|last
      · obtain ⟨j,hj,hk⟩ := known w old; exact ⟨j,by omega,hk⟩
      · have eq : w = v := by simpa using last
        exact ⟨_,le_rfl,eq.symm ▸ h.1⟩
  have cutoff (b : ℕ) (bound : ∀ x ∈ X, ∀ v (p : H.Walk x v), p.IsPath → p.length ≤ b) {v r} (br : b ≤ r) (h : F r v) : F b v := by
    have ex : ∃ j, F j v := ⟨r,h⟩
    have first : First (Nat.find ex) v := ⟨Nat.find_spec ex,fun j hj => Nat.find_min ex hj⟩
    obtain ⟨x,hx,p,path,len,_⟩ := trail first
    apply keep first.1 (len ▸ bound x hx v p path) (aliveEarlier adv (knowsLive H id X adv h) br)
  have spread {u v} (r : ℕ) (h : F r u) (p : H.Walk u v) (live : ∀ w ∈ p.support, w ∈ adv.survivors) : ∃ k, r ≤ k ∧ F k v := by
    induction p generalizing r with
    | nil => exact ⟨r,le_rfl,h⟩
    | @cons u y v uy p ih =>
      have rest : ∀ w ∈ p.support, w ∈ adv.survivors := fun w hw => live w (by simp [hw])
      have hy := send h uy (survivesLive adv (live u (by simp)) _) (survivesLive adv (rest y p.start_mem_support) _)
      obtain ⟨k,hk,kh⟩ := ih (r+1) hy rest; exact ⟨k,by omega,kh⟩
  have transfer (b : ℕ) (bound : ∀ x ∈ X, ∀ v (p : H.Walk x v), p.IsPath → p.length ≤ b) {u v} (reach : ReachIn H adv.survivors u v) {r} (h : F r u) : F b v := by
    obtain ⟨p,live⟩ := reach; obtain ⟨k,_,hk⟩ := spread r h p live
    rcases le_total b k with le|le
    · exact cutoff b bound le hk
    · exact keep hk le (survivesLive adv (live v p.end_mem_support) _)
  have back {u v} (h : ReachIn H adv.survivors u v) : ReachIn H adv.survivors v u := by
    obtain ⟨p,live⟩ := h; exact ⟨p.reverse,fun w hw => live w (by simpa using hw)⟩
  refine ⟨fun w r le h => cutoff Lb hL le h,?_,?_⟩
  · intro u hu w hw reach; by_cases h : ∃ r, F r u
    · obtain ⟨r,h⟩ := h; have fw := transfer Lb hL reach h; exact Or.inl ⟨transfer Lb hL (back reach) fw,fw⟩
    · exact Or.inr (fun r => ⟨fun hr => h ⟨r,hr⟩,fun hr => h ⟨_,transfer Lb hL (back reach) hr⟩⟩)
  · intro _ u hu w hw reach
    have cb : ∀ x ∈ X, ∀ v (p : H.Walk x v), p.IsPath → p.length ≤ Fintype.card W - 1 := by
      intro x _ v p path; have := path.length_lt; omega
    exact ⟨transfer _ cb reach,transfer _ cb (back reach)⟩

end M9
namespace M10
namespace M9
section
variable {V L O : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (P : NodeProgram L O) (a : Adversary V)
private theorem live_cfg (t : ℕ) (v : V) : (∃ s, config G id lab P a t v = some s) ↔ a.alive t v := by
  classical
  induction t with
  | zero => by_cases h : a.crashTime v = some 0
            · simp [config,h,Adversary.alive]
            · simp [config,h,Adversary.alive]; intro s hs; cases s <;> simp_all
  | succ t ih =>
    have step : a.alive (t+1) v ↔ a.crashTime v ≠ some (t+1) ∧ a.alive t v := by
      unfold Adversary.alive; constructor
      · intro h; exact ⟨fun e => (Nat.lt_irrefl _ (h _ e)),fun s hs => Nat.lt_trans (Nat.lt_succ_self _) (h _ hs)⟩
      · rintro ⟨ne,h⟩ s e; have := h s e; by_contra! hh; exact ne (by convert e using 2 <;> omega)
    rw [step,← ih]; by_cases h : a.crashTime v = some (t+1) <;> simp [config,h]
end

section
variable {W : Type} (H : SimpleGraph W) (id : W → ℕ) (X : Set W) (adv : Adversary W)
private theorem aliveEarlier {i j} {w : W} (h : adv.alive j w) (ij : i ≤ j) : adv.alive i w := fun s e => lt_of_le_of_lt ij (h s e)
private theorem knowsLive {r w} (h : informed H id X adv r w) : adv.alive r w := (live_cfg H id _ flood adv r w).mp ⟨true,h⟩
private theorem survivesLive {w : W} (hw : w ∈ adv.survivors) (r) : adv.alive r w := by intro s e; change adv.crashTime w = none at hw; simp [hw] at e
private theorem startKnow {w} (h : informed H id X adv 0 w) : w ∈ X := by
  classical
  by_contra no; by_cases e : adv.crashTime w = some 0 <;> simp [informed,config,flood,no,e] at h
private theorem floodStep (inj : Function.Injective id) (r : ℕ) (v : W) :
    informed H id X adv (r+1) v ↔ adv.alive (r+1) v ∧ (informed H id X adv r v ∨
      ∃ u, H.Adj u v ∧ (adv.crashTime u = some (r+1) → adv.delivered u v) ∧ informed H id X adv r u) := by
  classical
  let c := config H id (fun w => decide (w ∈ X)) flood adv r
  have msg (u) : msgFrom H id flood adv c (r+1) u v = some true ↔ H.Adj u v ∧ (adv.crashTime u = some (r+1) → adv.delivered u v) ∧ informed H id X adv r u := by
    unfold msgFrom; by_cases e : H.Adj u v ∧ (adv.crashTime u = some (r+1) → adv.delivered u v)
    · simp [e,e.1,e.2,flood,c,informed]
    · simp [e]; tauto
  have messages : (∃ i, inbox H id flood adv c (r+1) v i = some true) ↔ ∃ u, H.Adj u v ∧ (adv.crashTime u = some (r+1) → adv.delivered u v) ∧ informed H id X adv r u := by
    unfold inbox; constructor
    · rintro ⟨i,hi⟩; split at hi
      next h => exact ⟨h.choose,(msg _).mp hi⟩
      next => contradiction
    · rintro ⟨u,hu⟩; refine ⟨id u,?_⟩; split
      next h => rw [inj h.choose_spec]; exact (msg _).mpr hu
      next h => exact (h ⟨u,rfl⟩).elim
  by_cases alive : adv.alive (r+1) v
  · have ne : adv.crashTime v ≠ some (r+1) := fun e => Nat.lt_irrefl _ (alive _ e)
    obtain ⟨s,hs⟩ := (live_cfg H id _ flood adv r v).mpr (aliveEarlier adv alive (Nat.le_succ _))
    change c v = some s at hs
    change (if adv.crashTime v = some (r+1) then none else (c v).map (fun s => flood.update s (inbox H id flood adv c (r+1) v))) = some true ↔ _
    simp only [ne,if_false,hs,Option.map_some,Option.some.injEq,alive,true_and,← messages]; change _ ↔ c v = some true ∨ _; rw [hs]; cases s <;> simp [flood]
  · exact ⟨fun h => (alive (knowsLive H id X adv h)).elim,fun h => (alive h.1).elim⟩
end

theorem checked {W : Type} [Fintype W] (n cID : ℕ) (H : SimpleGraph W)
    (id : W → ℕ) (hG : StandingGraph n cID id) (X : Set W) (adv : Adversary W) (Lb : ℕ)
    (hL : ∀ a ∈ X, ∀ b (p : H.Walk a b), p.IsPath → p.length ≤ Lb) :
    (∀ w r, Lb ≤ r → informed H id X adv r w → informed H id X adv Lb w) ∧
    (∀ u ∈ adv.survivors, ∀ w ∈ adv.survivors, ReachIn H adv.survivors u w →
      (informed H id X adv Lb u ∧ informed H id X adv Lb w) ∨
      (∀ r, ¬ informed H id X adv r u ∧ ¬ informed H id X adv r w)) ∧
    (Nonempty W → ∀ u ∈ adv.survivors, ∀ w ∈ adv.survivors, ReachIn H adv.survivors u w →
      (informed H id X adv (Fintype.card W - 1) u ↔
        informed H id X adv (Fintype.card W - 1) w)) := by
  classical
  let F := informed H id X adv
  have step := floodStep H id X adv hG.2.1
  have keep {t k v} (h : F t v) (tk : t ≤ k) (alive : adv.alive k v) : F k v := by
    induction k,tk using Nat.le_induction with
    | base => exact h
    | succ k _ ih => exact (step k v).mpr ⟨alive,Or.inl (ih (aliveEarlier adv alive (Nat.le_succ _)))⟩
  have send {t u v} (hu : F t u) (uv : H.Adj u v) (au : adv.alive (t+1) u) (av : adv.alive (t+1) v) : F (t+1) v :=
    (step t v).mpr ⟨av, Or.inr ⟨u,uv,fun e => (Nat.lt_irrefl _ (au _ e)).elim,hu⟩⟩
  let First t v := F t v ∧ ∀ j < t, ¬F j v
  have trail {t v} (h : First t v) : ∃ x ∈ X, ∃ p : H.Walk x v, p.IsPath ∧ p.length = t ∧ ∀ u ∈ p.support, ∃ j ≤ t, F j u := by
    induction t generalizing v with
    | zero => exact ⟨v,startKnow H id X adv h.1,.nil,by simp, rfl,by simpa using h.1⟩
    | succ t ih =>
      obtain ⟨av,hstep⟩ := (step t v).mp h.1
      obtain ⟨u,uv,_,hu⟩ := hstep.resolve_left (h.2 t (Nat.lt_succ_self _))
      have au := knowsLive H id X adv hu
      have firstU : First t u := ⟨hu,fun j jt hj => h.2 (j+1) (by omega) (send hj uv (aliveEarlier adv au jt) (aliveEarlier adv av (by omega)))⟩
      obtain ⟨x,hx,p,path,len,known⟩ := ih firstU
      have fresh : v ∉ p.support := by intro hv; obtain ⟨j,hj,hk⟩ := known v hv; exact h.2 j (by omega) hk
      refine ⟨x,hx,p.concat uv,path.concat fresh uv,by simp [len],?_⟩
      intro w hw; rw [SimpleGraph.Walk.support_concat,List.mem_append] at hw
      rcases hw with old|last
      · obtain ⟨j,hj,hk⟩ := known w old; exact ⟨j,by omega,hk⟩
      · have eq : w = v := by simpa using last
        exact ⟨_,le_rfl,eq.symm ▸ h.1⟩
  have cutoff (b : ℕ) (bound : ∀ x ∈ X, ∀ v (p : H.Walk x v), p.IsPath → p.length ≤ b) {v r} (br : b ≤ r) (h : F r v) : F b v := by
    have ex : ∃ j, F j v := ⟨r,h⟩
    have first : First (Nat.find ex) v := ⟨Nat.find_spec ex,fun j hj => Nat.find_min ex hj⟩
    obtain ⟨x,hx,p,path,len,_⟩ := trail first
    apply keep first.1 (len ▸ bound x hx v p path) (aliveEarlier adv (knowsLive H id X adv h) br)
  have spread {u v} (r : ℕ) (h : F r u) (p : H.Walk u v) (live : ∀ w ∈ p.support, w ∈ adv.survivors) : ∃ k, r ≤ k ∧ F k v := by
    induction p generalizing r with
    | nil => exact ⟨r,le_rfl,h⟩
    | @cons u y v uy p ih =>
      have rest : ∀ w ∈ p.support, w ∈ adv.survivors := fun w hw => live w (by simp [hw])
      have hy := send h uy (survivesLive adv (live u (by simp)) _) (survivesLive adv (rest y p.start_mem_support) _)
      obtain ⟨k,hk,kh⟩ := ih (r+1) hy rest; exact ⟨k,by omega,kh⟩
  have transfer (b : ℕ) (bound : ∀ x ∈ X, ∀ v (p : H.Walk x v), p.IsPath → p.length ≤ b) {u v} (reach : ReachIn H adv.survivors u v) {r} (h : F r u) : F b v := by
    obtain ⟨p,live⟩ := reach; obtain ⟨k,_,hk⟩ := spread r h p live
    rcases le_total b k with le|le
    · exact cutoff b bound le hk
    · exact keep hk le (survivesLive adv (live v p.end_mem_support) _)
  have back {u v} (h : ReachIn H adv.survivors u v) : ReachIn H adv.survivors v u := by
    obtain ⟨p,live⟩ := h; exact ⟨p.reverse,fun w hw => live w (by simpa using hw)⟩
  refine ⟨fun w r le h => cutoff Lb hL le h,?_,?_⟩
  · intro u hu w hw reach; by_cases h : ∃ r, F r u
    · obtain ⟨r,h⟩ := h; have fw := transfer Lb hL reach h; exact Or.inl ⟨transfer Lb hL (back reach) fw,fw⟩
    · exact Or.inr (fun r => ⟨fun hr => h ⟨r,hr⟩,fun hr => h ⟨_,transfer Lb hL (back reach) hr⟩⟩)
  · intro _ u hu w hw reach
    have cb : ∀ x ∈ X, ∀ v (p : H.Walk x v), p.IsPath → p.length ≤ Fintype.card W - 1 := by
      intro x _ v p path; have := path.length_lt; omega
    exact ⟨transfer _ cb reach,transfer _ cb (back reach)⟩

end M9
private theorem closeWalk {V : Type} (G : SimpleGraph V) {x y : V} {k : ℕ} (h : y ∈ gBall G x k) : ∃ w : G.Walk x y, w.length ≤ k := by
  change G.edist x y ≤ (k:ℕ∞) at h; obtain ⟨w,eq⟩ := SimpleGraph.exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by simp) h); exact ⟨w,by rw [← eq] at h; exact_mod_cast h⟩

section
variable {W : Type} (G : SimpleGraph W) (id : W → ℕ) (X : Set W) (a : Adversary W) (inj : Function.Injective id)
private def firstF (r : ℕ) (v : W) := informed G id X a r v ∧ ∀ i<r, ¬informed G id X a i v
include inj in
private theorem firstSeq {r v} (h : firstF G id X a r v) : ∃ p : ℕ → W, ∀ i≤r, firstF G id X a i (p i) ∧ G.Reachable (p i) v := by
  induction r generalizing v with
  | zero => refine ⟨fun _ => v,fun i hi => ?_⟩; obtain rfl : i=0 := by omega
            exact ⟨h,.refl v⟩
  | succ r ih =>
    obtain ⟨av,old⟩ := (M9.floodStep G id X a inj r v).mp h.1
    obtain ⟨u,uv,_,hu⟩ := old.resolve_left (h.2 r (Nat.lt_succ_self _)); have au := M9.knowsLive G id X a hu
    have fu : firstF G id X a r u := ⟨hu,fun i ir hi => h.2 (i+1) (by omega) ((M9.floodStep G id X a inj i v).mpr ⟨M9.aliveEarlier a av (by omega),Or.inr ⟨u,uv,fun e => (Nat.lt_irrefl _ ((M9.aliveEarlier a au ir) _ e)).elim,hi⟩⟩)⟩
    obtain ⟨p,all⟩ := ih fu; refine ⟨fun i => if i≤r then p i else v,fun i hi => ?_⟩
    by_cases small : i≤r
    · simp only [small,if_true]; exact ⟨(all i small).1,(all i small).2.trans uv.reachable⟩
    · obtain rfl : i=r+1 := by omega
      simp only [small,if_false]; exact ⟨h,.refl _⟩
include inj in
private theorem walkSend {i u v} (h : informed G id X a i u) (p : G.Walk u v) (surv : ∀ z ∈ p.support, z ∈ a.survivors) : informed G id X a (i+p.length) v := by
  induction p generalizing i with
  | nil => exact h
  | @cons u z v e p ih =>
    have au := M9.survivesLive a (surv u (by simp)) (i+1); have az := M9.survivesLive a (surv z (by simp [p.start_mem_support])) (i+1)
    have step := (M9.floodStep G id X a inj i z).mpr ⟨az,Or.inr ⟨u,e,fun he => (Nat.lt_irrefl _ (au _ he)).elim,h⟩⟩
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih step (fun w hw => surv w (by simp [hw]))
end
private theorem prefixToBorder {W : Type} (G : SimpleGraph W) (S : Set W) {v z} (p : G.Walk z v) (hz : z ∈ S) :
    ∃ b, (b=v ∨ ∃ w ∉ S,G.Adj w b) ∧ ∃ q : G.Walk z b, q.length ≤ p.length ∧ ∀ w ∈ q.support, w ∈ S := by
  classical
  induction p with
  | nil => exact ⟨_,Or.inl rfl,.nil,le_rfl,by simpa using hz⟩
  | @cons u w v e p ih =>
    by_cases hw : w ∈ S
    · obtain ⟨b,hub,q,len,good⟩ := ih hw
      exact ⟨b,hub,.cons e q,by simpa using len,by simpa using And.intro hz good⟩
    · exact ⟨u,Or.inr ⟨w,hw,e.symm⟩,.nil,by simp,by simpa using hz⟩
private theorem countTimes {W : Type} [Fintype W] (r D : ℕ) (B : Finset W) (p : Fin (r+1) → W) (mem : ∀ i,p i ∈ B)
    (spread : ∀ i j, p i = p j → j.val ≤ i.val + 2*D) : r+1 ≤ B.card*(2*D+1) := by
  classical
  let code (i : Fin (r+1)) : B × Fin (2*D+1) := (⟨p i,mem i⟩,⟨i.val%(2*D+1),Nat.mod_lt _ (by omega)⟩)
  have inj : Function.Injective code := by
    intro i j h; have same : p i=p j := congrArg (fun q : B × Fin (2*D+1) => q.1.val) h
    have mod : Nat.ModEq (2*D+1) i.val j.val := congrArg (fun q : B × Fin (2*D+1) => q.2.val) h
    have h1 := spread i j same; have h2 := spread j i same.symm; apply Fin.ext; apply mod.eq_of_abs_lt; rw [abs_lt]; constructor <;> omega
  simpa using Fintype.card_le_of_injective code inj

theorem checked : ∃ C : ℕ, ∀ {W : Type} [Fintype W] (n cID : ℕ)
    (H : SimpleGraph W) (id : W → ℕ), StandingGraph n cID id →
    ∀ (X : Set W) (Δ D f : ℕ), 2 ≤ Δ → 1 ≤ D → 1 ≤ f → MaxDegLe H Δ →
    (∀ u w, H.Reachable u w → w ∈ gBall H u D) →
    ∀ adv : Adversary W, adv.crashCount ≤ f →
      (∀ v ∈ adv.survivors, v ∉ X → (∃ r, informed H id X adv r v) →
        informed H id X adv (C * D * Δ * f) v) ∧
      (∀ u ∈ adv.survivors, ∀ w ∈ adv.survivors, ReachIn H adv.survivors u w →
        (informed H id X adv (C * D * Δ * f) u ∧ informed H id X adv (C * D * Δ * f) w) ∨
        (∀ r, ¬ informed H id X adv r u ∧ ¬ informed H id X adv r w)) := by
  classical
  refine ⟨9,?_⟩; intro W _ n cID H id hg X Δ D f hd hD hf degree diam a faults
  let N := 9*D*Δ*f
  let S := a.survivors
  let F := (Sᶜ).toFinset
  let adj (u : W) := (H.neighborSet u).toFinset
  have fmem (u : W) : u ∈ F ↔ u ∉ S := by simp [F]
  have fsize : F.card ≤ f := by simpa [F,S,Adversary.survivors,Adversary.crashCount,Set.ncard_eq_toFinset_card'] using faults
  have deg (u : W) : (adj u).card ≤ Δ := by simpa [adj,Set.ncard_eq_toFinset_card'] using degree u
  have keep {i k v} (h : informed H id X a i v) (ik : i≤k) (hv : v ∈ S) : informed H id X a k v := by
    induction k,ik using Nat.le_induction with
    | base => exact h
    | succ k _ ih => exact (M9.floodStep H id X a hg.2.1 k v).mpr ⟨M9.survivesLive a hv _,Or.inl ih⟩
  have bound {v r} (fv : firstF H id X a r v) : r ≤ N := by
    obtain ⟨p,all⟩ := firstSeq H id X a hg.2.1 fv
    let B := insert v (F ∪ F.biUnion adj)
    have cardB : B.card ≤ 1+f+f*Δ := by
      have h1 := Finset.card_insert_le v (F ∪ F.biUnion adj); have h2 := Finset.card_union_le F (F.biUnion adj); have h3 := Finset.card_biUnion_le (s:=F) (t:=adj)
      have h4 := Finset.sum_le_sum (s:=F) (fun i _ => deg i); simp only [Finset.sum_const,nsmul_eq_mul] at h4
      have cap : (F.biUnion adj).card ≤ f*Δ := h3.trans (h4.trans (Nat.mul_le_mul_right Δ fsize))
      dsimp only [B]; omega
    let cluster (i : Fin (r+1)) (b : W) := (p i = b ∧ b ∉ S) ∨ ∃ q : H.Walk (p i) b, q.length ≤ D ∧ ∀ z ∈ q.support, z ∈ S
    have chooseB (i : Fin (r+1)) : ∃ b ∈ B, cluster i b := by
      by_cases live : p i ∈ S
      · obtain ⟨w,len⟩ := closeWalk H (diam _ _ (all i (by omega)).2)
        obtain ⟨b,good,q,le,inside⟩ := prefixToBorder H S w live
        refine ⟨b,?_,Or.inr ⟨q,le.trans len,inside⟩⟩
        rcases good with rfl|⟨z,hz,zb⟩; exact Finset.mem_insert_self ..; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z,(fmem _).mpr hz,by simpa [adj] using zb⟩))
      · exact ⟨p i,Finset.mem_insert_of_mem (Finset.mem_union_left _ ((fmem _).mpr live)),Or.inl ⟨rfl,live⟩⟩
    choose center hc hc' using chooseB
    have idx (i j : Fin (r+1)) (same : center i = center j) : j.val ≤ i.val+2*D := by
      have fi := (all i (by omega)).1; have fj := (all j (by omega)).1
      have ci := hc' i; have cj := hc' j; unfold cluster at ci cj; rw [same] at ci
      rcases ci with ⟨ei,dead⟩|⟨qi,li,livei⟩ <;> rcases cj with ⟨ej,dead'⟩|⟨qj,lj,livej⟩
      · by_contra! late; exact fj.2 i (by omega) (ei.trans ej.symm ▸ fi.1)
      · exact (dead (livej _ qj.end_mem_support)).elim
      · exact (dead' (livei _ qi.end_mem_support)).elim
      · have mid := walkSend H id X a hg.2.1 fi.1 qi livei; have got := walkSend H id X a hg.2.1 mid qj.reverse (fun z hz => livej z (by simpa using hz))
        by_contra! late; apply fj.2 _ _ got; simp; omega
    have counted := countTimes r D B center hc idx
    have one : 1 ≤ f*Δ := Nat.mul_pos hf (by omega); have f' : f ≤ f*Δ := by simpa using Nat.mul_le_mul_left f (show 1 ≤ Δ by omega)
    have cb : B.card ≤ 3*(f*Δ) := by omega
    have bound := Nat.mul_le_mul cb (show 2*D+1 ≤ 3*D by omega); dsimp [N]; nlinarith only [bound,counted]
  have deadline {v} (hv : v ∈ S) (h : ∃ r, informed H id X a r v) : informed H id X a N v := keep (Nat.find_spec h) (bound ⟨Nat.find_spec h,fun i hi => Nat.find_min h hi⟩) hv
  refine ⟨fun v hv _ h => deadline hv h,?_⟩; intro u hu v hv reach; obtain ⟨p,live⟩ := reach
  by_cases any : ∃ r, informed H id X a r u
  · obtain ⟨r,hit⟩ := any; exact Or.inl ⟨deadline hu ⟨_,hit⟩,deadline hv ⟨_,walkSend H id X a hg.2.1 hit p live⟩⟩
  · exact Or.inr fun r => ⟨fun h => any ⟨_,h⟩,fun h => any ⟨_,walkSend H id X a hg.2.1 h p.reverse (fun z hz => live z (by simpa using hz))⟩⟩


end M10
namespace M12
namespace M8
section
variable {V L O : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (P : NodeProgram L O) (a : Adversary V)
private theorem live_cfg (t : ℕ) (v : V) : (∃ s, config G id lab P a t v = some s) ↔ a.alive t v := by
  classical
  induction t with
  | zero => by_cases h : a.crashTime v = some 0
            · simp [config,h,Adversary.alive]
            · simp [config,h,Adversary.alive]; intro s hs; cases s <;> simp_all
  | succ t ih =>
    have step : a.alive (t+1) v ↔ a.crashTime v ≠ some (t+1) ∧ a.alive t v := by
      unfold Adversary.alive; constructor
      · intro h; exact ⟨fun e => (Nat.lt_irrefl _ (h _ e)),fun s hs => Nat.lt_trans (Nat.lt_succ_self _) (h _ hs)⟩
      · rintro ⟨ne,h⟩ s e; have := h s e; by_contra! hh; exact ne (by convert e using 2 <;> omega)
    rw [step,← ih]; by_cases h : a.crashTime v = some (t+1) <;> simp [config,h]
end

section
variable {W : Type} (H : SimpleGraph W) (id : W → ℕ) (X : Set W) (adv : Adversary W)
private theorem aliveEarlier {i j} {w : W} (h : adv.alive j w) (ij : i ≤ j) : adv.alive i w := fun s e => lt_of_le_of_lt ij (h s e)
end
section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (a : Adversary V) (t : ℕ)
private noncomputable abbrev cfg := gatherCfg G id lab a t
private def has (r : ℕ) (v : V) (σ : CrashLocal.ConsNbhd.Star L) := ∃ s, cfg G id lab a t r v = some s ∧ σ ∈ s.K
private theorem clock {r v s} (rt : r ≤ t) (h : cfg G id lab a t r v = some s) : s.round = r := by
  classical
  induction r generalizing s with
  | zero => unfold cfg gatherCfg config at h; split at h <;> simp_all [gather,gatherThen] <;> subst s <;> rfl
  | succ r ih =>
    change (if a.crashTime v = some (r+1) then none else (cfg G id lab a t r v).map _) = some s at h
    split at h
    · contradiction
    · cases hz : cfg G id lab a t r v with
      | none => rw [hz] at h; contradiction
      | some z => rw [hz] at h; injection h with h; subst s; have eq := ih (by omega) hz; simp [gather,gatherThen,eq,show r<t by omega]
private theorem initHas (v : V) (σ : CrashLocal.ConsNbhd.Star L) : has G id lab a t 0 v σ ↔ a.alive 0 v ∧ σ = starOf G id lab v := by
  classical
  unfold has cfg gatherCfg config; by_cases e : a.crashTime v = some 0
  · simp [e,Adversary.alive]
  · have live : a.alive 0 v := by intro s hs; cases s <;> simp_all
    simp [e,live,gather,gatherThen,starOf]
private def edgeOK (r : ℕ) (u v : V) := G.Adj u v ∧ (a.crashTime u = some r → a.delivered u v)
private theorem msgHas {r u v σ} (rt : r < t) :
    (∃ M : Set (CrashLocal.ConsNbhd.Star L), msgFrom G id (gather (L:=L) t) a (cfg G id lab a t r) (r+1) u v = some M ∧ σ ∈ M) ↔ edgeOK G a (r+1) u v ∧ has G id lab a t r u σ := by
  classical
  unfold msgFrom edgeOK has
  split
  next he =>
    cases hs : cfg G id lab a t r u with
    | none => simp [he.1,he.2,Option.map]
    | some s => simp [he.1,he.2,Option.map,gather,gatherThen,clock G id lab a t rt.le hs,rt]; exact fun _ => he.2
  next he => simp [he]
private theorem hasStep (inj : Function.Injective id) {r v σ} (rt : r<t) :
    has G id lab a t (r+1) v σ ↔ a.alive (r+1) v ∧ (has G id lab a t r v σ ∨ ∃ u, edgeOK G a (r+1) u v ∧ has G id lab a t r u σ) := by
  classical
  let c := cfg G id lab a t r
  have inb : (∃ (i : ℕ) (M : Set (CrashLocal.ConsNbhd.Star L)), inbox G id (gather t) a c (r+1) v i = some M ∧ σ ∈ M) ↔ ∃ u, edgeOK G a (r+1) u v ∧ has G id lab a t r u σ := by
    unfold inbox; constructor
    · rintro ⟨i,M,hi,hm⟩; split at hi
      next h => exact ⟨h.choose,(msgHas G id lab a t rt).mp ⟨M,hi,hm⟩⟩
      next => contradiction
    · rintro ⟨u,hu⟩; obtain ⟨M,hh,hm⟩ := (msgHas G id lab a t rt).mpr hu
      refine ⟨id u,M,?_,hm⟩; split
      next h => rwa [inj h.choose_spec]
      next h => exact (h ⟨_,rfl⟩).elim
  by_cases hv : a.alive (r+1) v
  · have ne : a.crashTime v ≠ some (r+1) := fun e => Nat.lt_irrefl _ (hv _ e)
    obtain ⟨s,hs⟩ := (live_cfg G id lab (gather t) a r v).mpr (aliveEarlier a hv (Nat.le_succ _)); change c v = some s at hs
    have current : has G id lab a t r v σ ↔ σ ∈ s.K := by unfold has; change (∃ z,c v = some z ∧ _) ↔ _; rw [hs]; exact ⟨fun ⟨_,e,h⟩ => Option.some.inj e ▸ h,fun h => ⟨_,rfl,h⟩⟩
    have nextCfg : cfg G id lab a t (r+1) v = some ((gather t).update s (inbox G id (gather t) a c (r+1) v)) := by change (if _ then none else (c v).map _) = _; simp [ne,hs]; rfl
    rw [← inb,current]; unfold has; simp [nextCfg,hv,gather,gatherThen,clock G id lab a t rt.le hs,rt]
  · exact ⟨fun ⟨s,hs,_⟩ => (hv ((live_cfg G id lab (gather t) a _ _).mp ⟨s,hs⟩)).elim,fun h => (hv h.1).elim⟩
end

section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (a : Adversary V) (t : ℕ) (inj : Function.Injective id)
include inj in
private theorem zeroStar {v x} : holdsStar G id lab a t 0 v x ↔ a.alive 0 v ∧ x=v := by
  change has _ _ _ _ _ _ _ _ ↔ _; rw [initHas]; constructor
  · rintro ⟨h,e⟩; exact ⟨h,inj (congrArg CrashLocal.ConsNbhd.Star.root e)⟩
  · rintro ⟨h,rfl⟩; exact ⟨h,rfl⟩
include inj in
private theorem keepStar {i k v x} (h : holdsStar G id lab a t i v x) (ik : i ≤ k) (kt : k ≤ t) (alive : a.alive k v) : holdsStar G id lab a t k v x := by
  induction k,ik using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact (hasStep G id lab a t inj (by omega)).mpr ⟨alive,Or.inl (ih (by omega) (aliveEarlier a alive (by omega)))⟩
include inj in
private theorem owns {k v} (kt : k ≤ t) (av : a.alive k v) : holdsStar G id lab a t k v v := keepStar G id lab a t inj ((zeroStar G id lab a t inj).mpr ⟨aliveEarlier a av (Nat.zero_le _),rfl⟩) (Nat.zero_le _) kt av
private theorem starLive {k v x} (h : holdsStar G id lab a t k v x) : a.alive k v := (live_cfg G id lab (gather t) a k v).mp ⟨_,h.choose_spec.1⟩
include inj in
private theorem deliverStar {k u v x} (kt : k<t) (e : edgeOK G a (k+1) u v) (hv : a.alive (k+1) v) (h : holdsStar G id lab a t k u x) : holdsStar G id lab a t (k+1) v x := (hasStep G id lab a t inj kt).mpr ⟨hv,Or.inr ⟨u,e,h⟩⟩
private theorem goodEdge {k u v} (e : G.Adj u v) (hu : a.alive k u) : edgeOK G a k u v := ⟨e,fun hh => (Nat.lt_irrefl _ (hu _ hh)).elim⟩
include inj in
private theorem chain {r v x} (rt : r ≤ t) (h : firstLearns G id lab a t r v x) :
    ∃ p : ℕ → V, p 0 = x ∧ p r = v ∧ (∀ i ≤ r, firstLearns G id lab a t i (p i) x) ∧
      (∀ i < r, G.Adj (p i) (p (i+1))) ∧ (∀ i, 1 ≤ i → i ≤ r → receivesStar G id lab a t i (p (i-1)) (p i) x) ∧
      ∀ i ≤ r, holdsStar G id lab a t r v (p i) := by
  induction r generalizing v with
  | zero =>
    obtain ⟨av,eq⟩ := (zeroStar G id lab a t inj).mp h.1; subst x
    refine ⟨fun _ => v,rfl,rfl,?_,by simp,by omega,?_⟩
    · intro i hi; obtain rfl : i=0 := by omega
      exact h
    · intro i _; exact h.1
  | succ r ih =>
    have lt : r<t := by omega
    obtain ⟨av,st⟩ := (hasStep G id lab a t inj lt).mp h.1
    obtain ⟨u,edge,hu⟩ := st.resolve_left (h.2 r (Nat.lt_succ_self _))
    have au := starLive G id lab a t hu
    have fu : firstLearns G id lab a t r u x := ⟨hu,fun j jr hj => h.2 (j+1) (by omega) (deliverStar G id lab a t inj (by omega) (goodEdge G a edge.1 (aliveEarlier a au jr)) (aliveEarlier a av (by omega)) hj)⟩
    obtain ⟨p,head,tail,first,adj,recs,known⟩ := ih lt.le fu
    let q i := if i ≤ r then p i else v
    have old i (hi : i≤r) : q i = p i := if_pos hi
    have last : q (r+1) = v := if_neg (by omega)
    have recV : receivesStar G id lab a t (r+1) u v x := ⟨edge.1,av,(msgHas G id lab a t lt).mpr ⟨edge,hu⟩⟩
    refine ⟨q,(old 0 (by omega)).trans head,last,?_,?_,?_,?_⟩
    · intro i hi; by_cases e : i≤r; rw [old i e]; exact first i e
      obtain rfl : i = r+1 := by omega
      rwa [last]
    · intro i hi; by_cases e : i<r; rw [old i e.le,old (i+1) e]; exact adj i e
      have eq : i=r := by omega
      subst i; rw [old r le_rfl,tail,last]; exact edge.1
    · intro i lo hi; by_cases e : i≤r; rw [old i e,old (i-1) (by omega)]; exact recs i lo e
      obtain rfl : i=r+1 := by omega
      simpa only [Nat.add_sub_cancel,last,old r le_rfl,tail] using recV
    · intro i hi; by_cases e : i≤r; rw [old i e]; exact deliverStar G id lab a t inj lt edge av (known i e)
      obtain rfl : i=r+1 := by omega
      rw [last]; exact owns G id lab a t inj rt av
end

section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (a : Adversary V) (t : ℕ) (inj : Function.Injective id)
include inj in
private theorem genuine {r v σ} (rt : r ≤ t) (h : has G id lab a t r v σ) : ∃ x, σ = starOf G id lab x := by
  induction r generalizing v with
  | zero => exact ⟨v,((initHas G id lab a t v σ).mp h).2⟩
  | succ r ih => rcases ((hasStep G id lab a t inj (by omega)).mp h).2 with old|⟨_,_,old⟩ <;> exact ih (by omega) old
include inj in
private theorem decode (v : V) (hv : a.alive t v) : Represents id lab (reconstruct (Kset G id lab a t v)) ((⊤ : G.Subgraph).induce (Qset G id lab a t v)) := by
  classical
  obtain ⟨s,hs⟩ := (live_cfg G id lab (gather t) a t v).mpr hv
  change gatherCfg G id lab a t t v = some s at hs
  let Q := Qset G id lab a t v
  have spec σ : has G id lab a t t v σ ↔ σ ∈ s.K := by
    unfold has cfg; rw [hs]; constructor
    · rintro ⟨z,e,h⟩; obtain rfl := Option.some.inj e; exact h
    · intro h; exact ⟨_,rfl,h⟩
  have image : s.K = starOf G id lab '' Q := by
    ext σ; constructor
    · intro h; obtain ⟨x,rfl⟩ := genuine G id lab a t inj le_rfl ((spec _).mpr h); exact ⟨x,(spec _).mpr h,rfl⟩
    · rintro ⟨x,h,rfl⟩; exact (spec _).mp h
  have keq : Kset G id lab a t v = starOf G id lab '' Q := by simpa [Kset,hs] using image
  rw [keq]; change Represents id lab (reconstruct (starOf G id lab '' Q)) ((⊤ : G.Subgraph).induce Q)
  refine ⟨?_,?_,?_⟩
  · ext j; constructor
    · rintro ⟨_,⟨u,hu,rfl⟩,e⟩; exact ⟨u,hu,e⟩
    · rintro ⟨u,hu,rfl⟩; exact ⟨_,⟨u,hu,rfl⟩,rfl⟩
  · ext e; constructor
    · rintro ⟨_,⟨u,hu,rfl⟩,_,⟨w,hw,rfl⟩,⟨j,hj,he⟩,rfl⟩
      have ej : j=w := inj he
      subst j
      exact ⟨s(u,w),⟨hu,hw,hj⟩,rfl⟩
    · rintro ⟨e,he,rfl⟩; induction e using Sym2.inductionOn with
      | _ u w => exact ⟨_,⟨u,he.1,rfl⟩,_,⟨w,he.2.1,rfl⟩,⟨w,he.2.2,rfl⟩,rfl⟩
  · intro u hu; unfold reconstruct; dsimp only; split
    next h =>
      obtain ⟨w,hw,eq⟩ := h.choose_spec.1
      have same : w=u := inj ((congrArg CrashLocal.ConsNbhd.Star.root eq).trans h.choose_spec.2)
      rw [← eq,same]; rfl
    next h => exact (h ⟨_,⟨u,hu,rfl⟩,rfl⟩).elim
end

private theorem pathWalk {V : Type} (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) (e : ∀ j<n, G.Adj (p j) (p (j+1))) :
    ∃ walk : G.Walk (p n) (p 0), walk.length = n ∧ ∀ z ∈ walk.support, ∃ i ≤ n, p i=z := by
  induction n with
  | zero => exact ⟨.nil,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨w,len,mem⟩ := ih (fun j hj => e j (by omega)); refine ⟨.cons (e n (by omega)).symm w,by simp [len],?_⟩
    intro z hz; rcases List.mem_cons.mp hz with eq|old
    · exact ⟨_,le_rfl,eq.symm⟩
    · obtain ⟨i,hi,rfl⟩ := mem z old; exact ⟨_,by omega,rfl⟩


theorem checked {V L : Type} [Fintype V] (n cID : ℕ) (G : SimpleGraph V)
    (id : V → ℕ) (lab : V → L) (hG : StandingGraph n cID id) (t : ℕ) (adv : Adversary V) :
    (∀ v, adv.alive t v →
      (ballIn G {w | adv.alive t w} v t ⊆ Qset G id lab adv t v ∧
        Qset G id lab adv t v ⊆ gBall G v t) ∧
      (∀ x r, r ≤ t → firstLearns G id lab adv t r v x →
        ∃ p : ℕ → V, p 0 = x ∧ p r = v ∧ Set.InjOn p (Set.Iic r) ∧
          (∀ i < r, G.Adj (p i) (p (i + 1))) ∧
          (∀ i, 1 ≤ i → i ≤ r → firstLearns G id lab adv t i (p i) x ∧
            receivesStar G id lab adv t i (p (i - 1)) (p i) x) ∧
          (∀ i ≤ r, p i ∈ Qset G id lab adv t v)) ∧
      (∀ x ∈ Qset G id lab adv t v, x ∈ ballIn G (Qset G id lab adv t v) v t)) ∧
    (∀ v x r, r ≤ t → firstLearns G id lab adv t r v x →
      ∃ p : ℕ → V, p 0 = x ∧ p r = v ∧ Set.InjOn p (Set.Iic r) ∧
        (∀ i < r, G.Adj (p i) (p (i + 1))) ∧
        (∀ i, 1 ≤ i → i ≤ r → firstLearns G id lab adv t i (p i) x ∧
          receivesStar G id lab adv t i (p (i - 1)) (p i) x)) ∧
    (∀ v, adv.alive t v →
      Represents id lab (reconstruct (Kset G id lab adv t v))
        ((⊤ : G.Subgraph).induce (Qset G id lab adv t v))) ∧
    ((∀ v, adv.crashTime v = none) → ∀ v, Qset G id lab adv t v = gBall G v t) := by
  classical
  have inj := hG.2.1
  let Q := Qset G id lab adv t
  have overlap {v x} (h : x ∈ ballIn G {w | adv.alive t w} v t) : x ∈ Q v := by
    obtain ⟨p,pt,live⟩ := h
    have go {v x} (w : G.Walk v x) (wt : w.length ≤ t) (alive : ∀ z ∈ w.support, adv.alive t z) : holdsStar G id lab adv t w.length v x := by
      induction w with
      | nil => exact owns G id lab adv t inj (Nat.zero_le _) (aliveEarlier _ (alive _ (by simp)) (Nat.zero_le _))
      | @cons v u x edge w ih =>
        have lt : w.length < t := by simpa using wt
        have au := alive u (by simp [w.start_mem_support]); have av := alive v (by simp)
        exact deliverStar G id lab adv t inj lt (goodEdge G adv edge.symm (aliveEarlier _ au lt)) (aliveEarlier _ av lt) (ih lt.le (fun z hz => alive z (by simp [hz])))
    exact keepStar G id lab adv t inj (go p pt live) pt le_rfl (live _ p.start_mem_support)
  have getsWalk {v x} (hv : adv.alive t v) (hx : x ∈ Q v) : x ∈ ballIn G (Q v) v t := by
    have ex : ∃ j, holdsStar G id lab adv t j v x := ⟨t,hx⟩
    have lim : Nat.find ex ≤ t := Nat.find_min' ex hx
    obtain ⟨p,head,tail,_,adj,_,known⟩ := chain G id lab adv t inj lim ⟨Nat.find_spec ex,fun i hi => Nat.find_min ex hi⟩
    obtain ⟨w,len,mem⟩ := pathWalk G p _ adj
    have res : p 0 ∈ ballIn G (Q v) (p (Nat.find ex)) t := by
      refine ⟨w,by simpa only [len] using lim,?_⟩; intro z hz; obtain ⟨i,hi,rfl⟩ := mem z hz
      exact keepStar G id lab adv t inj (known i hi) lim le_rfl hv
    simpa only [head,tail] using res
  have outer {v x} (hv : adv.alive t v) (hx : x ∈ Q v) : x ∈ gBall G v t := by
    obtain ⟨w,le,_⟩ := getsWalk hv hx; exact (G.edist_le w).trans (by exact_mod_cast le)
  have nodup {p : ℕ → V} {r x} (all : ∀ i≤r, firstLearns G id lab adv t i (p i) x) : Set.InjOn p (Set.Iic r) := by
    intro i hi j hj eq; have u := all i hi; have v := all j hj; rcases lt_trichotomy i j with lt|e|gt
    · exact (v.2 i lt (eq ▸ u.1)).elim
    · exact e
    · exact (u.2 j gt (eq.symm ▸ v.1)).elim
  refine ⟨?_,?_,fun v hv => decode G id lab adv t inj v hv,?_⟩
  · intro v hv; refine ⟨⟨fun _ hx => overlap hx,fun _ hx => outer hv hx⟩,?_,fun _ hx => getsWalk hv hx⟩
    intro x r rt h; obtain ⟨p,head,tail,first,adj,rec,known⟩ := chain G id lab adv t inj rt h
    exact ⟨p,head,tail,nodup first,adj,fun i il ir => ⟨first i ir,rec i il ir⟩,fun i hi => keepStar G id lab adv t inj (known i hi) rt le_rfl hv⟩
  · intro v x r rt h; obtain ⟨p,head,tail,first,adj,rec,_⟩ := chain G id lab adv t inj rt h
    exact ⟨p,head,tail,nodup first,adj,fun i il ir => ⟨first i ir,rec i il ir⟩⟩
  · intro safe v; have alive (z : V) : adv.alive t z := by intro s hs; simp [safe z] at hs
    ext x; constructor
    · exact outer (alive v)
    · intro hx; change G.edist v x ≤ (t:ℕ∞) at hx
      have ne : G.edist v x ≠ ⊤ := ne_top_of_le_ne_top (by simp) hx
      obtain ⟨w,eq⟩ := SimpleGraph.exists_walk_of_edist_ne_top ne
      exact overlap ⟨w,by rw [← eq] at hx; exact_mod_cast hx, fun z _ => alive z⟩


end M8
namespace M9
section
variable {V L O : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (P : NodeProgram L O) (a : Adversary V)
private theorem live_cfg (t : ℕ) (v : V) : (∃ s, config G id lab P a t v = some s) ↔ a.alive t v := by
  classical
  induction t with
  | zero => by_cases h : a.crashTime v = some 0
            · simp [config,h,Adversary.alive]
            · simp [config,h,Adversary.alive]; intro s hs; cases s <;> simp_all
  | succ t ih =>
    have step : a.alive (t+1) v ↔ a.crashTime v ≠ some (t+1) ∧ a.alive t v := by
      unfold Adversary.alive; constructor
      · intro h; exact ⟨fun e => (Nat.lt_irrefl _ (h _ e)),fun s hs => Nat.lt_trans (Nat.lt_succ_self _) (h _ hs)⟩
      · rintro ⟨ne,h⟩ s e; have := h s e; by_contra! hh; exact ne (by convert e using 2 <;> omega)
    rw [step,← ih]; by_cases h : a.crashTime v = some (t+1) <;> simp [config,h]
end

section
variable {W : Type} (H : SimpleGraph W) (id : W → ℕ) (X : Set W) (adv : Adversary W)
private theorem aliveEarlier {i j} {w : W} (h : adv.alive j w) (ij : i ≤ j) : adv.alive i w := fun s e => lt_of_le_of_lt ij (h s e)
private theorem knowsLive {r w} (h : informed H id X adv r w) : adv.alive r w := (live_cfg H id _ flood adv r w).mp ⟨true,h⟩
private theorem survivesLive {w : W} (hw : w ∈ adv.survivors) (r) : adv.alive r w := by intro s e; change adv.crashTime w = none at hw; simp [hw] at e
private theorem startKnow {w} (h : informed H id X adv 0 w) : w ∈ X := by
  classical
  by_contra no; by_cases e : adv.crashTime w = some 0 <;> simp [informed,config,flood,no,e] at h
private theorem floodStep (inj : Function.Injective id) (r : ℕ) (v : W) :
    informed H id X adv (r+1) v ↔ adv.alive (r+1) v ∧ (informed H id X adv r v ∨
      ∃ u, H.Adj u v ∧ (adv.crashTime u = some (r+1) → adv.delivered u v) ∧ informed H id X adv r u) := by
  classical
  let c := config H id (fun w => decide (w ∈ X)) flood adv r
  have msg (u) : msgFrom H id flood adv c (r+1) u v = some true ↔ H.Adj u v ∧ (adv.crashTime u = some (r+1) → adv.delivered u v) ∧ informed H id X adv r u := by
    unfold msgFrom; by_cases e : H.Adj u v ∧ (adv.crashTime u = some (r+1) → adv.delivered u v)
    · simp [e,e.1,e.2,flood,c,informed]
    · simp [e]; tauto
  have messages : (∃ i, inbox H id flood adv c (r+1) v i = some true) ↔ ∃ u, H.Adj u v ∧ (adv.crashTime u = some (r+1) → adv.delivered u v) ∧ informed H id X adv r u := by
    unfold inbox; constructor
    · rintro ⟨i,hi⟩; split at hi
      next h => exact ⟨h.choose,(msg _).mp hi⟩
      next => contradiction
    · rintro ⟨u,hu⟩; refine ⟨id u,?_⟩; split
      next h => rw [inj h.choose_spec]; exact (msg _).mpr hu
      next h => exact (h ⟨u,rfl⟩).elim
  by_cases alive : adv.alive (r+1) v
  · have ne : adv.crashTime v ≠ some (r+1) := fun e => Nat.lt_irrefl _ (alive _ e)
    obtain ⟨s,hs⟩ := (live_cfg H id _ flood adv r v).mpr (aliveEarlier adv alive (Nat.le_succ _))
    change c v = some s at hs
    change (if adv.crashTime v = some (r+1) then none else (c v).map (fun s => flood.update s (inbox H id flood adv c (r+1) v))) = some true ↔ _
    simp only [ne,if_false,hs,Option.map_some,Option.some.injEq,alive,true_and,← messages]; change _ ↔ c v = some true ∨ _; rw [hs]; cases s <;> simp [flood]
  · exact ⟨fun h => (alive (knowsLive H id X adv h)).elim,fun h => (alive h.1).elim⟩
end

theorem checked {W : Type} [Fintype W] (n cID : ℕ) (H : SimpleGraph W)
    (id : W → ℕ) (hG : StandingGraph n cID id) (X : Set W) (adv : Adversary W) (Lb : ℕ)
    (hL : ∀ a ∈ X, ∀ b (p : H.Walk a b), p.IsPath → p.length ≤ Lb) :
    (∀ w r, Lb ≤ r → informed H id X adv r w → informed H id X adv Lb w) ∧
    (∀ u ∈ adv.survivors, ∀ w ∈ adv.survivors, ReachIn H adv.survivors u w →
      (informed H id X adv Lb u ∧ informed H id X adv Lb w) ∨
      (∀ r, ¬ informed H id X adv r u ∧ ¬ informed H id X adv r w)) ∧
    (Nonempty W → ∀ u ∈ adv.survivors, ∀ w ∈ adv.survivors, ReachIn H adv.survivors u w →
      (informed H id X adv (Fintype.card W - 1) u ↔
        informed H id X adv (Fintype.card W - 1) w)) := by
  classical
  let F := informed H id X adv
  have step := floodStep H id X adv hG.2.1
  have keep {t k v} (h : F t v) (tk : t ≤ k) (alive : adv.alive k v) : F k v := by
    induction k,tk using Nat.le_induction with
    | base => exact h
    | succ k _ ih => exact (step k v).mpr ⟨alive,Or.inl (ih (aliveEarlier adv alive (Nat.le_succ _)))⟩
  have send {t u v} (hu : F t u) (uv : H.Adj u v) (au : adv.alive (t+1) u) (av : adv.alive (t+1) v) : F (t+1) v :=
    (step t v).mpr ⟨av, Or.inr ⟨u,uv,fun e => (Nat.lt_irrefl _ (au _ e)).elim,hu⟩⟩
  let First t v := F t v ∧ ∀ j < t, ¬F j v
  have trail {t v} (h : First t v) : ∃ x ∈ X, ∃ p : H.Walk x v, p.IsPath ∧ p.length = t ∧ ∀ u ∈ p.support, ∃ j ≤ t, F j u := by
    induction t generalizing v with
    | zero => exact ⟨v,startKnow H id X adv h.1,.nil,by simp, rfl,by simpa using h.1⟩
    | succ t ih =>
      obtain ⟨av,hstep⟩ := (step t v).mp h.1
      obtain ⟨u,uv,_,hu⟩ := hstep.resolve_left (h.2 t (Nat.lt_succ_self _))
      have au := knowsLive H id X adv hu
      have firstU : First t u := ⟨hu,fun j jt hj => h.2 (j+1) (by omega) (send hj uv (aliveEarlier adv au jt) (aliveEarlier adv av (by omega)))⟩
      obtain ⟨x,hx,p,path,len,known⟩ := ih firstU
      have fresh : v ∉ p.support := by intro hv; obtain ⟨j,hj,hk⟩ := known v hv; exact h.2 j (by omega) hk
      refine ⟨x,hx,p.concat uv,path.concat fresh uv,by simp [len],?_⟩
      intro w hw; rw [SimpleGraph.Walk.support_concat,List.mem_append] at hw
      rcases hw with old|last
      · obtain ⟨j,hj,hk⟩ := known w old; exact ⟨j,by omega,hk⟩
      · have eq : w = v := by simpa using last
        exact ⟨_,le_rfl,eq.symm ▸ h.1⟩
  have cutoff (b : ℕ) (bound : ∀ x ∈ X, ∀ v (p : H.Walk x v), p.IsPath → p.length ≤ b) {v r} (br : b ≤ r) (h : F r v) : F b v := by
    have ex : ∃ j, F j v := ⟨r,h⟩
    have first : First (Nat.find ex) v := ⟨Nat.find_spec ex,fun j hj => Nat.find_min ex hj⟩
    obtain ⟨x,hx,p,path,len,_⟩ := trail first
    apply keep first.1 (len ▸ bound x hx v p path) (aliveEarlier adv (knowsLive H id X adv h) br)
  have spread {u v} (r : ℕ) (h : F r u) (p : H.Walk u v) (live : ∀ w ∈ p.support, w ∈ adv.survivors) : ∃ k, r ≤ k ∧ F k v := by
    induction p generalizing r with
    | nil => exact ⟨r,le_rfl,h⟩
    | @cons u y v uy p ih =>
      have rest : ∀ w ∈ p.support, w ∈ adv.survivors := fun w hw => live w (by simp [hw])
      have hy := send h uy (survivesLive adv (live u (by simp)) _) (survivesLive adv (rest y p.start_mem_support) _)
      obtain ⟨k,hk,kh⟩ := ih (r+1) hy rest; exact ⟨k,by omega,kh⟩
  have transfer (b : ℕ) (bound : ∀ x ∈ X, ∀ v (p : H.Walk x v), p.IsPath → p.length ≤ b) {u v} (reach : ReachIn H adv.survivors u v) {r} (h : F r u) : F b v := by
    obtain ⟨p,live⟩ := reach; obtain ⟨k,_,hk⟩ := spread r h p live
    rcases le_total b k with le|le
    · exact cutoff b bound le hk
    · exact keep hk le (survivesLive adv (live v p.end_mem_support) _)
  have back {u v} (h : ReachIn H adv.survivors u v) : ReachIn H adv.survivors v u := by
    obtain ⟨p,live⟩ := h; exact ⟨p.reverse,fun w hw => live w (by simpa using hw)⟩
  refine ⟨fun w r le h => cutoff Lb hL le h,?_,?_⟩
  · intro u hu w hw reach; by_cases h : ∃ r, F r u
    · obtain ⟨r,h⟩ := h; have fw := transfer Lb hL reach h; exact Or.inl ⟨transfer Lb hL (back reach) fw,fw⟩
    · exact Or.inr (fun r => ⟨fun hr => h ⟨r,hr⟩,fun hr => h ⟨_,transfer Lb hL (back reach) hr⟩⟩)
  · intro _ u hu w hw reach
    have cb : ∀ x ∈ X, ∀ v (p : H.Walk x v), p.IsPath → p.length ≤ Fintype.card W - 1 := by
      intro x _ v p path; have := path.length_lt; omega
    exact ⟨transfer _ cb reach,transfer _ cb (back reach)⟩

end M9
section
variable {V L Out : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (a : Adversary V) (t : ℕ) (fin : ℕ → Set (CrashLocal.ConsNbhd.Star L) → Out)
private theorem gatherAgree (r : ℕ) : config G id lab (gatherThen t fin) a r = gatherCfg G id lab a t r := by
  induction r with
  | zero => rfl
  | succ r ih => funext v; unfold gatherCfg; simp only [config,ih]; rfl
private theorem myID {r v s} (h : gatherCfg G id lab a t r v = some s) : s.me = id v := by
  classical
  induction r generalizing s with
  | zero => unfold gatherCfg config at h; split at h <;> simp_all [gather,gatherThen] <;> subst s <;> rfl
  | succ r ih =>
    change (if a.crashTime v = some (r+1) then none else (gatherCfg G id lab a t r v).map _) = some s at h
    split at h; · contradiction
    cases hz : gatherCfg G id lab a t r v with
    | none => rw [hz] at h; contradiction
    | some z => rw [hz] at h; injection h with he; subst s; have h := ih hz; dsimp [gather,gatherThen]; split <;> exact h
private theorem gatherResult {r v} (rt : r ≤ t) (alive : a.alive r v) : outputAt G id lab (gatherThen t fin) a r v =
    if r=t then some (fin (id v) (Kset G id lab a t v)) else none := by
  classical
  obtain ⟨s,hs⟩ := (M8.live_cfg G id lab (gather t) a r v).mpr alive
  change gatherCfg G id lab a t r v = some s at hs
  unfold outputAt; rw [gatherAgree,hs]; change (if s.round=t then some (fin s.me s.K) else none) = _
  rw [M8.clock G id lab a t rt hs,myID G id lab a t hs]; by_cases h : r=t; subst r; simp [Kset,hs]; simp [h]
end

section
variable {L : Type} (H : View L)
private theorem ballGrow (x r : ℕ) : H.ballSet x r ⊆ H.ballSet x (r+1) := fun _ h => Or.inl h
private theorem ballMono (x : ℕ) {i j : ℕ} (h : i ≤ j) : H.ballSet x i ⊆ H.ballSet x j := by
  induction j,h using Nat.le_induction with
  | base => rfl
  | succ k _ ih => exact ih.trans (ballGrow H x k)
private theorem selfBall {x : ℕ} (h : x ∈ H.nodes) (r : ℕ) : x ∈ H.ballSet x r := ballMono H x (Nat.zero_le r) ⟨rfl,h⟩
private theorem ballNodes (x k : ℕ) : H.ballSet x k ⊆ H.nodes := by
  induction k with
  | zero => rintro _ ⟨rfl,h⟩; exact h
  | succ k ih => rintro _ (h|h); exact ih h; exact h.1
private theorem neighborBall {x y : ℕ} (hx : x ∈ H.nodes) (e : s(x,y) ∈ H.edges) (r : ℕ) : H.ballSet y r ⊆ H.ballSet x (r+1) := by
  induction r with
  | zero => rintro z ⟨rfl,hz⟩; exact Or.inr ⟨hz,x,⟨rfl,hx⟩,e⟩
  | succ r ih =>
    rintro z (old|⟨hz,b,hb,edge⟩); exact Or.inl (ih old); exact Or.inr ⟨hz,b,ih hb,edge⟩
private theorem trimBall (S : Set ℕ) (x k : ℕ) (keep : H.ballSet x k ⊆ S) : (H.induce S).ballSet x k = H.ballSet x k := by
  induction k with
  | zero => ext z; change (z=x ∧ x ∈ H.nodes ∩ S) ↔ (z=x ∧ x ∈ H.nodes); exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,keep ⟨rfl,h.2⟩⟩⟩
  | succ k ih =>
    have small := (ballGrow H x k).trans keep
    simp only [View.ballSet,ih small]; ext z; constructor
    · rintro (h|⟨hz,b,hb,he⟩); exact Or.inl h; exact Or.inr ⟨hz.1,b,hb,he.1⟩
    · rintro (h|⟨hz,b,hb,he⟩); exact Or.inl h
      have sz := keep (Or.inr ⟨hz,b,hb,he⟩); exact Or.inr ⟨⟨hz,sz⟩,b,hb,he,by simpa using And.intro (small hb) sz⟩
private theorem doubleTrim {S T : Set ℕ} (ts : T ⊆ S) : (H.induce S).induce T = H.induce T := by
  unfold View.induce; congr 1
  · ext i; change ((_ ∧ _) ∧ _) ↔ _ ∧ _; exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,ts h.2⟩,h.2⟩⟩
  · ext e; change ((_ ∧ _) ∧ _) ↔ _ ∧ _; exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun i hi => ts (h.2 i hi)⟩,h.2⟩⟩
private theorem compareTrim {x y R : ℕ} (hr : 1 ≤ R) (hx : x ∈ H.nodes) (hy : y ∈ H.nodes) (edge : s(x,y) ∈ H.edges) :
    let U := H.induce (H.ballSet x R); let V := H.induce (H.ballSet y R)
    View.LabEq (U.induce (U.compSet R x y)) (V.induce (V.compSet R x y)) := by
  have k : R-1+1 = R := by omega
  have xx := ballMono H x (Nat.sub_le R 1); have yy := ballMono H y (Nat.sub_le R 1)
  have xy := neighborBall H hx edge (R-1); have yx := neighborBall H hy (by rw [Sym2.eq_swap]; exact edge : s(y,x) ∈ H.edges) (R-1)
  rw [k] at xy yx; dsimp only; simp only [View.compSet,trimBall H _ _ _ xx,trimBall H _ _ _ yy,trimBall H _ _ _ xy,trimBall H _ _ _ yx,
    doubleTrim H (Set.union_subset xx xy),doubleTrim H (Set.union_subset yx yy)]
  exact ⟨rfl,rfl,fun _ _ => rfl⟩
end

section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (H : View L) (U : Set V) (inj : Function.Injective id)
private abbrev induced (A : Set V) := (⊤ : G.Subgraph).induce A
variable (rep : Represents id lab H (induced G U))
include rep inj in
private theorem codedEdge {u v} : s(id u,id v) ∈ H.edges ↔ u ∈ U ∧ v ∈ U ∧ G.Adj u v := by
  rw [rep.2.1]; constructor
  · rintro ⟨e,he,eq⟩; have eq' : e = s(u,v) := Sym2.map.injective inj eq; subst e; exact he
  · intro h; exact ⟨s(u,v),h,rfl⟩
include rep inj in
private theorem repCut (S : Set ℕ) : Represents id lab (H.induce S) (induced G (U ∩ id ⁻¹' S)) := by
  refine ⟨?_,?_,fun v hv => rep.2.2 v hv.1⟩
  · ext k; change (k ∈ H.nodes ∧ k ∈ S) ↔ ∃ v ∈ U ∩ id ⁻¹' S, id v = k
    rw [rep.1]; constructor
    · rintro ⟨⟨v,hv,rfl⟩,hk⟩; exact ⟨v,⟨hv,hk⟩,rfl⟩
    · rintro ⟨v,⟨hv,hk⟩,rfl⟩; exact ⟨⟨v,hv,rfl⟩,hk⟩
  · ext e; constructor
    · rintro ⟨he,cut⟩; rw [rep.2.1] at he; obtain ⟨b,hb,rfl⟩ := he
      induction b using Sym2.inductionOn with
      | _ u v => exact ⟨s(u,v),⟨⟨hb.1,cut (id u) (by simp)⟩,⟨hb.2.1,cut (id v) (by simp)⟩,hb.2.2⟩,rfl⟩
    · rintro ⟨b,hb,rfl⟩; induction b using Sym2.inductionOn with
      | _ u v => exact ⟨(codedEdge G id lab H U inj rep).mpr ⟨hb.1.1,hb.2.1.1,hb.2.2⟩,by simpa using And.intro hb.1.2 hb.2.1.2⟩
include rep inj in
private theorem ballModel (v : V) (k : ℕ) : H.ballSet (id v) k = id '' ballIn G U v k := by
  induction k with
  | zero =>
    ext j; constructor
    · rintro ⟨rfl,hv⟩; rw [rep.1] at hv; obtain ⟨u,hu,eq⟩ := hv; have e := inj eq; subst u; exact ⟨v,⟨.nil,by simp,by simpa using hu⟩,rfl⟩
    · rintro ⟨w,⟨p,hp,inside⟩,rfl⟩; cases p with
      | nil => exact ⟨rfl,rep.1 ▸ Set.mem_image_of_mem _ (inside _ (by simp))⟩
      | cons => simp at hp
  | succ k ih =>
    ext j; constructor
    · rintro (old|⟨hj,b,hb,edge⟩)
      · rw [ih] at old; obtain ⟨z,⟨p,pl,mem⟩,rfl⟩ := old; exact ⟨z,⟨p,by omega,mem⟩,rfl⟩
      · rw [rep.1] at hj; obtain ⟨z,hz,rfl⟩ := hj; rw [ih] at hb; obtain ⟨u,⟨p,pl,mem⟩,rfl⟩ := hb
        obtain ⟨_,_,e⟩ := (codedEdge G id lab H U inj rep).mp edge
        exact ⟨z,⟨p.concat e,by simp; omega,by intro y hy; rw [SimpleGraph.Walk.support_concat,List.mem_append] at hy; rcases hy with h|h; exact mem y h; simpa [List.mem_singleton.mp h] using hz⟩,rfl⟩
    · rintro ⟨w,⟨p,pl,mem⟩,rfl⟩
      induction p using SimpleGraph.Walk.concatRec with
      | Hnil => exact Or.inl (selfBall H (rep.1 ▸ ⟨_,mem _ (by simp),rfl⟩) k)
      | Hconcat p e _ =>
        rw [SimpleGraph.Walk.support_concat] at mem; simp only [SimpleGraph.Walk.length_concat] at pl
        have old : ∀ z ∈ p.support, z ∈ U := fun z hz => mem z (List.mem_append_left _ hz)
        have h1 := old _ p.end_mem_support; have h2 := mem _ (List.mem_append_right _ (List.mem_singleton_self _))
        exact Or.inr ⟨rep.1 ▸ ⟨_,h2,rfl⟩,_,ih ▸ ⟨_,⟨p,by omega,old⟩,rfl⟩,(codedEdge G id lab H U inj rep).mpr ⟨h1,h2,e⟩⟩
end

section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (adv : Adversary V) (R T : ℕ)
private theorem rpTime {r v s} (rle : r ≤ R+T) (hs : alg5Cfg G id lab adv R T r v = some s) : s.round = r ∧ s.me = id v := by
  classical
  induction r generalizing s with
  | zero => unfold alg5Cfg config at hs; split at hs <;> simp_all [alg5] <;> subst s <;> simp
  | succ r ih =>
    change (if adv.crashTime v = some (r+1) then none else (alg5Cfg G id lab adv R T r v).map _) = some s at hs
    split at hs; · contradiction
    cases hh : alg5Cfg G id lab adv R T r v with
    | none => rw [hh] at hs; contradiction
    | some z =>
      rw [hh] at hs; injection hs with eq; subst s; have ⟨time,me⟩ := ih (by omega) hh
      simp [alg5,time,me,show r < R+T by omega]; split <;> simp [me,time]
private theorem rpFirst {v} (hv : adv.alive (R+T) v) : (∃ H, outputAt G id lab (alg5 R T) adv (R+T) v = some H) ∧ ∀ r < R+T, outputAt G id lab (alg5 R T) adv r v = none := by
  classical
  have one {r} (le : r ≤ R+T) : ∃ s, alg5Cfg G id lab adv R T r v = some s ∧ s.round=r := by
    obtain ⟨s,hs⟩ := (M8.live_cfg G id lab (alg5 R T) adv r v).mpr (M8.aliveEarlier adv hv le); exact ⟨s,hs,(rpTime G id lab adv R T le hs).1⟩
  constructor
  · obtain ⟨s,hs,eq⟩ := one le_rfl; unfold outputAt; change ∃ H, (alg5Cfg G id lab adv R T (R+T) v).bind _ = some H; rw [hs]; simp [alg5,eq]
  · intro r lt; obtain ⟨s,hs,eq⟩ := one lt.le; unfold outputAt; change (alg5Cfg G id lab adv R T r v).bind _ = none; rw [hs]; simp [alg5,eq,lt.ne]
end

section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (a : Adversary V) (t : ℕ) (inj : Function.Injective id)
include inj in
private theorem starsFromQ {v} (al : a.alive t v) : Kset G id lab a t v = starOf G id lab '' Qset G id lab a t v := by
  classical
  obtain ⟨s,hs⟩ := (M8.live_cfg G id lab (gather t) a t v).mpr al; change gatherCfg G id lab a t t v = some s at hs
  have eq (σ) : M8.has G id lab a t t v σ ↔ σ ∈ s.K := by unfold M8.has M8.cfg; rw [hs]; constructor; rintro ⟨z,e,h⟩; obtain rfl := Option.some.inj e; exact h; intro h; exact ⟨_,rfl,h⟩
  simp only [Kset,hs]; ext σ; constructor
  · intro h; obtain ⟨x,rfl⟩ := M8.genuine G id lab a t inj le_rfl ((eq _).mpr h); exact ⟨x,(eq _).mpr h,rfl⟩
  · rintro ⟨_,h,rfl⟩; exact (eq _).mp h
end

section
variable {V L O : Type} (G : SimpleGraph V) (id : V → ℕ) (a : Adversary V) (P : NodeProgram L O)
private theorem inboxWitness (inj : Function.Injective id) (c : V → Option P.State) (k : ℕ) (v : V) (ok : P.Msg → Prop) :
    (∃ b M, inbox G id P a c k v b = some M ∧ ok M) ↔ ∃ u, M8.edgeOK G a k u v ∧ ∃ s, c u = some s ∧ ok (P.send s (id v)) := by
  classical
  have msg u : (∃ M, msgFrom G id P a c k u v = some M ∧ ok M) ↔ M8.edgeOK G a k u v ∧ ∃ s, c u = some s ∧ ok (P.send s (id v)) := by
    unfold msgFrom M8.edgeOK; split
    next he => cases h : c u <;> simp [Option.map,he.1,he.2]; exact fun _ => he.2
    next he => simp [he]
  constructor
  · rintro ⟨b,M,hi,hm⟩; unfold inbox at hi; split at hi
    next h => exact ⟨h.choose,(msg _).mp ⟨M,hi,hm⟩⟩
    next => contradiction
  · rintro ⟨u,hu⟩; obtain ⟨M,hM,hm⟩ := (msg _).mpr hu; refine ⟨id u,M,?_,hm⟩; unfold inbox; split
    next ex => rwa [inj ex.choose_spec]
    next no => exact (no ⟨u,rfl⟩).elim
end
section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (a : Adversary V) (R T : ℕ) (inj : Function.Injective id)
private def pack (s : GatherState L) : RPState L := ⟨s.me,s.round,s.K,{s.me}⟩
include inj in
private theorem phaseI {r} (rt : r≤R) (v : V) : alg5Cfg G id lab a R T r v = (gatherCfg G id lab a R r v).map pack := by
  classical
  induction r generalizing v with
  | zero => unfold alg5Cfg gatherCfg config; split <;> rfl
  | succ r ih =>
    have lt : r<R := rt
    let c := alg5Cfg G id lab a R T r; let g := gatherCfg G id lab a R r
    have prev u : c u = (g u).map pack := ih lt.le u
    have received (σ : CrashLocal.ConsNbhd.Star L) : (∃ (b : ℕ) (M : Set (CrashLocal.ConsNbhd.Star L) × Set ℕ), inbox G id (alg5 R T) a c (r+1) v b = some M ∧ σ ∈ M.1) ↔ ∃ (b : ℕ) (M : Set (CrashLocal.ConsNbhd.Star L)), inbox G id (gather R) a g (r+1) v b = some M ∧ σ ∈ M := by
      refine (inboxWitness G id a (alg5 R T) inj c (r+1) v (fun M => σ ∈ M.1)).trans (Iff.trans ?_ (inboxWitness G id a (gather R) inj g (r+1) v (fun (M : Set (CrashLocal.ConsNbhd.Star L)) => σ ∈ M)).symm)
      apply exists_congr; intro u; apply and_congr_right; intro _; rw [prev]; cases he : g u with
      | none => simp [Option.map]
      | some s => have eq := M8.clock G id lab a R lt.le he; simp [Option.map,pack,alg5,gather,gatherThen,eq,lt]
    change (if a.crashTime v = some (r+1) then none else (c v).map _) = (if a.crashTime v = some (r+1) then none else (g v).map _).map pack
    split; · rfl
    rw [prev]; cases he : g v with
    | none => rfl
    | some s =>
      have eq := M8.clock G id lab a R lt.le he
      simp only [Option.map_some,Option.some.injEq]; dsimp [alg5,gather,gatherThen,pack]; simp only [eq,lt,if_true]; congr 1
      congr 1; ext σ; exact or_congr_right (received σ)
include inj in
private theorem fixedK {j v s} (jt : j ≤ T) (hs : alg5Cfg G id lab a R T (R+j) v = some s) : s.K = Kset G id lab a R v := by
  classical
  induction j generalizing s with
  | zero => rw [Nat.add_zero,phaseI G id lab a R T inj le_rfl] at hs; cases he : gatherCfg G id lab a R R v <;> simp [he,Option.map] at hs; subst s; simp [Kset,he,pack]
  | succ j ih =>
    change (if a.crashTime v = some (R+j+1) then none else (alg5Cfg G id lab a R T (R+j) v).map _) = some s at hs
    split at hs; · contradiction
    cases hz : alg5Cfg G id lab a R T (R+j) v with
    | none => rw [hz] at hs; contradiction
    | some z => rw [hz] at hs; injection hs with eq; subst s; have time := (rpTime G id lab a R T (by omega) hz).1
                dsimp [alg5]; simp only [time,show ¬R+j<R by omega,if_false,show R+j<R+T by omega,if_true]; exact ih (by omega) hz
private theorem phaseAlive {r v s} (hs : alg5Cfg G id lab a R T r v = some s) : a.alive r v := (M8.live_cfg G id lab (alg5 R T) a r v).mp ⟨_,hs⟩
include inj in
private theorem rootsAt {v x j s} (jt : j ≤ T) (hs : alg5Cfg G id lab a R T (R+j) v = some s) :
    (∃ σ ∈ s.K, σ.root = id x) ↔ x ∈ Qset G id lab a R v := by
  rw [fixedK G id lab a R T inj jt hs]; have hv := M8.aliveEarlier a (phaseAlive G id lab a R T hs) (Nat.le_add_right ..)
  rw [starsFromQ G id lab a R inj hv]; constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,eq⟩; have ex : u=x := inj eq; rwa [← ex]
  · intro h; exact ⟨_,⟨x,h,rfl⟩,rfl⟩
end

section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (a : Adversary V) (R T : ℕ) (inj : Function.Injective id)
private theorem tokLive {r u x} (h : storesToken G id lab a R T r u x) : a.alive r u := phaseAlive G id lab a R T h.choose_spec.1
include inj in
private theorem tokStart {v x} : storesToken G id lab a R T R v x ↔ a.alive R v ∧ v=x := by
  unfold storesToken; rw [phaseI G id lab a R T inj le_rfl]; cases hs : gatherCfg G id lab a R R v with
  | none => have no : ¬a.alive R v := by intro hv; obtain ⟨s,h⟩ := (M8.live_cfg G id lab (gather R) a R v).mpr hv; change gatherCfg G id lab a R R v = some s at h; simp [hs] at h
            simp [Option.map,no]
  | some s => have me := myID G id lab a R hs; have hv := (M8.live_cfg G id lab (gather R) a R v).mp ⟨_,hs⟩; simp [Option.map,pack,me,inj.eq_iff,hv,eq_comm]
include inj in
private theorem tokStep {j v x} (jt : j<T) : storesToken G id lab a R T (R+(j+1)) v x ↔ a.alive (R+(j+1)) v ∧ (storesToken G id lab a R T (R+j) v x ∨ x ∈ Qset G id lab a R v ∧ ∃ u, M8.edgeOK G a (R+(j+1)) u v ∧ storesToken G id lab a R T (R+j) u x) := by
  classical
  let c := alg5Cfg G id lab a R T (R+j)
  have received : (∃ (b : ℕ) (M : Set (CrashLocal.ConsNbhd.Star L) × Set ℕ), inbox G id (alg5 R T) a c (R+j+1) v b = some M ∧ id x ∈ M.2) ↔ ∃ u, M8.edgeOK G a (R+j+1) u v ∧ storesToken G id lab a R T (R+j) u x := by
    refine (inboxWitness G id a (alg5 R T) inj c (R+j+1) v (fun M => id x ∈ M.2)).trans ?_; apply exists_congr; intro u; apply and_congr_right; intro _
    unfold storesToken; change (∃ s, c u = some s ∧ _) ↔ (∃ s, c u = some s ∧ _); apply exists_congr; intro s; apply and_congr_right; intro hs; have eq := (rpTime G id lab a R T (by omega) hs).1; simp [alg5,eq,show ¬R+j<R by omega, show R+j<R+T by omega]
  by_cases hv : a.alive (R+j+1) v
  · have ne : a.crashTime v ≠ some (R+j+1) := fun h => Nat.lt_irrefl _ (hv _ h)
    obtain ⟨s,hs⟩ := (M8.live_cfg G id lab (alg5 R T) a (R+j) v).mpr (M8.aliveEarlier a hv (by omega)); change c v = some s at hs
    have eq := (rpTime G id lab a R T (by omega) hs).1
    have old : storesToken G id lab a R T (R+j) v x ↔ id x ∈ s.W := by unfold storesToken; change (∃ z, c v = some z ∧ _) ↔ _; rw [hs]; exact ⟨fun ⟨_,e,h⟩ => Option.some.inj e ▸ h,fun h => ⟨_,rfl,h⟩⟩
    have nex : alg5Cfg G id lab a R T (R+(j+1)) v = some ((alg5 R T).update s (inbox G id (alg5 R T) a c (R+j+1) v)) := by change (if _ then none else (c v).map _) = _; simp [ne,hs]; rfl
    rw [old]; erw [← received,← rootsAt G id lab a R T inj jt.le hs]; unfold storesToken; rw [nex]; simp [alg5,eq,show ¬R+j<R by omega,show R+j<R+T by omega]; exact fun _ => hv
  · exact ⟨fun h => (hv (tokLive G id lab a R T h)).elim,fun h => (hv h.1).elim⟩
include inj in
private theorem tokKeep {i j v x} (h : storesToken G id lab a R T (R+i) v x) (ij : i≤j) (jt : j≤T) (av : a.alive (R+j) v) : storesToken G id lab a R T (R+j) v x := by
  induction j,ij using Nat.le_induction with
  | base => exact h
  | succ j _ ih => exact (tokStep G id lab a R T inj (by omega)).mpr ⟨av,Or.inl (ih (by omega) (M8.aliveEarlier a av (by omega)))⟩
end

section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (a : Adversary V) (R T : ℕ) (inj : Function.Injective id)
include inj in
private theorem tokKnown {j v x} (jt : j≤T) (h : storesToken G id lab a R T (R+j) v x) : x ∈ Qset G id lab a R v := by
  induction j with
  | zero => rw [Nat.add_zero] at h; obtain ⟨al,eq⟩ := (tokStart G id lab a R T inj).mp h; subst x; exact M8.owns G id lab a R inj le_rfl al
  | succ j ih => rcases ((tokStep G id lab a R T inj (by omega)).mp h).2 with old|⟨hq,_⟩; exact ih (by omega) old; exact hq
include inj in
private theorem outputTokens {v H} (h : outputAt G id lab (alg5 R T) a (R+T) v = some H) :
    a.alive (R+T) v ∧ Represents id lab H (induced G {x | storesToken G id lab a R T (R+T) v x}) := by
  classical
  unfold outputAt at h; change (alg5Cfg G id lab a R T (R+T) v).bind _ = some H at h
  cases hs : alg5Cfg G id lab a R T (R+T) v with
  | none => rw [hs] at h; contradiction
  | some s =>
    have alive := phaseAlive G id lab a R T hs
    have ar := M8.aliveEarlier a alive (Nat.le_add_right ..)
    have eq := (rpTime G id lab a R T le_rfl hs).1
    rw [hs] at h; change (if s.round=R+T then some _ else none) = some H at h; rw [if_pos eq] at h; injection h with hh; subst H
    have tokens x : storesToken G id lab a R T (R+T) v x ↔ id x ∈ s.W := by unfold storesToken; rw [hs]; constructor; rintro ⟨_,e,h⟩; obtain rfl := Option.some.inj e; exact h; intro h; exact ⟨_,rfl,h⟩
    have same : Qset G id lab a R v ∩ id ⁻¹' s.W = {x | storesToken G id lab a R T (R+T) v x} := by
      ext x; exact ⟨fun h => (tokens x).mpr h.2,fun h => ⟨tokKnown G id lab a R T inj le_rfl h,(tokens x).mp h⟩⟩
    refine ⟨alive,?_⟩; rw [fixedK G id lab a R T inj le_rfl hs,← same]; exact repCut G id lab _ _ inj (M8.decode G id lab a R inj v ar) s.W
include inj in
private theorem ownToken {j v} (jt : j≤T) (av : a.alive (R+j) v) : storesToken G id lab a R T (R+j) v v := by
  have h := (tokStart G id lab a R T inj (v:=v) (x:=v)).mpr ⟨M8.aliveEarlier a av (Nat.le_add_right ..),rfl⟩
  exact tokKeep G id lab a R T inj (i:=0) h (Nat.zero_le _) jt av
end

private theorem closeWalk {V : Type} (G : SimpleGraph V) {x y : V} {k : ℕ} (h : y ∈ gBall G x k) : ∃ w : G.Walk x y, w.length ≤ k := by
  change G.edist x y ≤ (k:ℕ∞) at h; obtain ⟨w,eq⟩ := SimpleGraph.exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by simp) h); exact ⟨w,by rw [← eq] at h; exact_mod_cast h⟩

section
variable {V : Type} [Fintype V] (G : SimpleGraph V)
open Classical in
private noncomputable def branch (prev u : V) : ℕ → Finset V
  | 0 => {u}
  | k+1 => insert u (((G.neighborSet u).toFinset.erase prev).biUnion (fun v => branch u v k))
private theorem inBranch {k prev u x} (p : G.Walk u x) (path : p.IsPath) (le : p.length≤k) (avoid : prev ∉ p.support.tail) : x ∈ branch G prev u k := by
  classical
  induction k generalizing prev u x with
  | zero => cases p <;> simp_all [branch]
  | succ k ih =>
    cases p with
    | nil => simp [branch]
    | @cons u v x e p =>
      obtain ⟨hp,no⟩ := (SimpleGraph.Walk.cons_isPath_iff e p).mp path
      have ne : v ≠ prev := by rintro rfl; exact avoid p.start_mem_support
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨v,Finset.mem_erase.mpr ⟨ne,by simpa using e⟩,?_⟩)
      apply ih p hp (by simpa using le); exact fun h => no (List.mem_of_mem_tail h)
private theorem branchBound {Δ : ℕ} (degree : MaxDegLe G Δ) {u prev : V} (e : G.Adj u prev) (k : ℕ) : (branch G prev u k).card ≤ ∑ i ∈ Finset.range (k+1), (Δ-1)^i := by
  classical
  induction k generalizing u prev with
  | zero => simp [branch]
  | succ k ih =>
    let N := (G.neighborSet u).toFinset.erase prev
    have cardN : N.card ≤ Δ-1 := by
      unfold N; rw [Finset.card_erase_of_mem (by simpa using e)]; apply Nat.sub_le_sub_right; simpa [Set.ncard_eq_toFinset_card'] using degree u
    let g := ∑ i ∈ Finset.range (k+1), (Δ-1)^i
    have sub (v) (hv : v ∈ N) : (branch G u v k).card ≤ g := ih ((show G.Adj u v by simpa using Finset.mem_of_mem_erase hv).symm)
    have bound : (N.biUnion (fun v => branch G u v k)).card ≤ (Δ-1)*g := Finset.card_biUnion_le.trans ((Finset.sum_le_sum sub).trans (by simpa using Nat.mul_le_mul_right g cardN))
    change (insert u (N.biUnion _)).card ≤ _; apply (Finset.card_insert_le ..).trans
    rw [Finset.sum_range_succ']; simp only [pow_succ,← Finset.sum_mul,pow_zero]; dsimp only [g] at bound; rw [Nat.mul_comm] at bound; omega
private theorem ballCount {Δ : ℕ} (degree : MaxDegLe G Δ) (u : V) (R : ℕ) : (gBall G u R).ncard ≤ 1+Δ*∑ i ∈ Finset.range R,(Δ-1)^i := by
  classical
  have sub : (gBall G u R).toFinset ⊆ branch G u u R := by
    intro x hx; obtain ⟨p,pl⟩ := closeWalk G (Set.mem_toFinset.mp hx)
    apply inBranch G p.bypass p.bypass_isPath (p.length_bypass_le_length.trans pl)
    have nd := p.bypass_isPath.support_nodup; rw [← p.bypass.cons_tail_support] at nd; exact (List.nodup_cons.mp nd).1
  rw [Set.ncard_eq_toFinset_card']; apply (Finset.card_le_card sub).trans; cases R with
  | zero => simp [branch]
  | succ k =>
    let N := (G.neighborSet u).toFinset.erase u; let g := ∑ i ∈ Finset.range (k+1),(Δ-1)^i
    have cardN : N.card ≤ Δ := (Finset.card_le_card (Finset.erase_subset ..)).trans (by simpa [Set.ncard_eq_toFinset_card'] using degree u)
    have sub (v) (hv : v ∈ N) : (branch G u v k).card ≤ g := branchBound G degree (show G.Adj u v by simpa using Finset.mem_of_mem_erase hv).symm k
    have bound : (N.biUnion (fun v => branch G u v k)).card ≤ Δ*g := Finset.card_biUnion_le.trans ((Finset.sum_le_sum sub).trans (by simpa using Nat.mul_le_mul_right g cardN))
    exact (Finset.card_insert_le u (N.biUnion (fun v => branch G u v k))).trans (by simpa [Nat.add_comm] using Nat.add_le_add_right bound 1)
end

section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (a : Adversary V) (R T : ℕ) (inj : Function.Injective id)
include inj in
private theorem propMem {v x} : v ∈ propSet G id lab a R T x ↔ v=x ∨ ∃ i≤R, holdsStar G id lab a R i v x := by
  unfold propSet holdsStar; change (_ ∨ _) ↔ (_ ∨ _); apply or_congr_right; apply exists_congr; intro i; apply and_congr_right; intro le; rw [phaseI G id lab a R T inj le]; cases gatherCfg G id lab a R i v <;> simp [Option.map,pack]
include inj in
private theorem propKnown {v x} (hv : a.alive R v) : v ∈ propSet G id lab a R T x ↔ x ∈ Qset G id lab a R v := by
  rw [propMem G id lab a R T inj]; constructor
  · rintro (rfl|⟨i,le,h⟩); exact M8.owns G id lab a R inj le_rfl hv; exact M8.keepStar G id lab a R inj h le le_rfl hv
  · exact fun h => Or.inr ⟨_,le_rfl,h⟩
include inj in
private theorem propRoute {v x} (h : v ∈ propSet G id lab a R T x) : ∃ p : G.Walk v x, p.length ≤ R ∧ ∀ z ∈ p.support, z ∈ propSet G id lab a R T x := by
  classical
  rcases (propMem G id lab a R T inj).mp h with eq|⟨j,le,hj⟩
  · subst v; exact ⟨.nil,by simp,by simpa using h⟩
  · have any : ∃ i, holdsStar G id lab a R i v x := ⟨_,hj⟩
    let k := Nat.find any; have lk : k≤R := (Nat.find_min' any hj).trans le
    obtain ⟨p,head,tail,first,adj,_,_⟩ := M8.chain G id lab a R inj lk (show firstLearns G id lab a R k v x from ⟨Nat.find_spec any,fun i hi => Nat.find_min any hi⟩)
    obtain ⟨w,len,mem⟩ := M8.pathWalk G p k adj; rw [← tail,← head]; refine ⟨w,len.le.trans lk,?_⟩; intro z hz; obtain ⟨i,hi,rfl⟩ := mem z hz; rw [head]; exact (propMem G id lab a R T inj).mpr (Or.inr ⟨i,hi.trans lk,(first i hi).1⟩)
end
private theorem liftLen {V : Type} (G : SimpleGraph V) (U : Set V) {u v} (p : G.Walk u v) (ok : ∀ w ∈ p.support,w ∈ U) : (p.induce U ok).length = p.length := by induction p <;> simp_all
private theorem shiftedLive {V : Type} (a : Adversary V) (R : ℕ) (U : Set V) (w : U) (j : ℕ) : (floodAdv a R U).alive j w ↔ a.alive (R+j) w.val := by
  unfold Adversary.alive floodAdv; cases hc : a.crashTime w.val with
  | none => simp [hc]
  | some k => by_cases k≤R <;> simp [*] <;> omega
private theorem shiftedCrash {V : Type} (a : Adversary V) (R : ℕ) (U : Set V) (w : U) (j : ℕ) : (floodAdv a R U).crashTime w = some (j+1) ↔ a.crashTime w.val = some (R+(j+1)) := by
  unfold floodAdv; cases hc : a.crashTime w.val with
  | none => simp [hc]
  | some k => by_cases k≤R <;> simp [*] <;> omega

theorem checked {V L : Type} [Fintype V] (n cID Δ R T : ℕ) (hΔ : 2 ≤ Δ)
    (hR : 1 ≤ R) (hT : 1 ≤ T) (G : SimpleGraph V) (id : V → ℕ) (lab : V → L)
    (hG : StandingGraph n cID id) (hdeg : MaxDegLe G Δ) (adv : Adversary V) (x : V)
    (hx : adv.alive R x) :
    (∀ r, 1 ≤ r → r ≤ T → ∀ w : propSet G id lab adv R T x, adv.alive (R + r) w.val →
      (storesToken G id lab adv R T (R + r) w.val x ↔
        informed (G.induce (propSet G id lab adv R T x)) (fun w => id w.val) {w | w.val = x}
          (floodAdv adv R (propSet G id lab adv R T x)) r w)) ∧
    (∀ r, 1 ≤ r → r ≤ T → ∀ w, storesToken G id lab adv R T (R + r) w x →
      w ∈ propSet G id lab adv R T x) ∧
    (G.induce (propSet G id lab adv R T x)).Connected ∧
    MaxDegLe (G.induce (propSet G id lab adv R T x)) Δ ∧
    (G.induce (propSet G id lab adv R T x)).ediam ≤ ((2 * R : ℕ) : ℕ∞) ∧
    propSet G id lab adv R T x ⊆ gBall G x R ∧
    (3 ≤ Δ → (propSet G id lab adv R T x).ncard ≤ 1 + Δ * ∑ i ∈ Finset.range R, (Δ - 1) ^ i) ∧
    (Δ = 2 → (propSet G id lab adv R T x).ncard ≤ 2 * R + 1) := by
  classical
  let U := propSet G id lab adv R T x; let H := G.induce U; let b := floodAdv adv R U; let ids (w : U) := id w.val; let X : Set U := {w | w.val=x}
  have ii : Function.Injective ids := hG.2.1.comp Subtype.val_injective
  have stored {r v} (rt : r≤T) (h : storesToken G id lab adv R T (R+r) v x) : v ∈ U := (propKnown G id lab adv R T hG.2.1 (M8.aliveEarlier adv (tokLive G id lab adv R T h) (Nat.le_add_right ..))).mpr (tokKnown G id lab adv R T hG.2.1 rt h)
  have sim (r) (rt : r≤T) (w : U) : storesToken G id lab adv R T (R+r) w.val x ↔ informed H ids X b r w := by
    induction r generalizing w with
    | zero => rw [Nat.add_zero,tokStart G id lab adv R T hG.2.1]; have equiv : b.alive 0 w ↔ adv.alive R w.val := shiftedLive adv R U w 0; rw [← equiv]; change (b.alive 0 w ∧ w.val=x) ↔ _; unfold informed config; by_cases h : b.crashTime w = some 0 <;> simp [h,Adversary.alive,X,flood] <;> grind
    | succ j ih =>
      rw [tokStep G id lab adv R T hG.2.1 (by omega),M9.floodStep H ids X b ii,shiftedLive adv R U w]; apply and_congr_right; intro aw; rw [ih (by omega)]; apply or_congr_right
      constructor
      · rintro ⟨_,u,e,old⟩; let y : U := ⟨u,stored (by omega) old⟩; exact ⟨y,e.1,fun hc => e.2 ((shiftedCrash adv R U y j).mp hc),(ih (by omega) y).mp old⟩
      · rintro ⟨y,adj,edge,old⟩; exact ⟨(propKnown G id lab adv R T hG.2.1 (M8.aliveEarlier adv aw (by omega))).mp w.property,y.val,⟨adj,fun hc => edge ((shiftedCrash adv R U y j).mpr hc)⟩,(ih (by omega) y).mpr old⟩
  have root : x ∈ U := Or.inl rfl
  have route (u v : U) : ∃ p : H.Walk u v,p.length ≤ 2*R := by
    obtain ⟨p,lp,hp⟩ := propRoute G id lab adv R T hG.2.1 u.property; obtain ⟨q,lq,hq⟩ := propRoute G id lab adv R T hG.2.1 v.property
    refine ⟨(p.induce U hp).append (q.induce U hq).reverse,?_⟩; simp only [SimpleGraph.Walk.length_append,SimpleGraph.Walk.length_reverse,liftLen]; omega
  have sub : U ⊆ gBall G x R := by intro w hw; obtain ⟨p,le,_⟩ := propRoute G id lab adv R T hG.2.1 hw; exact (G.edist_le p.reverse).trans (by simpa using (show (p.length : ℕ∞) ≤ (R : ℕ∞) by exact_mod_cast le))
  have card := (Set.ncard_le_ncard sub).trans (ballCount G hdeg x R)
  refine ⟨fun r _ rt w _ => sim r rt w,fun r _ rt w h => stored rt h,((SimpleGraph.connected_iff_exists_forall_reachable H).mpr ⟨⟨x,root⟩,fun w => ⟨(route ⟨x,root⟩ w).choose⟩⟩),?_,H.ediam_le_of_edist_le (fun u v => (H.edist_le (route u v).choose).trans (by exact_mod_cast (route u v).choose_spec)),sub,fun _ => card,?_⟩
  · intro v; exact (Set.ncard_le_ncard_of_injOn Subtype.val (t:=G.neighborSet v.val) (fun z h => h) Subtype.val_injective.injOn).trans (hdeg _)
  · rintro rfl; simpa [Nat.add_comm] using card


end M12
private def cutAt {V : Type} (a : Adversary V) (T : ℕ) : Adversary V where
  crashTime w := (a.crashTime w).bind (fun k => if k≤T then some k else none)
  delivered := a.delivered
private theorem cutTime {V : Type} (a : Adversary V) (T : ℕ) (w : V) (j : ℕ) : (cutAt a T).crashTime w = some j ↔ j≤T ∧ a.crashTime w = some j := by
  unfold cutAt; cases h : a.crashTime w with
  | none => simp [h]
  | some k => by_cases k≤T <;> simp [*] <;> grind
private theorem cutLive {V : Type} (a : Adversary V) {T j : ℕ} (le : j≤T) (w : V) : (cutAt a T).alive j w ↔ a.alive j w := by
  constructor
  · intro live s hs; by_cases s≤T; exact live s ((cutTime ..).mpr ⟨by assumption,hs⟩); omega
  · intro live s hs; exact live s ((cutTime ..).mp hs).2
private theorem cutSurv {V : Type} (a : Adversary V) (T : ℕ) (w : V) : w ∈ (cutAt a T).survivors ↔ a.alive T w := by
  change (cutAt a T).crashTime w = none ↔ _; cases h : (cutAt a T).crashTime w with
  | none => simp only [true_iff]; intro k hk; by_contra! late; have := (cutTime ..).mpr ⟨late,hk⟩; rw [h] at this; contradiction
  | some k => simp only [Option.some_ne_none,false_iff]; intro live; have c := (cutTime ..).mp h; exact (Nat.not_lt_of_ge c.1) (live k c.2)
private theorem cutFlood {V : Type} (G : SimpleGraph V) (id : V → ℕ) (X : Set V) (a : Adversary V) (T : ℕ) (inj : Function.Injective id) {j : ℕ} (jt : j≤T) (w : V) : informed G id X a j w ↔ informed G id X (cutAt a T) j w := by
  classical
  induction j generalizing w with
  | zero => unfold informed config; by_cases h : a.crashTime w = some 0 <;> simp [cutTime,h]
  | succ j ih => rw [M9.floodStep G id X a inj,M9.floodStep G id X (cutAt a T) inj,cutLive a jt]; apply and_congr_right; intro _; rw [ih (by omega)]; apply or_congr_right; apply exists_congr; intro u; simp only [cutTime,jt,true_and,ih (by omega) u]; rfl
private theorem floodKeep {V : Type} (G : SimpleGraph V) (id : V → ℕ) (X : Set V) (a : Adversary V) (inj : Function.Injective id) {i j v} (h : informed G id X a i v) (le : i≤j) (live : v ∈ a.survivors) : informed G id X a j v := by
  induction j,le using Nat.le_induction with
  | base => exact h
  | succ j _ ih => exact (M9.floodStep G id X a inj j v).mpr ⟨M9.survivesLive a live _,Or.inl ih⟩

theorem checked : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ {V L : Type} [Fintype V] (n cID Δ R T : ℕ), 2 ≤ Δ → 1 ≤ R →
    ∀ (G : SimpleGraph V) (id : V → ℕ) (lab : V → L), StandingGraph n cID id → MaxDegLe G Δ →
    ∀ adv : Adversary V, Choice2 c Δ R T adv → ∀ x, adv.alive R x →
      (∀ u w, ReachIn G ({v | adv.alive (R + T) v} ∩ propSet G id lab adv R T x) u w →
        (storesToken G id lab adv R T (R + T) u x ↔ storesToken G id lab adv R T (R + T) w x)) ∧
      (∀ u w, adv.alive (R + T) u → adv.alive (R + T) w → u ∈ propSet G id lab adv R T x →
        w ∈ propSet G id lab adv R T x → G.Adj u w →
        (storesToken G id lab adv R T (R + T) u x ↔ storesToken G id lab adv R T (R + T) w x)) := by
  classical
  obtain ⟨C,ten⟩ := M10.checked; refine ⟨2*C+1,fun c hc V L _ n cID Δ R T hΔ hR G id lab hG deg a choice x hx => ?_⟩
  have hT : 1≤T := by
    rcases choice with ⟨_,rfl⟩|⟨f,hf,rfl,_⟩|⟨_,rfl⟩
    · have h := Finset.single_le_sum (f:=fun i => (Δ-1)^i) (fun _ _ => Nat.zero_le _) (show 0 ∈ Finset.range R by simp; omega); simp at h; exact Nat.mul_pos (by omega) h
    · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hR) hf
    · omega
  let U := propSet G id lab a R T x; let H := G.induce U; let ids (v : U) := id v.val; let X : Set U := {w | w.val=x}; let b := floodAdv a R U; let A := cutAt b T
  have ii : Function.Injective ids := hG.2.1.comp Subtype.val_injective
  have stand : StandingGraph n cID ids := ⟨(Fintype.card_le_of_injective _ Subtype.val_injective).trans hG.1,ii,fun w => hG.2.2 w.val⟩
  obtain ⟨sim,_,_,degree,diam,_,big,small⟩ := M12.checked n cID Δ R T hΔ hR hT G id lab hG deg a x hx
  have alive (w : U) : w ∈ A.survivors ↔ a.alive (R+T) w.val := (cutSurv b T w).trans (M12.shiftedLive a R U w T)
  have token (w : U) (hw : w ∈ A.survivors) : storesToken G id lab a R T (R+T) w.val x ↔ informed H ids X A T w := (sim T hT le_rfl w ((alive w).mp hw)).trans (cutFlood H ids X b T ii le_rfl w)
  have agree {u v} (reach : ReachIn G ({v | a.alive (R+T) v} ∩ U) u v) : storesToken G id lab a R T (R+T) u x ↔ storesToken G id lab a R T (R+T) v x := by
    obtain ⟨p,live⟩ := reach; let s : U := ⟨u,(live u p.start_mem_support).2⟩; let t : U := ⟨v,(live v p.end_mem_support).2⟩
    have al : s ∈ A.survivors := (alive s).mpr (live u p.start_mem_support).1; have bl : t ∈ A.survivors := (alive t).mpr (live v p.end_mem_support).1
    have path : ReachIn H A.survivors s t := by
      refine ⟨p.induce U (fun w hw => (live w hw).2),?_⟩; intro z hz; apply (alive z).mpr; apply (live z.val _).1; simpa using hz
    change storesToken G id lab a R T (R+T) s.val x ↔ storesToken G id lab a R T (R+T) t.val x; rw [token s al,token t bl]
    have use {k} (kt : k≤T) (alt : (informed H ids X A k s ∧ informed H ids X A k t) ∨ ∀ r, ¬informed H ids X A r s ∧ ¬informed H ids X A r t) : informed H ids X A T s ↔ informed H ids X A T t := by
      rcases alt with ⟨hs,ht⟩|no; exact iff_of_true (floodKeep H ids X A ii hs kt al) (floodKeep H ids X A ii ht kt bl); exact iff_of_false (no T).1 (no T).2
    have cardCase (le : U.ncard≤1+T) := use (k:=T) le_rfl ((M9.checked n cID H ids stand X A T (fun _ _ _ p hp => by have h := hp.length_lt; rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at le; omega)).2.1 s al t bl path)
    rcases choice with ⟨d,eq⟩|⟨f,hf,eq,fa⟩|⟨d,eq⟩
    · exact cardCase (eq ▸ big d)
    · have count : A.crashCount ≤ a.crashCount := by
        apply Set.ncard_le_ncard_of_injOn Subtype.val _ Subtype.val_injective.injOn; intro w hw ha; apply hw; change (cutAt b T).crashTime w = none; simp [cutAt,b,floodAdv,ha]
      have alt := (ten n cID H ids stand X Δ (2*R) f hΔ (by omega) hf degree (fun u v _ => H.ediam_le_iff.mp diam u v) A (count.trans fa)).2 s al t bl path
      apply use _ alt; rw [eq]; have h := Nat.mul_le_mul_right (Δ*R*f) (show 2*C≤c by omega); nlinarith only [h]
    · apply cardCase; rw [eq]; simpa [Nat.add_comm] using small d
  refine ⟨fun _ _ h => agree h,fun u v au av qu qv e => agree ⟨e.toWalk,by simpa using And.intro (And.intro au qu) (And.intro av qv)⟩⟩


end M13
section
variable {L : Type} (H : View L)
private theorem ballGrow (x r : ℕ) : H.ballSet x r ⊆ H.ballSet x (r+1) := fun _ h => Or.inl h
private theorem ballMono (x : ℕ) {i j : ℕ} (h : i ≤ j) : H.ballSet x i ⊆ H.ballSet x j := by
  induction j,h using Nat.le_induction with
  | base => rfl
  | succ k _ ih => exact ih.trans (ballGrow H x k)
private theorem selfBall {x : ℕ} (h : x ∈ H.nodes) (r : ℕ) : x ∈ H.ballSet x r := ballMono H x (Nat.zero_le r) ⟨rfl,h⟩
private theorem ballNodes (x k : ℕ) : H.ballSet x k ⊆ H.nodes := by
  induction k with
  | zero => rintro _ ⟨rfl,h⟩; exact h
  | succ k ih => rintro _ (h|h); exact ih h; exact h.1
private theorem neighborBall {x y : ℕ} (hx : x ∈ H.nodes) (e : s(x,y) ∈ H.edges) (r : ℕ) : H.ballSet y r ⊆ H.ballSet x (r+1) := by
  induction r with
  | zero => rintro z ⟨rfl,hz⟩; exact Or.inr ⟨hz,x,⟨rfl,hx⟩,e⟩
  | succ r ih =>
    rintro z (old|⟨hz,b,hb,edge⟩); exact Or.inl (ih old); exact Or.inr ⟨hz,b,ih hb,edge⟩
private theorem trimBall (S : Set ℕ) (x k : ℕ) (keep : H.ballSet x k ⊆ S) : (H.induce S).ballSet x k = H.ballSet x k := by
  induction k with
  | zero => ext z; change (z=x ∧ x ∈ H.nodes ∩ S) ↔ (z=x ∧ x ∈ H.nodes); exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,keep ⟨rfl,h.2⟩⟩⟩
  | succ k ih =>
    have small := (ballGrow H x k).trans keep
    simp only [View.ballSet,ih small]; ext z; constructor
    · rintro (h|⟨hz,b,hb,he⟩); exact Or.inl h; exact Or.inr ⟨hz.1,b,hb,he.1⟩
    · rintro (h|⟨hz,b,hb,he⟩); exact Or.inl h
      have sz := keep (Or.inr ⟨hz,b,hb,he⟩); exact Or.inr ⟨⟨hz,sz⟩,b,hb,he,by simpa using And.intro (small hb) sz⟩
private theorem doubleTrim {S T : Set ℕ} (ts : T ⊆ S) : (H.induce S).induce T = H.induce T := by
  unfold View.induce; congr 1
  · ext i; change ((_ ∧ _) ∧ _) ↔ _ ∧ _; exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,ts h.2⟩,h.2⟩⟩
  · ext e; change ((_ ∧ _) ∧ _) ↔ _ ∧ _; exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun i hi => ts (h.2 i hi)⟩,h.2⟩⟩
private theorem compareTrim {x y R : ℕ} (hr : 1 ≤ R) (hx : x ∈ H.nodes) (hy : y ∈ H.nodes) (edge : s(x,y) ∈ H.edges) :
    let U := H.induce (H.ballSet x R); let V := H.induce (H.ballSet y R)
    View.LabEq (U.induce (U.compSet R x y)) (V.induce (V.compSet R x y)) := by
  have k : R-1+1 = R := by omega
  have xx := ballMono H x (Nat.sub_le R 1); have yy := ballMono H y (Nat.sub_le R 1)
  have xy := neighborBall H hx edge (R-1); have yx := neighborBall H hy (by rw [Sym2.eq_swap]; exact edge : s(y,x) ∈ H.edges) (R-1)
  rw [k] at xy yx; dsimp only; simp only [View.compSet,trimBall H _ _ _ xx,trimBall H _ _ _ yy,trimBall H _ _ _ xy,trimBall H _ _ _ yx,
    doubleTrim H (Set.union_subset xx xy),doubleTrim H (Set.union_subset yx yy)]
  exact ⟨rfl,rfl,fun _ _ => rfl⟩
end

section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (H : View L) (U : Set V) (inj : Function.Injective id)
private abbrev induced (A : Set V) := (⊤ : G.Subgraph).induce A
variable (rep : Represents id lab H (induced G U))
include rep inj in
private theorem codedEdge {u v} : s(id u,id v) ∈ H.edges ↔ u ∈ U ∧ v ∈ U ∧ G.Adj u v := by
  rw [rep.2.1]; constructor
  · rintro ⟨e,he,eq⟩; have eq' : e = s(u,v) := Sym2.map.injective inj eq; subst e; exact he
  · intro h; exact ⟨s(u,v),h,rfl⟩
include rep inj in
private theorem repCut (S : Set ℕ) : Represents id lab (H.induce S) (induced G (U ∩ id ⁻¹' S)) := by
  refine ⟨?_,?_,fun v hv => rep.2.2 v hv.1⟩
  · ext k; change (k ∈ H.nodes ∧ k ∈ S) ↔ ∃ v ∈ U ∩ id ⁻¹' S, id v = k
    rw [rep.1]; constructor
    · rintro ⟨⟨v,hv,rfl⟩,hk⟩; exact ⟨v,⟨hv,hk⟩,rfl⟩
    · rintro ⟨v,⟨hv,hk⟩,rfl⟩; exact ⟨⟨v,hv,rfl⟩,hk⟩
  · ext e; constructor
    · rintro ⟨he,cut⟩; rw [rep.2.1] at he; obtain ⟨b,hb,rfl⟩ := he
      induction b using Sym2.inductionOn with
      | _ u v => exact ⟨s(u,v),⟨⟨hb.1,cut (id u) (by simp)⟩,⟨hb.2.1,cut (id v) (by simp)⟩,hb.2.2⟩,rfl⟩
    · rintro ⟨b,hb,rfl⟩; induction b using Sym2.inductionOn with
      | _ u v => exact ⟨(codedEdge G id lab H U inj rep).mpr ⟨hb.1.1,hb.2.1.1,hb.2.2⟩,by simpa using And.intro hb.1.2 hb.2.1.2⟩
include rep inj in
private theorem ballModel (v : V) (k : ℕ) : H.ballSet (id v) k = id '' ballIn G U v k := by
  induction k with
  | zero =>
    ext j; constructor
    · rintro ⟨rfl,hv⟩; rw [rep.1] at hv; obtain ⟨u,hu,eq⟩ := hv; have e := inj eq; subst u; exact ⟨v,⟨.nil,by simp,by simpa using hu⟩,rfl⟩
    · rintro ⟨w,⟨p,hp,inside⟩,rfl⟩; cases p with
      | nil => exact ⟨rfl,rep.1 ▸ Set.mem_image_of_mem _ (inside _ (by simp))⟩
      | cons => simp at hp
  | succ k ih =>
    ext j; constructor
    · rintro (old|⟨hj,b,hb,edge⟩)
      · rw [ih] at old; obtain ⟨z,⟨p,pl,mem⟩,rfl⟩ := old; exact ⟨z,⟨p,by omega,mem⟩,rfl⟩
      · rw [rep.1] at hj; obtain ⟨z,hz,rfl⟩ := hj; rw [ih] at hb; obtain ⟨u,⟨p,pl,mem⟩,rfl⟩ := hb
        obtain ⟨_,_,e⟩ := (codedEdge G id lab H U inj rep).mp edge
        exact ⟨z,⟨p.concat e,by simp; omega,by intro y hy; rw [SimpleGraph.Walk.support_concat,List.mem_append] at hy; rcases hy with h|h; exact mem y h; simpa [List.mem_singleton.mp h] using hz⟩,rfl⟩
    · rintro ⟨w,⟨p,pl,mem⟩,rfl⟩
      induction p using SimpleGraph.Walk.concatRec with
      | Hnil => exact Or.inl (selfBall H (rep.1 ▸ ⟨_,mem _ (by simp),rfl⟩) k)
      | Hconcat p e _ =>
        rw [SimpleGraph.Walk.support_concat] at mem; simp only [SimpleGraph.Walk.length_concat] at pl
        have old : ∀ z ∈ p.support, z ∈ U := fun z hz => mem z (List.mem_append_left _ hz)
        have h1 := old _ p.end_mem_support; have h2 := mem _ (List.mem_append_right _ (List.mem_singleton_self _))
        exact Or.inr ⟨rep.1 ▸ ⟨_,h2,rfl⟩,_,ih ▸ ⟨_,⟨p,by omega,old⟩,rfl⟩,(codedEdge G id lab H U inj rep).mpr ⟨h1,h2,e⟩⟩
end

section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (inj : Function.Injective id)
private def window (U : Set V) (u v : V) (R : ℕ) := ballIn G U u (R-1) ∪ ballIn G U v (R-1)
include inj in
private theorem windowRep (U : Set V) (H : View L) (rep : Represents id lab H (induced G U)) (u v : V) (R : ℕ) :
    Represents id lab (H.induce (H.compSet R (id u) (id v))) (induced G (window G U u v R)) := by
  have eq : H.compSet R (id u) (id v) = id '' window G U u v R := by simp only [View.compSet,window,Set.image_union,ballModel G id lab H U inj rep]
  have sub : window G U u v R ⊆ U := by rintro x (⟨p,_,mem⟩|⟨p,_,mem⟩) <;> exact mem x p.end_mem_support
  have cut := repCut G id lab H U inj rep (id '' window G U u v R); rw [eq]; simpa only [Set.preimage_image_eq _ inj,Set.inter_eq_right.mpr sub] using cut
private theorem sameRep {U : Set V} {A B : View L} (hA : Represents id lab A (induced G U)) (hB : Represents id lab B (induced G U)) : View.LabEq A B := by
  refine ⟨hA.1.trans hB.1.symm,hA.2.1.trans hB.2.1.symm,?_⟩
  intro k hk; rw [hA.1] at hk; obtain ⟨z,hz,rfl⟩ := hk; exact (hA.2.2 _ hz).trans (hB.2.2 _ hz).symm
end

theorem checked : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ {V L : Type} [Fintype V] (n cID Δ R T : ℕ), 2 ≤ Δ → 1 ≤ R →
    ∀ (G : SimpleGraph V) (id : V → ℕ) (lab : V → L), StandingGraph n cID id → MaxDegLe G Δ →
    ∀ adv : Adversary V, Choice2 c Δ R T adv →
    ∀ u v Hu Hv, G.Adj u v → outputAt G id lab (alg5 R T) adv (R + T) u = some Hu →
      outputAt G id lab (alg5 R T) adv (R + T) v = some Hv →
      View.LabEq (Hu.induce (Hu.compSet R (id u) (id v)))
        (Hv.induce (Hv.compSet R (id u) (id v))) := by
  classical
  obtain ⟨c₀,agree⟩ := M13.checked; refine ⟨max c₀ 1,fun c hc V L _ n cID Δ R T hd hr G id lab hg deg a choice u v A B e ha hb => ?_⟩
  let W v := {x | storesToken G id lab a R T (R+T) v x}; let alive := {x | a.alive R x}
  have source {j z x} (jt : j≤T) (h : storesToken G id lab a R T (R+j) z x) : x ∈ alive := by
    induction j generalizing z with
    | zero => obtain ⟨al,rfl⟩ := (M13.M12.tokStart G id lab a R T hg.2.1).mp h; exact al
    | succ j ih => rcases ((M13.M12.tokStep G id lab a R T hg.2.1 (by omega)).mp h).2 with old|⟨_,w,_,old⟩ <;> exact ih (by omega) old
  have share {s t} (as' : a.alive (R+T) s) (at' : a.alive (R+T) t) (edge : G.Adj s t) : window G (W s) s t R ⊆ window G (W t) s t R := by
    have asR := M13.M12.M8.aliveEarlier a as' (Nat.le_add_right ..); have atR := M13.M12.M8.aliveEarlier a at' (Nat.le_add_right ..)
    have lem := M13.M12.M8.checked n cID G id lab hg R a
    have one {z x} (ez : z=s ∨ z=t) (p : G.Walk z x) (le : p.length≤R-1) (inside : ∀ w ∈ p.support,w ∈ W s) : x ∈ ballIn G (W t) z (R-1) := by
      refine ⟨p,le,fun w hw => ?_⟩; let q := p.takeUntil w hw
      have mem : ∀ b ∈ q.support,b ∈ W s := fun b hb => inside b (p.support_takeUntil_subset_support hw hb)
      have live : ∀ b ∈ q.support,b ∈ alive := fun b hb => source (j:=T) le_rfl (mem b hb)
      have len : q.length ≤ R-1 := (p.length_takeUntil_le_length hw).trans le
      have near : w ∈ ballIn G alive t R := by
        rcases ez with rfl|rfl
        · exact ⟨.cons edge.symm q,by simp; omega,by simpa using And.intro (show t ∈ alive from atR) live⟩
        · exact ⟨q,by omega,live⟩
      have learned := (lem.1 t atR).1.1 near
      have hs : s ∈ propSet G id lab a R T w := (M13.M12.propKnown G id lab a R T hg.2.1 asR).mpr (M13.M12.tokKnown G id lab a R T hg.2.1 le_rfl (inside w hw))
      have ht := (M13.M12.propKnown G id lab a R T hg.2.1 atR).mpr learned
      exact ((agree c (le_trans (le_max_left ..) hc) n cID Δ R T hd hr G id lab hg deg a choice w (source (j:=T) le_rfl (inside w hw))).2 s t as' at' hs ht edge).mp (inside w hw)
    rintro x (⟨p,le,ins⟩|⟨p,le,ins⟩); exact Or.inl (one (Or.inl rfl) p le ins); exact Or.inr (one (Or.inr rfl) p le ins)
  obtain ⟨au,repA⟩ := M13.M12.outputTokens G id lab a R T hg.2.1 ha; obtain ⟨av,repB⟩ := M13.M12.outputTokens G id lab a R T hg.2.1 hb
  have eq := Set.Subset.antisymm (share au av e) (by simpa only [window,Set.union_comm (ballIn G _ v _)] using share av au e.symm)
  apply sameRep G id lab (windowRep G id lab hg.2.1 (W u) _ repA u v R); rw [eq]; exact windowRep G id lab hg.2.1 (W v) _ repB u v R


end M15
namespace M14
namespace M8
section
variable {V L O : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (P : NodeProgram L O) (a : Adversary V)
private theorem live_cfg (t : ℕ) (v : V) : (∃ s, config G id lab P a t v = some s) ↔ a.alive t v := by
  classical
  induction t with
  | zero => by_cases h : a.crashTime v = some 0
            · simp [config,h,Adversary.alive]
            · simp [config,h,Adversary.alive]; intro s hs; cases s <;> simp_all
  | succ t ih =>
    have step : a.alive (t+1) v ↔ a.crashTime v ≠ some (t+1) ∧ a.alive t v := by
      unfold Adversary.alive; constructor
      · intro h; exact ⟨fun e => (Nat.lt_irrefl _ (h _ e)),fun s hs => Nat.lt_trans (Nat.lt_succ_self _) (h _ hs)⟩
      · rintro ⟨ne,h⟩ s e; have := h s e; by_contra! hh; exact ne (by convert e using 2 <;> omega)
    rw [step,← ih]; by_cases h : a.crashTime v = some (t+1) <;> simp [config,h]
end

section
variable {W : Type} (H : SimpleGraph W) (id : W → ℕ) (X : Set W) (adv : Adversary W)
private theorem aliveEarlier {i j} {w : W} (h : adv.alive j w) (ij : i ≤ j) : adv.alive i w := fun s e => lt_of_le_of_lt ij (h s e)
end
section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (a : Adversary V) (t : ℕ)
private noncomputable abbrev cfg := gatherCfg G id lab a t
private def has (r : ℕ) (v : V) (σ : CrashLocal.ConsNbhd.Star L) := ∃ s, cfg G id lab a t r v = some s ∧ σ ∈ s.K
private theorem clock {r v s} (rt : r ≤ t) (h : cfg G id lab a t r v = some s) : s.round = r := by
  classical
  induction r generalizing s with
  | zero => unfold cfg gatherCfg config at h; split at h <;> simp_all [gather,gatherThen] <;> subst s <;> rfl
  | succ r ih =>
    change (if a.crashTime v = some (r+1) then none else (cfg G id lab a t r v).map _) = some s at h
    split at h
    · contradiction
    · cases hz : cfg G id lab a t r v with
      | none => rw [hz] at h; contradiction
      | some z => rw [hz] at h; injection h with h; subst s; have eq := ih (by omega) hz; simp [gather,gatherThen,eq,show r<t by omega]
private theorem initHas (v : V) (σ : CrashLocal.ConsNbhd.Star L) : has G id lab a t 0 v σ ↔ a.alive 0 v ∧ σ = starOf G id lab v := by
  classical
  unfold has cfg gatherCfg config; by_cases e : a.crashTime v = some 0
  · simp [e,Adversary.alive]
  · have live : a.alive 0 v := by intro s hs; cases s <;> simp_all
    simp [e,live,gather,gatherThen,starOf]
private def edgeOK (r : ℕ) (u v : V) := G.Adj u v ∧ (a.crashTime u = some r → a.delivered u v)
private theorem msgHas {r u v σ} (rt : r < t) :
    (∃ M : Set (CrashLocal.ConsNbhd.Star L), msgFrom G id (gather (L:=L) t) a (cfg G id lab a t r) (r+1) u v = some M ∧ σ ∈ M) ↔ edgeOK G a (r+1) u v ∧ has G id lab a t r u σ := by
  classical
  unfold msgFrom edgeOK has
  split
  next he =>
    cases hs : cfg G id lab a t r u with
    | none => simp [he.1,he.2,Option.map]
    | some s => simp [he.1,he.2,Option.map,gather,gatherThen,clock G id lab a t rt.le hs,rt]; exact fun _ => he.2
  next he => simp [he]
private theorem hasStep (inj : Function.Injective id) {r v σ} (rt : r<t) :
    has G id lab a t (r+1) v σ ↔ a.alive (r+1) v ∧ (has G id lab a t r v σ ∨ ∃ u, edgeOK G a (r+1) u v ∧ has G id lab a t r u σ) := by
  classical
  let c := cfg G id lab a t r
  have inb : (∃ (i : ℕ) (M : Set (CrashLocal.ConsNbhd.Star L)), inbox G id (gather t) a c (r+1) v i = some M ∧ σ ∈ M) ↔ ∃ u, edgeOK G a (r+1) u v ∧ has G id lab a t r u σ := by
    unfold inbox; constructor
    · rintro ⟨i,M,hi,hm⟩; split at hi
      next h => exact ⟨h.choose,(msgHas G id lab a t rt).mp ⟨M,hi,hm⟩⟩
      next => contradiction
    · rintro ⟨u,hu⟩; obtain ⟨M,hh,hm⟩ := (msgHas G id lab a t rt).mpr hu
      refine ⟨id u,M,?_,hm⟩; split
      next h => rwa [inj h.choose_spec]
      next h => exact (h ⟨_,rfl⟩).elim
  by_cases hv : a.alive (r+1) v
  · have ne : a.crashTime v ≠ some (r+1) := fun e => Nat.lt_irrefl _ (hv _ e)
    obtain ⟨s,hs⟩ := (live_cfg G id lab (gather t) a r v).mpr (aliveEarlier a hv (Nat.le_succ _)); change c v = some s at hs
    have current : has G id lab a t r v σ ↔ σ ∈ s.K := by unfold has; change (∃ z,c v = some z ∧ _) ↔ _; rw [hs]; exact ⟨fun ⟨_,e,h⟩ => Option.some.inj e ▸ h,fun h => ⟨_,rfl,h⟩⟩
    have nextCfg : cfg G id lab a t (r+1) v = some ((gather t).update s (inbox G id (gather t) a c (r+1) v)) := by change (if _ then none else (c v).map _) = _; simp [ne,hs]; rfl
    rw [← inb,current]; unfold has; simp [nextCfg,hv,gather,gatherThen,clock G id lab a t rt.le hs,rt]
  · exact ⟨fun ⟨s,hs,_⟩ => (hv ((live_cfg G id lab (gather t) a _ _).mp ⟨s,hs⟩)).elim,fun h => (hv h.1).elim⟩
end

section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (a : Adversary V) (t : ℕ) (inj : Function.Injective id)
include inj in
private theorem zeroStar {v x} : holdsStar G id lab a t 0 v x ↔ a.alive 0 v ∧ x=v := by
  change has _ _ _ _ _ _ _ _ ↔ _; rw [initHas]; constructor
  · rintro ⟨h,e⟩; exact ⟨h,inj (congrArg CrashLocal.ConsNbhd.Star.root e)⟩
  · rintro ⟨h,rfl⟩; exact ⟨h,rfl⟩
include inj in
private theorem keepStar {i k v x} (h : holdsStar G id lab a t i v x) (ik : i ≤ k) (kt : k ≤ t) (alive : a.alive k v) : holdsStar G id lab a t k v x := by
  induction k,ik using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact (hasStep G id lab a t inj (by omega)).mpr ⟨alive,Or.inl (ih (by omega) (aliveEarlier a alive (by omega)))⟩
include inj in
private theorem owns {k v} (kt : k ≤ t) (av : a.alive k v) : holdsStar G id lab a t k v v := keepStar G id lab a t inj ((zeroStar G id lab a t inj).mpr ⟨aliveEarlier a av (Nat.zero_le _),rfl⟩) (Nat.zero_le _) kt av
private theorem starLive {k v x} (h : holdsStar G id lab a t k v x) : a.alive k v := (live_cfg G id lab (gather t) a k v).mp ⟨_,h.choose_spec.1⟩
include inj in
private theorem deliverStar {k u v x} (kt : k<t) (e : edgeOK G a (k+1) u v) (hv : a.alive (k+1) v) (h : holdsStar G id lab a t k u x) : holdsStar G id lab a t (k+1) v x := (hasStep G id lab a t inj kt).mpr ⟨hv,Or.inr ⟨u,e,h⟩⟩
private theorem goodEdge {k u v} (e : G.Adj u v) (hu : a.alive k u) : edgeOK G a k u v := ⟨e,fun hh => (Nat.lt_irrefl _ (hu _ hh)).elim⟩
include inj in
private theorem chain {r v x} (rt : r ≤ t) (h : firstLearns G id lab a t r v x) :
    ∃ p : ℕ → V, p 0 = x ∧ p r = v ∧ (∀ i ≤ r, firstLearns G id lab a t i (p i) x) ∧
      (∀ i < r, G.Adj (p i) (p (i+1))) ∧ (∀ i, 1 ≤ i → i ≤ r → receivesStar G id lab a t i (p (i-1)) (p i) x) ∧
      ∀ i ≤ r, holdsStar G id lab a t r v (p i) := by
  induction r generalizing v with
  | zero =>
    obtain ⟨av,eq⟩ := (zeroStar G id lab a t inj).mp h.1; subst x
    refine ⟨fun _ => v,rfl,rfl,?_,by simp,by omega,?_⟩
    · intro i hi; obtain rfl : i=0 := by omega
      exact h
    · intro i _; exact h.1
  | succ r ih =>
    have lt : r<t := by omega
    obtain ⟨av,st⟩ := (hasStep G id lab a t inj lt).mp h.1
    obtain ⟨u,edge,hu⟩ := st.resolve_left (h.2 r (Nat.lt_succ_self _))
    have au := starLive G id lab a t hu
    have fu : firstLearns G id lab a t r u x := ⟨hu,fun j jr hj => h.2 (j+1) (by omega) (deliverStar G id lab a t inj (by omega) (goodEdge G a edge.1 (aliveEarlier a au jr)) (aliveEarlier a av (by omega)) hj)⟩
    obtain ⟨p,head,tail,first,adj,recs,known⟩ := ih lt.le fu
    let q i := if i ≤ r then p i else v
    have old i (hi : i≤r) : q i = p i := if_pos hi
    have last : q (r+1) = v := if_neg (by omega)
    have recV : receivesStar G id lab a t (r+1) u v x := ⟨edge.1,av,(msgHas G id lab a t lt).mpr ⟨edge,hu⟩⟩
    refine ⟨q,(old 0 (by omega)).trans head,last,?_,?_,?_,?_⟩
    · intro i hi; by_cases e : i≤r; rw [old i e]; exact first i e
      obtain rfl : i = r+1 := by omega
      rwa [last]
    · intro i hi; by_cases e : i<r; rw [old i e.le,old (i+1) e]; exact adj i e
      have eq : i=r := by omega
      subst i; rw [old r le_rfl,tail,last]; exact edge.1
    · intro i lo hi; by_cases e : i≤r; rw [old i e,old (i-1) (by omega)]; exact recs i lo e
      obtain rfl : i=r+1 := by omega
      simpa only [Nat.add_sub_cancel,last,old r le_rfl,tail] using recV
    · intro i hi; by_cases e : i≤r; rw [old i e]; exact deliverStar G id lab a t inj lt edge av (known i e)
      obtain rfl : i=r+1 := by omega
      rw [last]; exact owns G id lab a t inj rt av
end

section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (a : Adversary V) (t : ℕ) (inj : Function.Injective id)
include inj in
private theorem genuine {r v σ} (rt : r ≤ t) (h : has G id lab a t r v σ) : ∃ x, σ = starOf G id lab x := by
  induction r generalizing v with
  | zero => exact ⟨v,((initHas G id lab a t v σ).mp h).2⟩
  | succ r ih => rcases ((hasStep G id lab a t inj (by omega)).mp h).2 with old|⟨_,_,old⟩ <;> exact ih (by omega) old
include inj in
private theorem decode (v : V) (hv : a.alive t v) : Represents id lab (reconstruct (Kset G id lab a t v)) ((⊤ : G.Subgraph).induce (Qset G id lab a t v)) := by
  classical
  obtain ⟨s,hs⟩ := (live_cfg G id lab (gather t) a t v).mpr hv
  change gatherCfg G id lab a t t v = some s at hs
  let Q := Qset G id lab a t v
  have spec σ : has G id lab a t t v σ ↔ σ ∈ s.K := by
    unfold has cfg; rw [hs]; constructor
    · rintro ⟨z,e,h⟩; obtain rfl := Option.some.inj e; exact h
    · intro h; exact ⟨_,rfl,h⟩
  have image : s.K = starOf G id lab '' Q := by
    ext σ; constructor
    · intro h; obtain ⟨x,rfl⟩ := genuine G id lab a t inj le_rfl ((spec _).mpr h); exact ⟨x,(spec _).mpr h,rfl⟩
    · rintro ⟨x,h,rfl⟩; exact (spec _).mp h
  have keq : Kset G id lab a t v = starOf G id lab '' Q := by simpa [Kset,hs] using image
  rw [keq]; change Represents id lab (reconstruct (starOf G id lab '' Q)) ((⊤ : G.Subgraph).induce Q)
  refine ⟨?_,?_,?_⟩
  · ext j; constructor
    · rintro ⟨_,⟨u,hu,rfl⟩,e⟩; exact ⟨u,hu,e⟩
    · rintro ⟨u,hu,rfl⟩; exact ⟨_,⟨u,hu,rfl⟩,rfl⟩
  · ext e; constructor
    · rintro ⟨_,⟨u,hu,rfl⟩,_,⟨w,hw,rfl⟩,⟨j,hj,he⟩,rfl⟩
      have ej : j=w := inj he
      subst j
      exact ⟨s(u,w),⟨hu,hw,hj⟩,rfl⟩
    · rintro ⟨e,he,rfl⟩; induction e using Sym2.inductionOn with
      | _ u w => exact ⟨_,⟨u,he.1,rfl⟩,_,⟨w,he.2.1,rfl⟩,⟨w,he.2.2,rfl⟩,rfl⟩
  · intro u hu; unfold reconstruct; dsimp only; split
    next h =>
      obtain ⟨w,hw,eq⟩ := h.choose_spec.1
      have same : w=u := inj ((congrArg CrashLocal.ConsNbhd.Star.root eq).trans h.choose_spec.2)
      rw [← eq,same]; rfl
    next h => exact (h ⟨_,⟨u,hu,rfl⟩,rfl⟩).elim
end

private theorem pathWalk {V : Type} (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) (e : ∀ j<n, G.Adj (p j) (p (j+1))) :
    ∃ walk : G.Walk (p n) (p 0), walk.length = n ∧ ∀ z ∈ walk.support, ∃ i ≤ n, p i=z := by
  induction n with
  | zero => exact ⟨.nil,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨w,len,mem⟩ := ih (fun j hj => e j (by omega)); refine ⟨.cons (e n (by omega)).symm w,by simp [len],?_⟩
    intro z hz; rcases List.mem_cons.mp hz with eq|old
    · exact ⟨_,le_rfl,eq.symm⟩
    · obtain ⟨i,hi,rfl⟩ := mem z old; exact ⟨_,by omega,rfl⟩


theorem checked {V L : Type} [Fintype V] (n cID : ℕ) (G : SimpleGraph V)
    (id : V → ℕ) (lab : V → L) (hG : StandingGraph n cID id) (t : ℕ) (adv : Adversary V) :
    (∀ v, adv.alive t v →
      (ballIn G {w | adv.alive t w} v t ⊆ Qset G id lab adv t v ∧
        Qset G id lab adv t v ⊆ gBall G v t) ∧
      (∀ x r, r ≤ t → firstLearns G id lab adv t r v x →
        ∃ p : ℕ → V, p 0 = x ∧ p r = v ∧ Set.InjOn p (Set.Iic r) ∧
          (∀ i < r, G.Adj (p i) (p (i + 1))) ∧
          (∀ i, 1 ≤ i → i ≤ r → firstLearns G id lab adv t i (p i) x ∧
            receivesStar G id lab adv t i (p (i - 1)) (p i) x) ∧
          (∀ i ≤ r, p i ∈ Qset G id lab adv t v)) ∧
      (∀ x ∈ Qset G id lab adv t v, x ∈ ballIn G (Qset G id lab adv t v) v t)) ∧
    (∀ v x r, r ≤ t → firstLearns G id lab adv t r v x →
      ∃ p : ℕ → V, p 0 = x ∧ p r = v ∧ Set.InjOn p (Set.Iic r) ∧
        (∀ i < r, G.Adj (p i) (p (i + 1))) ∧
        (∀ i, 1 ≤ i → i ≤ r → firstLearns G id lab adv t i (p i) x ∧
          receivesStar G id lab adv t i (p (i - 1)) (p i) x)) ∧
    (∀ v, adv.alive t v →
      Represents id lab (reconstruct (Kset G id lab adv t v))
        ((⊤ : G.Subgraph).induce (Qset G id lab adv t v))) ∧
    ((∀ v, adv.crashTime v = none) → ∀ v, Qset G id lab adv t v = gBall G v t) := by
  classical
  have inj := hG.2.1
  let Q := Qset G id lab adv t
  have overlap {v x} (h : x ∈ ballIn G {w | adv.alive t w} v t) : x ∈ Q v := by
    obtain ⟨p,pt,live⟩ := h
    have go {v x} (w : G.Walk v x) (wt : w.length ≤ t) (alive : ∀ z ∈ w.support, adv.alive t z) : holdsStar G id lab adv t w.length v x := by
      induction w with
      | nil => exact owns G id lab adv t inj (Nat.zero_le _) (aliveEarlier _ (alive _ (by simp)) (Nat.zero_le _))
      | @cons v u x edge w ih =>
        have lt : w.length < t := by simpa using wt
        have au := alive u (by simp [w.start_mem_support]); have av := alive v (by simp)
        exact deliverStar G id lab adv t inj lt (goodEdge G adv edge.symm (aliveEarlier _ au lt)) (aliveEarlier _ av lt) (ih lt.le (fun z hz => alive z (by simp [hz])))
    exact keepStar G id lab adv t inj (go p pt live) pt le_rfl (live _ p.start_mem_support)
  have getsWalk {v x} (hv : adv.alive t v) (hx : x ∈ Q v) : x ∈ ballIn G (Q v) v t := by
    have ex : ∃ j, holdsStar G id lab adv t j v x := ⟨t,hx⟩
    have lim : Nat.find ex ≤ t := Nat.find_min' ex hx
    obtain ⟨p,head,tail,_,adj,_,known⟩ := chain G id lab adv t inj lim ⟨Nat.find_spec ex,fun i hi => Nat.find_min ex hi⟩
    obtain ⟨w,len,mem⟩ := pathWalk G p _ adj
    have res : p 0 ∈ ballIn G (Q v) (p (Nat.find ex)) t := by
      refine ⟨w,by simpa only [len] using lim,?_⟩; intro z hz; obtain ⟨i,hi,rfl⟩ := mem z hz
      exact keepStar G id lab adv t inj (known i hi) lim le_rfl hv
    simpa only [head,tail] using res
  have outer {v x} (hv : adv.alive t v) (hx : x ∈ Q v) : x ∈ gBall G v t := by
    obtain ⟨w,le,_⟩ := getsWalk hv hx; exact (G.edist_le w).trans (by exact_mod_cast le)
  have nodup {p : ℕ → V} {r x} (all : ∀ i≤r, firstLearns G id lab adv t i (p i) x) : Set.InjOn p (Set.Iic r) := by
    intro i hi j hj eq; have u := all i hi; have v := all j hj; rcases lt_trichotomy i j with lt|e|gt
    · exact (v.2 i lt (eq ▸ u.1)).elim
    · exact e
    · exact (u.2 j gt (eq.symm ▸ v.1)).elim
  refine ⟨?_,?_,fun v hv => decode G id lab adv t inj v hv,?_⟩
  · intro v hv; refine ⟨⟨fun _ hx => overlap hx,fun _ hx => outer hv hx⟩,?_,fun _ hx => getsWalk hv hx⟩
    intro x r rt h; obtain ⟨p,head,tail,first,adj,rec,known⟩ := chain G id lab adv t inj rt h
    exact ⟨p,head,tail,nodup first,adj,fun i il ir => ⟨first i ir,rec i il ir⟩,fun i hi => keepStar G id lab adv t inj (known i hi) rt le_rfl hv⟩
  · intro v x r rt h; obtain ⟨p,head,tail,first,adj,rec,_⟩ := chain G id lab adv t inj rt h
    exact ⟨p,head,tail,nodup first,adj,fun i il ir => ⟨first i ir,rec i il ir⟩⟩
  · intro safe v; have alive (z : V) : adv.alive t z := by intro s hs; simp [safe z] at hs
    ext x; constructor
    · exact outer (alive v)
    · intro hx; change G.edist v x ≤ (t:ℕ∞) at hx
      have ne : G.edist v x ≠ ⊤ := ne_top_of_le_ne_top (by simp) hx
      obtain ⟨w,eq⟩ := SimpleGraph.exists_walk_of_edist_ne_top ne
      exact overlap ⟨w,by rw [← eq] at hx; exact_mod_cast hx, fun z _ => alive z⟩


end M8
section
variable {V L Out : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (a : Adversary V) (t : ℕ) (fin : ℕ → Set (CrashLocal.ConsNbhd.Star L) → Out)
private theorem gatherAgree (r : ℕ) : config G id lab (gatherThen t fin) a r = gatherCfg G id lab a t r := by
  induction r with
  | zero => rfl
  | succ r ih => funext v; unfold gatherCfg; simp only [config,ih]; rfl
private theorem myID {r v s} (h : gatherCfg G id lab a t r v = some s) : s.me = id v := by
  classical
  induction r generalizing s with
  | zero => unfold gatherCfg config at h; split at h <;> simp_all [gather,gatherThen] <;> subst s <;> rfl
  | succ r ih =>
    change (if a.crashTime v = some (r+1) then none else (gatherCfg G id lab a t r v).map _) = some s at h
    split at h; · contradiction
    cases hz : gatherCfg G id lab a t r v with
    | none => rw [hz] at h; contradiction
    | some z => rw [hz] at h; injection h with he; subst s; have h := ih hz; dsimp [gather,gatherThen]; split <;> exact h
private theorem gatherResult {r v} (rt : r ≤ t) (alive : a.alive r v) : outputAt G id lab (gatherThen t fin) a r v =
    if r=t then some (fin (id v) (Kset G id lab a t v)) else none := by
  classical
  obtain ⟨s,hs⟩ := (M8.live_cfg G id lab (gather t) a r v).mpr alive
  change gatherCfg G id lab a t r v = some s at hs
  unfold outputAt; rw [gatherAgree,hs]; change (if s.round=t then some (fin s.me s.K) else none) = _
  rw [M8.clock G id lab a t rt hs,myID G id lab a t hs]; by_cases h : r=t; subst r; simp [Kset,hs]; simp [h]
end

section
variable {L : Type} (H : View L)
private theorem ballGrow (x r : ℕ) : H.ballSet x r ⊆ H.ballSet x (r+1) := fun _ h => Or.inl h
private theorem ballMono (x : ℕ) {i j : ℕ} (h : i ≤ j) : H.ballSet x i ⊆ H.ballSet x j := by
  induction j,h using Nat.le_induction with
  | base => rfl
  | succ k _ ih => exact ih.trans (ballGrow H x k)
private theorem selfBall {x : ℕ} (h : x ∈ H.nodes) (r : ℕ) : x ∈ H.ballSet x r := ballMono H x (Nat.zero_le r) ⟨rfl,h⟩
private theorem ballNodes (x k : ℕ) : H.ballSet x k ⊆ H.nodes := by
  induction k with
  | zero => rintro _ ⟨rfl,h⟩; exact h
  | succ k ih => rintro _ (h|h); exact ih h; exact h.1
private theorem neighborBall {x y : ℕ} (hx : x ∈ H.nodes) (e : s(x,y) ∈ H.edges) (r : ℕ) : H.ballSet y r ⊆ H.ballSet x (r+1) := by
  induction r with
  | zero => rintro z ⟨rfl,hz⟩; exact Or.inr ⟨hz,x,⟨rfl,hx⟩,e⟩
  | succ r ih =>
    rintro z (old|⟨hz,b,hb,edge⟩); exact Or.inl (ih old); exact Or.inr ⟨hz,b,ih hb,edge⟩
private theorem trimBall (S : Set ℕ) (x k : ℕ) (keep : H.ballSet x k ⊆ S) : (H.induce S).ballSet x k = H.ballSet x k := by
  induction k with
  | zero => ext z; change (z=x ∧ x ∈ H.nodes ∩ S) ↔ (z=x ∧ x ∈ H.nodes); exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,keep ⟨rfl,h.2⟩⟩⟩
  | succ k ih =>
    have small := (ballGrow H x k).trans keep
    simp only [View.ballSet,ih small]; ext z; constructor
    · rintro (h|⟨hz,b,hb,he⟩); exact Or.inl h; exact Or.inr ⟨hz.1,b,hb,he.1⟩
    · rintro (h|⟨hz,b,hb,he⟩); exact Or.inl h
      have sz := keep (Or.inr ⟨hz,b,hb,he⟩); exact Or.inr ⟨⟨hz,sz⟩,b,hb,he,by simpa using And.intro (small hb) sz⟩
private theorem doubleTrim {S T : Set ℕ} (ts : T ⊆ S) : (H.induce S).induce T = H.induce T := by
  unfold View.induce; congr 1
  · ext i; change ((_ ∧ _) ∧ _) ↔ _ ∧ _; exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,ts h.2⟩,h.2⟩⟩
  · ext e; change ((_ ∧ _) ∧ _) ↔ _ ∧ _; exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun i hi => ts (h.2 i hi)⟩,h.2⟩⟩
private theorem compareTrim {x y R : ℕ} (hr : 1 ≤ R) (hx : x ∈ H.nodes) (hy : y ∈ H.nodes) (edge : s(x,y) ∈ H.edges) :
    let U := H.induce (H.ballSet x R); let V := H.induce (H.ballSet y R)
    View.LabEq (U.induce (U.compSet R x y)) (V.induce (V.compSet R x y)) := by
  have k : R-1+1 = R := by omega
  have xx := ballMono H x (Nat.sub_le R 1); have yy := ballMono H y (Nat.sub_le R 1)
  have xy := neighborBall H hx edge (R-1); have yx := neighborBall H hy (by rw [Sym2.eq_swap]; exact edge : s(y,x) ∈ H.edges) (R-1)
  rw [k] at xy yx; dsimp only; simp only [View.compSet,trimBall H _ _ _ xx,trimBall H _ _ _ yy,trimBall H _ _ _ xy,trimBall H _ _ _ yx,
    doubleTrim H (Set.union_subset xx xy),doubleTrim H (Set.union_subset yx yy)]
  exact ⟨rfl,rfl,fun _ _ => rfl⟩
end

section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (H : View L) (U : Set V) (inj : Function.Injective id)
private abbrev induced (A : Set V) := (⊤ : G.Subgraph).induce A
variable (rep : Represents id lab H (induced G U))
include rep inj in
private theorem codedEdge {u v} : s(id u,id v) ∈ H.edges ↔ u ∈ U ∧ v ∈ U ∧ G.Adj u v := by
  rw [rep.2.1]; constructor
  · rintro ⟨e,he,eq⟩; have eq' : e = s(u,v) := Sym2.map.injective inj eq; subst e; exact he
  · intro h; exact ⟨s(u,v),h,rfl⟩
include rep inj in
private theorem repCut (S : Set ℕ) : Represents id lab (H.induce S) (induced G (U ∩ id ⁻¹' S)) := by
  refine ⟨?_,?_,fun v hv => rep.2.2 v hv.1⟩
  · ext k; change (k ∈ H.nodes ∧ k ∈ S) ↔ ∃ v ∈ U ∩ id ⁻¹' S, id v = k
    rw [rep.1]; constructor
    · rintro ⟨⟨v,hv,rfl⟩,hk⟩; exact ⟨v,⟨hv,hk⟩,rfl⟩
    · rintro ⟨v,⟨hv,hk⟩,rfl⟩; exact ⟨⟨v,hv,rfl⟩,hk⟩
  · ext e; constructor
    · rintro ⟨he,cut⟩; rw [rep.2.1] at he; obtain ⟨b,hb,rfl⟩ := he
      induction b using Sym2.inductionOn with
      | _ u v => exact ⟨s(u,v),⟨⟨hb.1,cut (id u) (by simp)⟩,⟨hb.2.1,cut (id v) (by simp)⟩,hb.2.2⟩,rfl⟩
    · rintro ⟨b,hb,rfl⟩; induction b using Sym2.inductionOn with
      | _ u v => exact ⟨(codedEdge G id lab H U inj rep).mpr ⟨hb.1.1,hb.2.1.1,hb.2.2⟩,by simpa using And.intro hb.1.2 hb.2.1.2⟩
include rep inj in
private theorem ballModel (v : V) (k : ℕ) : H.ballSet (id v) k = id '' ballIn G U v k := by
  induction k with
  | zero =>
    ext j; constructor
    · rintro ⟨rfl,hv⟩; rw [rep.1] at hv; obtain ⟨u,hu,eq⟩ := hv; have e := inj eq; subst u; exact ⟨v,⟨.nil,by simp,by simpa using hu⟩,rfl⟩
    · rintro ⟨w,⟨p,hp,inside⟩,rfl⟩; cases p with
      | nil => exact ⟨rfl,rep.1 ▸ Set.mem_image_of_mem _ (inside _ (by simp))⟩
      | cons => simp at hp
  | succ k ih =>
    ext j; constructor
    · rintro (old|⟨hj,b,hb,edge⟩)
      · rw [ih] at old; obtain ⟨z,⟨p,pl,mem⟩,rfl⟩ := old; exact ⟨z,⟨p,by omega,mem⟩,rfl⟩
      · rw [rep.1] at hj; obtain ⟨z,hz,rfl⟩ := hj; rw [ih] at hb; obtain ⟨u,⟨p,pl,mem⟩,rfl⟩ := hb
        obtain ⟨_,_,e⟩ := (codedEdge G id lab H U inj rep).mp edge
        exact ⟨z,⟨p.concat e,by simp; omega,by intro y hy; rw [SimpleGraph.Walk.support_concat,List.mem_append] at hy; rcases hy with h|h; exact mem y h; simpa [List.mem_singleton.mp h] using hz⟩,rfl⟩
    · rintro ⟨w,⟨p,pl,mem⟩,rfl⟩
      induction p using SimpleGraph.Walk.concatRec with
      | Hnil => exact Or.inl (selfBall H (rep.1 ▸ ⟨_,mem _ (by simp),rfl⟩) k)
      | Hconcat p e _ =>
        rw [SimpleGraph.Walk.support_concat] at mem; simp only [SimpleGraph.Walk.length_concat] at pl
        have old : ∀ z ∈ p.support, z ∈ U := fun z hz => mem z (List.mem_append_left _ hz)
        have h1 := old _ p.end_mem_support; have h2 := mem _ (List.mem_append_right _ (List.mem_singleton_self _))
        exact Or.inr ⟨rep.1 ▸ ⟨_,h2,rfl⟩,_,ih ▸ ⟨_,⟨p,by omega,old⟩,rfl⟩,(codedEdge G id lab H U inj rep).mpr ⟨h1,h2,e⟩⟩
end

section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (adv : Adversary V) (R T : ℕ)
private theorem rpTime {r v s} (rle : r ≤ R+T) (hs : alg5Cfg G id lab adv R T r v = some s) : s.round = r ∧ s.me = id v := by
  classical
  induction r generalizing s with
  | zero => unfold alg5Cfg config at hs; split at hs <;> simp_all [alg5] <;> subst s <;> simp
  | succ r ih =>
    change (if adv.crashTime v = some (r+1) then none else (alg5Cfg G id lab adv R T r v).map _) = some s at hs
    split at hs; · contradiction
    cases hh : alg5Cfg G id lab adv R T r v with
    | none => rw [hh] at hs; contradiction
    | some z =>
      rw [hh] at hs; injection hs with eq; subst s; have ⟨time,me⟩ := ih (by omega) hh
      simp [alg5,time,me,show r < R+T by omega]; split <;> simp [me,time]
private theorem rpFirst {v} (hv : adv.alive (R+T) v) : (∃ H, outputAt G id lab (alg5 R T) adv (R+T) v = some H) ∧ ∀ r < R+T, outputAt G id lab (alg5 R T) adv r v = none := by
  classical
  have one {r} (le : r ≤ R+T) : ∃ s, alg5Cfg G id lab adv R T r v = some s ∧ s.round=r := by
    obtain ⟨s,hs⟩ := (M8.live_cfg G id lab (alg5 R T) adv r v).mpr (M8.aliveEarlier adv hv le); exact ⟨s,hs,(rpTime G id lab adv R T le hs).1⟩
  constructor
  · obtain ⟨s,hs,eq⟩ := one le_rfl; unfold outputAt; change ∃ H, (alg5Cfg G id lab adv R T (R+T) v).bind _ = some H; rw [hs]; simp [alg5,eq]
  · intro r lt; obtain ⟨s,hs,eq⟩ := one lt.le; unfold outputAt; change (alg5Cfg G id lab adv R T r v).bind _ = none; rw [hs]; simp [alg5,eq,lt.ne]
end

section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (a : Adversary V) (t : ℕ) (inj : Function.Injective id)
include inj in
private theorem starsFromQ {v} (al : a.alive t v) : Kset G id lab a t v = starOf G id lab '' Qset G id lab a t v := by
  classical
  obtain ⟨s,hs⟩ := (M8.live_cfg G id lab (gather t) a t v).mpr al; change gatherCfg G id lab a t t v = some s at hs
  have eq (σ) : M8.has G id lab a t t v σ ↔ σ ∈ s.K := by unfold M8.has M8.cfg; rw [hs]; constructor; rintro ⟨z,e,h⟩; obtain rfl := Option.some.inj e; exact h; intro h; exact ⟨_,rfl,h⟩
  simp only [Kset,hs]; ext σ; constructor
  · intro h; obtain ⟨x,rfl⟩ := M8.genuine G id lab a t inj le_rfl ((eq _).mpr h); exact ⟨x,(eq _).mpr h,rfl⟩
  · rintro ⟨_,h,rfl⟩; exact (eq _).mp h
end

section
variable {V L O : Type} (G : SimpleGraph V) (id : V → ℕ) (a : Adversary V) (P : NodeProgram L O)
private theorem inboxWitness (inj : Function.Injective id) (c : V → Option P.State) (k : ℕ) (v : V) (ok : P.Msg → Prop) :
    (∃ b M, inbox G id P a c k v b = some M ∧ ok M) ↔ ∃ u, M8.edgeOK G a k u v ∧ ∃ s, c u = some s ∧ ok (P.send s (id v)) := by
  classical
  have msg u : (∃ M, msgFrom G id P a c k u v = some M ∧ ok M) ↔ M8.edgeOK G a k u v ∧ ∃ s, c u = some s ∧ ok (P.send s (id v)) := by
    unfold msgFrom M8.edgeOK; split
    next he => cases h : c u <;> simp [Option.map,he.1,he.2]; exact fun _ => he.2
    next he => simp [he]
  constructor
  · rintro ⟨b,M,hi,hm⟩; unfold inbox at hi; split at hi
    next h => exact ⟨h.choose,(msg _).mp ⟨M,hi,hm⟩⟩
    next => contradiction
  · rintro ⟨u,hu⟩; obtain ⟨M,hM,hm⟩ := (msg _).mpr hu; refine ⟨id u,M,?_,hm⟩; unfold inbox; split
    next ex => rwa [inj ex.choose_spec]
    next no => exact (no ⟨u,rfl⟩).elim
end
section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (a : Adversary V) (R T : ℕ) (inj : Function.Injective id)
private def pack (s : GatherState L) : RPState L := ⟨s.me,s.round,s.K,{s.me}⟩
include inj in
private theorem phaseI {r} (rt : r≤R) (v : V) : alg5Cfg G id lab a R T r v = (gatherCfg G id lab a R r v).map pack := by
  classical
  induction r generalizing v with
  | zero => unfold alg5Cfg gatherCfg config; split <;> rfl
  | succ r ih =>
    have lt : r<R := rt
    let c := alg5Cfg G id lab a R T r; let g := gatherCfg G id lab a R r
    have prev u : c u = (g u).map pack := ih lt.le u
    have received (σ : CrashLocal.ConsNbhd.Star L) : (∃ (b : ℕ) (M : Set (CrashLocal.ConsNbhd.Star L) × Set ℕ), inbox G id (alg5 R T) a c (r+1) v b = some M ∧ σ ∈ M.1) ↔ ∃ (b : ℕ) (M : Set (CrashLocal.ConsNbhd.Star L)), inbox G id (gather R) a g (r+1) v b = some M ∧ σ ∈ M := by
      refine (inboxWitness G id a (alg5 R T) inj c (r+1) v (fun M => σ ∈ M.1)).trans (Iff.trans ?_ (inboxWitness G id a (gather R) inj g (r+1) v (fun (M : Set (CrashLocal.ConsNbhd.Star L)) => σ ∈ M)).symm)
      apply exists_congr; intro u; apply and_congr_right; intro _; rw [prev]; cases he : g u with
      | none => simp [Option.map]
      | some s => have eq := M8.clock G id lab a R lt.le he; simp [Option.map,pack,alg5,gather,gatherThen,eq,lt]
    change (if a.crashTime v = some (r+1) then none else (c v).map _) = (if a.crashTime v = some (r+1) then none else (g v).map _).map pack
    split; · rfl
    rw [prev]; cases he : g v with
    | none => rfl
    | some s =>
      have eq := M8.clock G id lab a R lt.le he
      simp only [Option.map_some,Option.some.injEq]; dsimp [alg5,gather,gatherThen,pack]; simp only [eq,lt,if_true]; congr 1
      congr 1; ext σ; exact or_congr_right (received σ)
include inj in
private theorem fixedK {j v s} (jt : j ≤ T) (hs : alg5Cfg G id lab a R T (R+j) v = some s) : s.K = Kset G id lab a R v := by
  classical
  induction j generalizing s with
  | zero => rw [Nat.add_zero,phaseI G id lab a R T inj le_rfl] at hs; cases he : gatherCfg G id lab a R R v <;> simp [he,Option.map] at hs; subst s; simp [Kset,he,pack]
  | succ j ih =>
    change (if a.crashTime v = some (R+j+1) then none else (alg5Cfg G id lab a R T (R+j) v).map _) = some s at hs
    split at hs; · contradiction
    cases hz : alg5Cfg G id lab a R T (R+j) v with
    | none => rw [hz] at hs; contradiction
    | some z => rw [hz] at hs; injection hs with eq; subst s; have time := (rpTime G id lab a R T (by omega) hz).1
                dsimp [alg5]; simp only [time,show ¬R+j<R by omega,if_false,show R+j<R+T by omega,if_true]; exact ih (by omega) hz
private theorem phaseAlive {r v s} (hs : alg5Cfg G id lab a R T r v = some s) : a.alive r v := (M8.live_cfg G id lab (alg5 R T) a r v).mp ⟨_,hs⟩
include inj in
private theorem rootsAt {v x j s} (jt : j ≤ T) (hs : alg5Cfg G id lab a R T (R+j) v = some s) :
    (∃ σ ∈ s.K, σ.root = id x) ↔ x ∈ Qset G id lab a R v := by
  rw [fixedK G id lab a R T inj jt hs]; have hv := M8.aliveEarlier a (phaseAlive G id lab a R T hs) (Nat.le_add_right ..)
  rw [starsFromQ G id lab a R inj hv]; constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,eq⟩; have ex : u=x := inj eq; rwa [← ex]
  · intro h; exact ⟨_,⟨x,h,rfl⟩,rfl⟩
end

section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (a : Adversary V) (R T : ℕ) (inj : Function.Injective id)
private theorem tokLive {r u x} (h : storesToken G id lab a R T r u x) : a.alive r u := phaseAlive G id lab a R T h.choose_spec.1
include inj in
private theorem tokStart {v x} : storesToken G id lab a R T R v x ↔ a.alive R v ∧ v=x := by
  unfold storesToken; rw [phaseI G id lab a R T inj le_rfl]; cases hs : gatherCfg G id lab a R R v with
  | none => have no : ¬a.alive R v := by intro hv; obtain ⟨s,h⟩ := (M8.live_cfg G id lab (gather R) a R v).mpr hv; change gatherCfg G id lab a R R v = some s at h; simp [hs] at h
            simp [Option.map,no]
  | some s => have me := myID G id lab a R hs; have hv := (M8.live_cfg G id lab (gather R) a R v).mp ⟨_,hs⟩; simp [Option.map,pack,me,inj.eq_iff,hv,eq_comm]
include inj in
private theorem tokStep {j v x} (jt : j<T) : storesToken G id lab a R T (R+(j+1)) v x ↔ a.alive (R+(j+1)) v ∧ (storesToken G id lab a R T (R+j) v x ∨ x ∈ Qset G id lab a R v ∧ ∃ u, M8.edgeOK G a (R+(j+1)) u v ∧ storesToken G id lab a R T (R+j) u x) := by
  classical
  let c := alg5Cfg G id lab a R T (R+j)
  have received : (∃ (b : ℕ) (M : Set (CrashLocal.ConsNbhd.Star L) × Set ℕ), inbox G id (alg5 R T) a c (R+j+1) v b = some M ∧ id x ∈ M.2) ↔ ∃ u, M8.edgeOK G a (R+j+1) u v ∧ storesToken G id lab a R T (R+j) u x := by
    refine (inboxWitness G id a (alg5 R T) inj c (R+j+1) v (fun M => id x ∈ M.2)).trans ?_; apply exists_congr; intro u; apply and_congr_right; intro _
    unfold storesToken; change (∃ s, c u = some s ∧ _) ↔ (∃ s, c u = some s ∧ _); apply exists_congr; intro s; apply and_congr_right; intro hs; have eq := (rpTime G id lab a R T (by omega) hs).1; simp [alg5,eq,show ¬R+j<R by omega, show R+j<R+T by omega]
  by_cases hv : a.alive (R+j+1) v
  · have ne : a.crashTime v ≠ some (R+j+1) := fun h => Nat.lt_irrefl _ (hv _ h)
    obtain ⟨s,hs⟩ := (M8.live_cfg G id lab (alg5 R T) a (R+j) v).mpr (M8.aliveEarlier a hv (by omega)); change c v = some s at hs
    have eq := (rpTime G id lab a R T (by omega) hs).1
    have old : storesToken G id lab a R T (R+j) v x ↔ id x ∈ s.W := by unfold storesToken; change (∃ z, c v = some z ∧ _) ↔ _; rw [hs]; exact ⟨fun ⟨_,e,h⟩ => Option.some.inj e ▸ h,fun h => ⟨_,rfl,h⟩⟩
    have nex : alg5Cfg G id lab a R T (R+(j+1)) v = some ((alg5 R T).update s (inbox G id (alg5 R T) a c (R+j+1) v)) := by change (if _ then none else (c v).map _) = _; simp [ne,hs]; rfl
    rw [old]; erw [← received,← rootsAt G id lab a R T inj jt.le hs]; unfold storesToken; rw [nex]; simp [alg5,eq,show ¬R+j<R by omega,show R+j<R+T by omega]; exact fun _ => hv
  · exact ⟨fun h => (hv (tokLive G id lab a R T h)).elim,fun h => (hv h.1).elim⟩
include inj in
private theorem tokKeep {i j v x} (h : storesToken G id lab a R T (R+i) v x) (ij : i≤j) (jt : j≤T) (av : a.alive (R+j) v) : storesToken G id lab a R T (R+j) v x := by
  induction j,ij using Nat.le_induction with
  | base => exact h
  | succ j _ ih => exact (tokStep G id lab a R T inj (by omega)).mpr ⟨av,Or.inl (ih (by omega) (M8.aliveEarlier a av (by omega)))⟩
end

section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (a : Adversary V) (R T : ℕ) (inj : Function.Injective id)
include inj in
private theorem tokKnown {j v x} (jt : j≤T) (h : storesToken G id lab a R T (R+j) v x) : x ∈ Qset G id lab a R v := by
  induction j with
  | zero => rw [Nat.add_zero] at h; obtain ⟨al,eq⟩ := (tokStart G id lab a R T inj).mp h; subst x; exact M8.owns G id lab a R inj le_rfl al
  | succ j ih => rcases ((tokStep G id lab a R T inj (by omega)).mp h).2 with old|⟨hq,_⟩; exact ih (by omega) old; exact hq
include inj in
private theorem outputTokens {v H} (h : outputAt G id lab (alg5 R T) a (R+T) v = some H) :
    a.alive (R+T) v ∧ Represents id lab H (induced G {x | storesToken G id lab a R T (R+T) v x}) := by
  classical
  unfold outputAt at h; change (alg5Cfg G id lab a R T (R+T) v).bind _ = some H at h
  cases hs : alg5Cfg G id lab a R T (R+T) v with
  | none => rw [hs] at h; contradiction
  | some s =>
    have alive := phaseAlive G id lab a R T hs
    have ar := M8.aliveEarlier a alive (Nat.le_add_right ..)
    have eq := (rpTime G id lab a R T le_rfl hs).1
    rw [hs] at h; change (if s.round=R+T then some _ else none) = some H at h; rw [if_pos eq] at h; injection h with hh; subst H
    have tokens x : storesToken G id lab a R T (R+T) v x ↔ id x ∈ s.W := by unfold storesToken; rw [hs]; constructor; rintro ⟨_,e,h⟩; obtain rfl := Option.some.inj e; exact h; intro h; exact ⟨_,rfl,h⟩
    have same : Qset G id lab a R v ∩ id ⁻¹' s.W = {x | storesToken G id lab a R T (R+T) v x} := by
      ext x; exact ⟨fun h => (tokens x).mpr h.2,fun h => ⟨tokKnown G id lab a R T inj le_rfl h,(tokens x).mp h⟩⟩
    refine ⟨alive,?_⟩; rw [fixedK G id lab a R T inj le_rfl hs,← same]; exact repCut G id lab _ _ inj (M8.decode G id lab a R inj v ar) s.W
include inj in
private theorem ownToken {j v} (jt : j≤T) (av : a.alive (R+j) v) : storesToken G id lab a R T (R+j) v v := by
  have h := (tokStart G id lab a R T inj (v:=v) (x:=v)).mpr ⟨M8.aliveEarlier a av (Nat.le_add_right ..),rfl⟩
  exact tokKeep G id lab a R T inj (i:=0) h (Nat.zero_le _) jt av
end

theorem checked {V L : Type} [Fintype V] (n cID Δ R T : ℕ) (hΔ : 2 ≤ Δ)
    (hR : 1 ≤ R) (hT : 1 ≤ T) (G : SimpleGraph V) (id : V → ℕ) (lab : V → L)
    (hG : StandingGraph n cID id) (hdeg : MaxDegLe G Δ) (adv : Adversary V) :
    (∀ v H, outputAt G id lab (alg5 R T) adv (R + T) v = some H →
      ∃ U : Set V, Represents id lab H ((⊤ : G.Subgraph).induce U) ∧ v ∈ U ∧ U ⊆ gBall G v R) ∧
    (∀ u v Hu Hv, G.Adj u v → outputAt G id lab (alg5 R T) adv (R + T) u = some Hu →
      outputAt G id lab (alg5 R T) adv (R + T) v = some Hv →
      s(id u, id v) ∈ Hu.edges ∧ s(id u, id v) ∈ Hv.edges) := by
  classical
  let W v := {x | storesToken G id lab adv R T (R+T) v x}
  have gatherOk := M8.checked n cID G id lab hG R adv
  have out {v H} (ho : outputAt G id lab (alg5 R T) adv (R+T) v = some H) := outputTokens G id lab adv R T hG.2.1 ho
  constructor
  · intro v H ho; obtain ⟨alive,rep⟩ := out ho; refine ⟨W v,rep,ownToken G id lab adv R T hG.2.1 le_rfl alive,?_⟩
    intro x hx; exact (gatherOk.1 _ (M8.aliveEarlier adv alive (Nat.le_add_right ..))).1.2 (tokKnown G id lab adv R T hG.2.1 le_rfl hx)
  · have ed {u v A B} (adj : G.Adj u v) (ha : outputAt G id lab (alg5 R T) adv (R+T) u = some A) (hb : outputAt G id lab (alg5 R T) adv (R+T) v = some B) : s(id u,id v) ∈ A.edges := by
      obtain ⟨au,rep⟩ := out ha; have av := (out hb).1
      have qu : v ∈ Qset G id lab adv R u := (gatherOk.1 _ (M8.aliveEarlier adv au (Nat.le_add_right ..))).1.1 ⟨adj.toWalk,by simpa using hR,by simpa using And.intro (M8.aliveEarlier adv au (Nat.le_add_right ..)) (M8.aliveEarlier adv av (Nat.le_add_right ..))⟩
      have av' : adv.alive (R+1) v := M8.aliveEarlier adv av (by omega)
      have first := (tokStep G id lab adv R T hG.2.1 (j:=0) (v:=u) (x:=v) (by omega)).mpr ⟨M8.aliveEarlier adv au (by omega),Or.inr ⟨qu,v,M8.goodEdge G adv adj.symm av',ownToken G id lab adv R T hG.2.1 (j:=0) (by omega) (M8.aliveEarlier adv av (by omega))⟩⟩
      exact (codedEdge G id lab A (W u) hG.2.1 rep).mpr ⟨ownToken G id lab adv R T hG.2.1 le_rfl au,tokKeep G id lab adv R T hG.2.1 (i:=1) first hT le_rfl au,adj⟩
    intro u v A B e ha hb; exact ⟨ed e ha hb,by rw [Sym2.eq_swap]; exact ed e.symm hb ha⟩


end M14
namespace M16
namespace M8
section
variable {V L O : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (P : NodeProgram L O) (a : Adversary V)
private theorem live_cfg (t : ℕ) (v : V) : (∃ s, config G id lab P a t v = some s) ↔ a.alive t v := by
  classical
  induction t with
  | zero => by_cases h : a.crashTime v = some 0
            · simp [config,h,Adversary.alive]
            · simp [config,h,Adversary.alive]; intro s hs; cases s <;> simp_all
  | succ t ih =>
    have step : a.alive (t+1) v ↔ a.crashTime v ≠ some (t+1) ∧ a.alive t v := by
      unfold Adversary.alive; constructor
      · intro h; exact ⟨fun e => (Nat.lt_irrefl _ (h _ e)),fun s hs => Nat.lt_trans (Nat.lt_succ_self _) (h _ hs)⟩
      · rintro ⟨ne,h⟩ s e; have := h s e; by_contra! hh; exact ne (by convert e using 2 <;> omega)
    rw [step,← ih]; by_cases h : a.crashTime v = some (t+1) <;> simp [config,h]
end

section
variable {W : Type} (H : SimpleGraph W) (id : W → ℕ) (X : Set W) (adv : Adversary W)
private theorem aliveEarlier {i j} {w : W} (h : adv.alive j w) (ij : i ≤ j) : adv.alive i w := fun s e => lt_of_le_of_lt ij (h s e)
end
section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (a : Adversary V) (t : ℕ)
private noncomputable abbrev cfg := gatherCfg G id lab a t
private def has (r : ℕ) (v : V) (σ : CrashLocal.ConsNbhd.Star L) := ∃ s, cfg G id lab a t r v = some s ∧ σ ∈ s.K
private theorem clock {r v s} (rt : r ≤ t) (h : cfg G id lab a t r v = some s) : s.round = r := by
  classical
  induction r generalizing s with
  | zero => unfold cfg gatherCfg config at h; split at h <;> simp_all [gather,gatherThen] <;> subst s <;> rfl
  | succ r ih =>
    change (if a.crashTime v = some (r+1) then none else (cfg G id lab a t r v).map _) = some s at h
    split at h
    · contradiction
    · cases hz : cfg G id lab a t r v with
      | none => rw [hz] at h; contradiction
      | some z => rw [hz] at h; injection h with h; subst s; have eq := ih (by omega) hz; simp [gather,gatherThen,eq,show r<t by omega]
private theorem initHas (v : V) (σ : CrashLocal.ConsNbhd.Star L) : has G id lab a t 0 v σ ↔ a.alive 0 v ∧ σ = starOf G id lab v := by
  classical
  unfold has cfg gatherCfg config; by_cases e : a.crashTime v = some 0
  · simp [e,Adversary.alive]
  · have live : a.alive 0 v := by intro s hs; cases s <;> simp_all
    simp [e,live,gather,gatherThen,starOf]
private def edgeOK (r : ℕ) (u v : V) := G.Adj u v ∧ (a.crashTime u = some r → a.delivered u v)
private theorem msgHas {r u v σ} (rt : r < t) :
    (∃ M : Set (CrashLocal.ConsNbhd.Star L), msgFrom G id (gather (L:=L) t) a (cfg G id lab a t r) (r+1) u v = some M ∧ σ ∈ M) ↔ edgeOK G a (r+1) u v ∧ has G id lab a t r u σ := by
  classical
  unfold msgFrom edgeOK has
  split
  next he =>
    cases hs : cfg G id lab a t r u with
    | none => simp [he.1,he.2,Option.map]
    | some s => simp [he.1,he.2,Option.map,gather,gatherThen,clock G id lab a t rt.le hs,rt]; exact fun _ => he.2
  next he => simp [he]
private theorem hasStep (inj : Function.Injective id) {r v σ} (rt : r<t) :
    has G id lab a t (r+1) v σ ↔ a.alive (r+1) v ∧ (has G id lab a t r v σ ∨ ∃ u, edgeOK G a (r+1) u v ∧ has G id lab a t r u σ) := by
  classical
  let c := cfg G id lab a t r
  have inb : (∃ (i : ℕ) (M : Set (CrashLocal.ConsNbhd.Star L)), inbox G id (gather t) a c (r+1) v i = some M ∧ σ ∈ M) ↔ ∃ u, edgeOK G a (r+1) u v ∧ has G id lab a t r u σ := by
    unfold inbox; constructor
    · rintro ⟨i,M,hi,hm⟩; split at hi
      next h => exact ⟨h.choose,(msgHas G id lab a t rt).mp ⟨M,hi,hm⟩⟩
      next => contradiction
    · rintro ⟨u,hu⟩; obtain ⟨M,hh,hm⟩ := (msgHas G id lab a t rt).mpr hu
      refine ⟨id u,M,?_,hm⟩; split
      next h => rwa [inj h.choose_spec]
      next h => exact (h ⟨_,rfl⟩).elim
  by_cases hv : a.alive (r+1) v
  · have ne : a.crashTime v ≠ some (r+1) := fun e => Nat.lt_irrefl _ (hv _ e)
    obtain ⟨s,hs⟩ := (live_cfg G id lab (gather t) a r v).mpr (aliveEarlier a hv (Nat.le_succ _)); change c v = some s at hs
    have current : has G id lab a t r v σ ↔ σ ∈ s.K := by unfold has; change (∃ z,c v = some z ∧ _) ↔ _; rw [hs]; exact ⟨fun ⟨_,e,h⟩ => Option.some.inj e ▸ h,fun h => ⟨_,rfl,h⟩⟩
    have nextCfg : cfg G id lab a t (r+1) v = some ((gather t).update s (inbox G id (gather t) a c (r+1) v)) := by change (if _ then none else (c v).map _) = _; simp [ne,hs]; rfl
    rw [← inb,current]; unfold has; simp [nextCfg,hv,gather,gatherThen,clock G id lab a t rt.le hs,rt]
  · exact ⟨fun ⟨s,hs,_⟩ => (hv ((live_cfg G id lab (gather t) a _ _).mp ⟨s,hs⟩)).elim,fun h => (hv h.1).elim⟩
end

section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (a : Adversary V) (t : ℕ) (inj : Function.Injective id)
include inj in
private theorem zeroStar {v x} : holdsStar G id lab a t 0 v x ↔ a.alive 0 v ∧ x=v := by
  change has _ _ _ _ _ _ _ _ ↔ _; rw [initHas]; constructor
  · rintro ⟨h,e⟩; exact ⟨h,inj (congrArg CrashLocal.ConsNbhd.Star.root e)⟩
  · rintro ⟨h,rfl⟩; exact ⟨h,rfl⟩
include inj in
private theorem keepStar {i k v x} (h : holdsStar G id lab a t i v x) (ik : i ≤ k) (kt : k ≤ t) (alive : a.alive k v) : holdsStar G id lab a t k v x := by
  induction k,ik using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact (hasStep G id lab a t inj (by omega)).mpr ⟨alive,Or.inl (ih (by omega) (aliveEarlier a alive (by omega)))⟩
include inj in
private theorem owns {k v} (kt : k ≤ t) (av : a.alive k v) : holdsStar G id lab a t k v v := keepStar G id lab a t inj ((zeroStar G id lab a t inj).mpr ⟨aliveEarlier a av (Nat.zero_le _),rfl⟩) (Nat.zero_le _) kt av
private theorem starLive {k v x} (h : holdsStar G id lab a t k v x) : a.alive k v := (live_cfg G id lab (gather t) a k v).mp ⟨_,h.choose_spec.1⟩
include inj in
private theorem deliverStar {k u v x} (kt : k<t) (e : edgeOK G a (k+1) u v) (hv : a.alive (k+1) v) (h : holdsStar G id lab a t k u x) : holdsStar G id lab a t (k+1) v x := (hasStep G id lab a t inj kt).mpr ⟨hv,Or.inr ⟨u,e,h⟩⟩
private theorem goodEdge {k u v} (e : G.Adj u v) (hu : a.alive k u) : edgeOK G a k u v := ⟨e,fun hh => (Nat.lt_irrefl _ (hu _ hh)).elim⟩
include inj in
private theorem chain {r v x} (rt : r ≤ t) (h : firstLearns G id lab a t r v x) :
    ∃ p : ℕ → V, p 0 = x ∧ p r = v ∧ (∀ i ≤ r, firstLearns G id lab a t i (p i) x) ∧
      (∀ i < r, G.Adj (p i) (p (i+1))) ∧ (∀ i, 1 ≤ i → i ≤ r → receivesStar G id lab a t i (p (i-1)) (p i) x) ∧
      ∀ i ≤ r, holdsStar G id lab a t r v (p i) := by
  induction r generalizing v with
  | zero =>
    obtain ⟨av,eq⟩ := (zeroStar G id lab a t inj).mp h.1; subst x
    refine ⟨fun _ => v,rfl,rfl,?_,by simp,by omega,?_⟩
    · intro i hi; obtain rfl : i=0 := by omega
      exact h
    · intro i _; exact h.1
  | succ r ih =>
    have lt : r<t := by omega
    obtain ⟨av,st⟩ := (hasStep G id lab a t inj lt).mp h.1
    obtain ⟨u,edge,hu⟩ := st.resolve_left (h.2 r (Nat.lt_succ_self _))
    have au := starLive G id lab a t hu
    have fu : firstLearns G id lab a t r u x := ⟨hu,fun j jr hj => h.2 (j+1) (by omega) (deliverStar G id lab a t inj (by omega) (goodEdge G a edge.1 (aliveEarlier a au jr)) (aliveEarlier a av (by omega)) hj)⟩
    obtain ⟨p,head,tail,first,adj,recs,known⟩ := ih lt.le fu
    let q i := if i ≤ r then p i else v
    have old i (hi : i≤r) : q i = p i := if_pos hi
    have last : q (r+1) = v := if_neg (by omega)
    have recV : receivesStar G id lab a t (r+1) u v x := ⟨edge.1,av,(msgHas G id lab a t lt).mpr ⟨edge,hu⟩⟩
    refine ⟨q,(old 0 (by omega)).trans head,last,?_,?_,?_,?_⟩
    · intro i hi; by_cases e : i≤r; rw [old i e]; exact first i e
      obtain rfl : i = r+1 := by omega
      rwa [last]
    · intro i hi; by_cases e : i<r; rw [old i e.le,old (i+1) e]; exact adj i e
      have eq : i=r := by omega
      subst i; rw [old r le_rfl,tail,last]; exact edge.1
    · intro i lo hi; by_cases e : i≤r; rw [old i e,old (i-1) (by omega)]; exact recs i lo e
      obtain rfl : i=r+1 := by omega
      simpa only [Nat.add_sub_cancel,last,old r le_rfl,tail] using recV
    · intro i hi; by_cases e : i≤r; rw [old i e]; exact deliverStar G id lab a t inj lt edge av (known i e)
      obtain rfl : i=r+1 := by omega
      rw [last]; exact owns G id lab a t inj rt av
end

section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (a : Adversary V) (t : ℕ) (inj : Function.Injective id)
include inj in
private theorem genuine {r v σ} (rt : r ≤ t) (h : has G id lab a t r v σ) : ∃ x, σ = starOf G id lab x := by
  induction r generalizing v with
  | zero => exact ⟨v,((initHas G id lab a t v σ).mp h).2⟩
  | succ r ih => rcases ((hasStep G id lab a t inj (by omega)).mp h).2 with old|⟨_,_,old⟩ <;> exact ih (by omega) old
include inj in
private theorem decode (v : V) (hv : a.alive t v) : Represents id lab (reconstruct (Kset G id lab a t v)) ((⊤ : G.Subgraph).induce (Qset G id lab a t v)) := by
  classical
  obtain ⟨s,hs⟩ := (live_cfg G id lab (gather t) a t v).mpr hv
  change gatherCfg G id lab a t t v = some s at hs
  let Q := Qset G id lab a t v
  have spec σ : has G id lab a t t v σ ↔ σ ∈ s.K := by
    unfold has cfg; rw [hs]; constructor
    · rintro ⟨z,e,h⟩; obtain rfl := Option.some.inj e; exact h
    · intro h; exact ⟨_,rfl,h⟩
  have image : s.K = starOf G id lab '' Q := by
    ext σ; constructor
    · intro h; obtain ⟨x,rfl⟩ := genuine G id lab a t inj le_rfl ((spec _).mpr h); exact ⟨x,(spec _).mpr h,rfl⟩
    · rintro ⟨x,h,rfl⟩; exact (spec _).mp h
  have keq : Kset G id lab a t v = starOf G id lab '' Q := by simpa [Kset,hs] using image
  rw [keq]; change Represents id lab (reconstruct (starOf G id lab '' Q)) ((⊤ : G.Subgraph).induce Q)
  refine ⟨?_,?_,?_⟩
  · ext j; constructor
    · rintro ⟨_,⟨u,hu,rfl⟩,e⟩; exact ⟨u,hu,e⟩
    · rintro ⟨u,hu,rfl⟩; exact ⟨_,⟨u,hu,rfl⟩,rfl⟩
  · ext e; constructor
    · rintro ⟨_,⟨u,hu,rfl⟩,_,⟨w,hw,rfl⟩,⟨j,hj,he⟩,rfl⟩
      have ej : j=w := inj he
      subst j
      exact ⟨s(u,w),⟨hu,hw,hj⟩,rfl⟩
    · rintro ⟨e,he,rfl⟩; induction e using Sym2.inductionOn with
      | _ u w => exact ⟨_,⟨u,he.1,rfl⟩,_,⟨w,he.2.1,rfl⟩,⟨w,he.2.2,rfl⟩,rfl⟩
  · intro u hu; unfold reconstruct; dsimp only; split
    next h =>
      obtain ⟨w,hw,eq⟩ := h.choose_spec.1
      have same : w=u := inj ((congrArg CrashLocal.ConsNbhd.Star.root eq).trans h.choose_spec.2)
      rw [← eq,same]; rfl
    next h => exact (h ⟨_,⟨u,hu,rfl⟩,rfl⟩).elim
end

private theorem pathWalk {V : Type} (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) (e : ∀ j<n, G.Adj (p j) (p (j+1))) :
    ∃ walk : G.Walk (p n) (p 0), walk.length = n ∧ ∀ z ∈ walk.support, ∃ i ≤ n, p i=z := by
  induction n with
  | zero => exact ⟨.nil,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨w,len,mem⟩ := ih (fun j hj => e j (by omega)); refine ⟨.cons (e n (by omega)).symm w,by simp [len],?_⟩
    intro z hz; rcases List.mem_cons.mp hz with eq|old
    · exact ⟨_,le_rfl,eq.symm⟩
    · obtain ⟨i,hi,rfl⟩ := mem z old; exact ⟨_,by omega,rfl⟩


theorem checked {V L : Type} [Fintype V] (n cID : ℕ) (G : SimpleGraph V)
    (id : V → ℕ) (lab : V → L) (hG : StandingGraph n cID id) (t : ℕ) (adv : Adversary V) :
    (∀ v, adv.alive t v →
      (ballIn G {w | adv.alive t w} v t ⊆ Qset G id lab adv t v ∧
        Qset G id lab adv t v ⊆ gBall G v t) ∧
      (∀ x r, r ≤ t → firstLearns G id lab adv t r v x →
        ∃ p : ℕ → V, p 0 = x ∧ p r = v ∧ Set.InjOn p (Set.Iic r) ∧
          (∀ i < r, G.Adj (p i) (p (i + 1))) ∧
          (∀ i, 1 ≤ i → i ≤ r → firstLearns G id lab adv t i (p i) x ∧
            receivesStar G id lab adv t i (p (i - 1)) (p i) x) ∧
          (∀ i ≤ r, p i ∈ Qset G id lab adv t v)) ∧
      (∀ x ∈ Qset G id lab adv t v, x ∈ ballIn G (Qset G id lab adv t v) v t)) ∧
    (∀ v x r, r ≤ t → firstLearns G id lab adv t r v x →
      ∃ p : ℕ → V, p 0 = x ∧ p r = v ∧ Set.InjOn p (Set.Iic r) ∧
        (∀ i < r, G.Adj (p i) (p (i + 1))) ∧
        (∀ i, 1 ≤ i → i ≤ r → firstLearns G id lab adv t i (p i) x ∧
          receivesStar G id lab adv t i (p (i - 1)) (p i) x)) ∧
    (∀ v, adv.alive t v →
      Represents id lab (reconstruct (Kset G id lab adv t v))
        ((⊤ : G.Subgraph).induce (Qset G id lab adv t v))) ∧
    ((∀ v, adv.crashTime v = none) → ∀ v, Qset G id lab adv t v = gBall G v t) := by
  classical
  have inj := hG.2.1
  let Q := Qset G id lab adv t
  have overlap {v x} (h : x ∈ ballIn G {w | adv.alive t w} v t) : x ∈ Q v := by
    obtain ⟨p,pt,live⟩ := h
    have go {v x} (w : G.Walk v x) (wt : w.length ≤ t) (alive : ∀ z ∈ w.support, adv.alive t z) : holdsStar G id lab adv t w.length v x := by
      induction w with
      | nil => exact owns G id lab adv t inj (Nat.zero_le _) (aliveEarlier _ (alive _ (by simp)) (Nat.zero_le _))
      | @cons v u x edge w ih =>
        have lt : w.length < t := by simpa using wt
        have au := alive u (by simp [w.start_mem_support]); have av := alive v (by simp)
        exact deliverStar G id lab adv t inj lt (goodEdge G adv edge.symm (aliveEarlier _ au lt)) (aliveEarlier _ av lt) (ih lt.le (fun z hz => alive z (by simp [hz])))
    exact keepStar G id lab adv t inj (go p pt live) pt le_rfl (live _ p.start_mem_support)
  have getsWalk {v x} (hv : adv.alive t v) (hx : x ∈ Q v) : x ∈ ballIn G (Q v) v t := by
    have ex : ∃ j, holdsStar G id lab adv t j v x := ⟨t,hx⟩
    have lim : Nat.find ex ≤ t := Nat.find_min' ex hx
    obtain ⟨p,head,tail,_,adj,_,known⟩ := chain G id lab adv t inj lim ⟨Nat.find_spec ex,fun i hi => Nat.find_min ex hi⟩
    obtain ⟨w,len,mem⟩ := pathWalk G p _ adj
    have res : p 0 ∈ ballIn G (Q v) (p (Nat.find ex)) t := by
      refine ⟨w,by simpa only [len] using lim,?_⟩; intro z hz; obtain ⟨i,hi,rfl⟩ := mem z hz
      exact keepStar G id lab adv t inj (known i hi) lim le_rfl hv
    simpa only [head,tail] using res
  have outer {v x} (hv : adv.alive t v) (hx : x ∈ Q v) : x ∈ gBall G v t := by
    obtain ⟨w,le,_⟩ := getsWalk hv hx; exact (G.edist_le w).trans (by exact_mod_cast le)
  have nodup {p : ℕ → V} {r x} (all : ∀ i≤r, firstLearns G id lab adv t i (p i) x) : Set.InjOn p (Set.Iic r) := by
    intro i hi j hj eq; have u := all i hi; have v := all j hj; rcases lt_trichotomy i j with lt|e|gt
    · exact (v.2 i lt (eq ▸ u.1)).elim
    · exact e
    · exact (u.2 j gt (eq.symm ▸ v.1)).elim
  refine ⟨?_,?_,fun v hv => decode G id lab adv t inj v hv,?_⟩
  · intro v hv; refine ⟨⟨fun _ hx => overlap hx,fun _ hx => outer hv hx⟩,?_,fun _ hx => getsWalk hv hx⟩
    intro x r rt h; obtain ⟨p,head,tail,first,adj,rec,known⟩ := chain G id lab adv t inj rt h
    exact ⟨p,head,tail,nodup first,adj,fun i il ir => ⟨first i ir,rec i il ir⟩,fun i hi => keepStar G id lab adv t inj (known i hi) rt le_rfl hv⟩
  · intro v x r rt h; obtain ⟨p,head,tail,first,adj,rec,_⟩ := chain G id lab adv t inj rt h
    exact ⟨p,head,tail,nodup first,adj,fun i il ir => ⟨first i ir,rec i il ir⟩⟩
  · intro safe v; have alive (z : V) : adv.alive t z := by intro s hs; simp [safe z] at hs
    ext x; constructor
    · exact outer (alive v)
    · intro hx; change G.edist v x ≤ (t:ℕ∞) at hx
      have ne : G.edist v x ≠ ⊤ := ne_top_of_le_ne_top (by simp) hx
      obtain ⟨w,eq⟩ := SimpleGraph.exists_walk_of_edist_ne_top ne
      exact overlap ⟨w,by rw [← eq] at hx; exact_mod_cast hx, fun z _ => alive z⟩


end M8
section
variable {V L Out : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (a : Adversary V) (t : ℕ) (fin : ℕ → Set (CrashLocal.ConsNbhd.Star L) → Out)
private theorem gatherAgree (r : ℕ) : config G id lab (gatherThen t fin) a r = gatherCfg G id lab a t r := by
  induction r with
  | zero => rfl
  | succ r ih => funext v; unfold gatherCfg; simp only [config,ih]; rfl
private theorem myID {r v s} (h : gatherCfg G id lab a t r v = some s) : s.me = id v := by
  classical
  induction r generalizing s with
  | zero => unfold gatherCfg config at h; split at h <;> simp_all [gather,gatherThen] <;> subst s <;> rfl
  | succ r ih =>
    change (if a.crashTime v = some (r+1) then none else (gatherCfg G id lab a t r v).map _) = some s at h
    split at h; · contradiction
    cases hz : gatherCfg G id lab a t r v with
    | none => rw [hz] at h; contradiction
    | some z => rw [hz] at h; injection h with he; subst s; have h := ih hz; dsimp [gather,gatherThen]; split <;> exact h
private theorem gatherResult {r v} (rt : r ≤ t) (alive : a.alive r v) : outputAt G id lab (gatherThen t fin) a r v =
    if r=t then some (fin (id v) (Kset G id lab a t v)) else none := by
  classical
  obtain ⟨s,hs⟩ := (M8.live_cfg G id lab (gather t) a r v).mpr alive
  change gatherCfg G id lab a t r v = some s at hs
  unfold outputAt; rw [gatherAgree,hs]; change (if s.round=t then some (fin s.me s.K) else none) = _
  rw [M8.clock G id lab a t rt hs,myID G id lab a t hs]; by_cases h : r=t; subst r; simp [Kset,hs]; simp [h]
end

section
variable {L : Type} (H : View L)
private theorem ballGrow (x r : ℕ) : H.ballSet x r ⊆ H.ballSet x (r+1) := fun _ h => Or.inl h
private theorem ballMono (x : ℕ) {i j : ℕ} (h : i ≤ j) : H.ballSet x i ⊆ H.ballSet x j := by
  induction j,h using Nat.le_induction with
  | base => rfl
  | succ k _ ih => exact ih.trans (ballGrow H x k)
private theorem selfBall {x : ℕ} (h : x ∈ H.nodes) (r : ℕ) : x ∈ H.ballSet x r := ballMono H x (Nat.zero_le r) ⟨rfl,h⟩
private theorem ballNodes (x k : ℕ) : H.ballSet x k ⊆ H.nodes := by
  induction k with
  | zero => rintro _ ⟨rfl,h⟩; exact h
  | succ k ih => rintro _ (h|h); exact ih h; exact h.1
private theorem neighborBall {x y : ℕ} (hx : x ∈ H.nodes) (e : s(x,y) ∈ H.edges) (r : ℕ) : H.ballSet y r ⊆ H.ballSet x (r+1) := by
  induction r with
  | zero => rintro z ⟨rfl,hz⟩; exact Or.inr ⟨hz,x,⟨rfl,hx⟩,e⟩
  | succ r ih =>
    rintro z (old|⟨hz,b,hb,edge⟩); exact Or.inl (ih old); exact Or.inr ⟨hz,b,ih hb,edge⟩
private theorem trimBall (S : Set ℕ) (x k : ℕ) (keep : H.ballSet x k ⊆ S) : (H.induce S).ballSet x k = H.ballSet x k := by
  induction k with
  | zero => ext z; change (z=x ∧ x ∈ H.nodes ∩ S) ↔ (z=x ∧ x ∈ H.nodes); exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,keep ⟨rfl,h.2⟩⟩⟩
  | succ k ih =>
    have small := (ballGrow H x k).trans keep
    simp only [View.ballSet,ih small]; ext z; constructor
    · rintro (h|⟨hz,b,hb,he⟩); exact Or.inl h; exact Or.inr ⟨hz.1,b,hb,he.1⟩
    · rintro (h|⟨hz,b,hb,he⟩); exact Or.inl h
      have sz := keep (Or.inr ⟨hz,b,hb,he⟩); exact Or.inr ⟨⟨hz,sz⟩,b,hb,he,by simpa using And.intro (small hb) sz⟩
private theorem doubleTrim {S T : Set ℕ} (ts : T ⊆ S) : (H.induce S).induce T = H.induce T := by
  unfold View.induce; congr 1
  · ext i; change ((_ ∧ _) ∧ _) ↔ _ ∧ _; exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,ts h.2⟩,h.2⟩⟩
  · ext e; change ((_ ∧ _) ∧ _) ↔ _ ∧ _; exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun i hi => ts (h.2 i hi)⟩,h.2⟩⟩
private theorem compareTrim {x y R : ℕ} (hr : 1 ≤ R) (hx : x ∈ H.nodes) (hy : y ∈ H.nodes) (edge : s(x,y) ∈ H.edges) :
    let U := H.induce (H.ballSet x R); let V := H.induce (H.ballSet y R)
    View.LabEq (U.induce (U.compSet R x y)) (V.induce (V.compSet R x y)) := by
  have k : R-1+1 = R := by omega
  have xx := ballMono H x (Nat.sub_le R 1); have yy := ballMono H y (Nat.sub_le R 1)
  have xy := neighborBall H hx edge (R-1); have yx := neighborBall H hy (by rw [Sym2.eq_swap]; exact edge : s(y,x) ∈ H.edges) (R-1)
  rw [k] at xy yx; dsimp only; simp only [View.compSet,trimBall H _ _ _ xx,trimBall H _ _ _ yy,trimBall H _ _ _ xy,trimBall H _ _ _ yx,
    doubleTrim H (Set.union_subset xx xy),doubleTrim H (Set.union_subset yx yy)]
  exact ⟨rfl,rfl,fun _ _ => rfl⟩
end

section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (H : View L) (U : Set V) (inj : Function.Injective id)
private abbrev induced (A : Set V) := (⊤ : G.Subgraph).induce A
variable (rep : Represents id lab H (induced G U))
include rep inj in
private theorem codedEdge {u v} : s(id u,id v) ∈ H.edges ↔ u ∈ U ∧ v ∈ U ∧ G.Adj u v := by
  rw [rep.2.1]; constructor
  · rintro ⟨e,he,eq⟩; have eq' : e = s(u,v) := Sym2.map.injective inj eq; subst e; exact he
  · intro h; exact ⟨s(u,v),h,rfl⟩
include rep inj in
private theorem repCut (S : Set ℕ) : Represents id lab (H.induce S) (induced G (U ∩ id ⁻¹' S)) := by
  refine ⟨?_,?_,fun v hv => rep.2.2 v hv.1⟩
  · ext k; change (k ∈ H.nodes ∧ k ∈ S) ↔ ∃ v ∈ U ∩ id ⁻¹' S, id v = k
    rw [rep.1]; constructor
    · rintro ⟨⟨v,hv,rfl⟩,hk⟩; exact ⟨v,⟨hv,hk⟩,rfl⟩
    · rintro ⟨v,⟨hv,hk⟩,rfl⟩; exact ⟨⟨v,hv,rfl⟩,hk⟩
  · ext e; constructor
    · rintro ⟨he,cut⟩; rw [rep.2.1] at he; obtain ⟨b,hb,rfl⟩ := he
      induction b using Sym2.inductionOn with
      | _ u v => exact ⟨s(u,v),⟨⟨hb.1,cut (id u) (by simp)⟩,⟨hb.2.1,cut (id v) (by simp)⟩,hb.2.2⟩,rfl⟩
    · rintro ⟨b,hb,rfl⟩; induction b using Sym2.inductionOn with
      | _ u v => exact ⟨(codedEdge G id lab H U inj rep).mpr ⟨hb.1.1,hb.2.1.1,hb.2.2⟩,by simpa using And.intro hb.1.2 hb.2.1.2⟩
include rep inj in
private theorem ballModel (v : V) (k : ℕ) : H.ballSet (id v) k = id '' ballIn G U v k := by
  induction k with
  | zero =>
    ext j; constructor
    · rintro ⟨rfl,hv⟩; rw [rep.1] at hv; obtain ⟨u,hu,eq⟩ := hv; have e := inj eq; subst u; exact ⟨v,⟨.nil,by simp,by simpa using hu⟩,rfl⟩
    · rintro ⟨w,⟨p,hp,inside⟩,rfl⟩; cases p with
      | nil => exact ⟨rfl,rep.1 ▸ Set.mem_image_of_mem _ (inside _ (by simp))⟩
      | cons => simp at hp
  | succ k ih =>
    ext j; constructor
    · rintro (old|⟨hj,b,hb,edge⟩)
      · rw [ih] at old; obtain ⟨z,⟨p,pl,mem⟩,rfl⟩ := old; exact ⟨z,⟨p,by omega,mem⟩,rfl⟩
      · rw [rep.1] at hj; obtain ⟨z,hz,rfl⟩ := hj; rw [ih] at hb; obtain ⟨u,⟨p,pl,mem⟩,rfl⟩ := hb
        obtain ⟨_,_,e⟩ := (codedEdge G id lab H U inj rep).mp edge
        exact ⟨z,⟨p.concat e,by simp; omega,by intro y hy; rw [SimpleGraph.Walk.support_concat,List.mem_append] at hy; rcases hy with h|h; exact mem y h; simpa [List.mem_singleton.mp h] using hz⟩,rfl⟩
    · rintro ⟨w,⟨p,pl,mem⟩,rfl⟩
      induction p using SimpleGraph.Walk.concatRec with
      | Hnil => exact Or.inl (selfBall H (rep.1 ▸ ⟨_,mem _ (by simp),rfl⟩) k)
      | Hconcat p e _ =>
        rw [SimpleGraph.Walk.support_concat] at mem; simp only [SimpleGraph.Walk.length_concat] at pl
        have old : ∀ z ∈ p.support, z ∈ U := fun z hz => mem z (List.mem_append_left _ hz)
        have h1 := old _ p.end_mem_support; have h2 := mem _ (List.mem_append_right _ (List.mem_singleton_self _))
        exact Or.inr ⟨rep.1 ▸ ⟨_,h2,rfl⟩,_,ih ▸ ⟨_,⟨p,by omega,old⟩,rfl⟩,(codedEdge G id lab H U inj rep).mpr ⟨h1,h2,e⟩⟩
end

section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (adv : Adversary V) (R T : ℕ)
private theorem rpTime {r v s} (rle : r ≤ R+T) (hs : alg5Cfg G id lab adv R T r v = some s) : s.round = r ∧ s.me = id v := by
  classical
  induction r generalizing s with
  | zero => unfold alg5Cfg config at hs; split at hs <;> simp_all [alg5] <;> subst s <;> simp
  | succ r ih =>
    change (if adv.crashTime v = some (r+1) then none else (alg5Cfg G id lab adv R T r v).map _) = some s at hs
    split at hs; · contradiction
    cases hh : alg5Cfg G id lab adv R T r v with
    | none => rw [hh] at hs; contradiction
    | some z =>
      rw [hh] at hs; injection hs with eq; subst s; have ⟨time,me⟩ := ih (by omega) hh
      simp [alg5,time,me,show r < R+T by omega]; split <;> simp [me,time]
private theorem rpFirst {v} (hv : adv.alive (R+T) v) : (∃ H, outputAt G id lab (alg5 R T) adv (R+T) v = some H) ∧ ∀ r < R+T, outputAt G id lab (alg5 R T) adv r v = none := by
  classical
  have one {r} (le : r ≤ R+T) : ∃ s, alg5Cfg G id lab adv R T r v = some s ∧ s.round=r := by
    obtain ⟨s,hs⟩ := (M8.live_cfg G id lab (alg5 R T) adv r v).mpr (M8.aliveEarlier adv hv le); exact ⟨s,hs,(rpTime G id lab adv R T le hs).1⟩
  constructor
  · obtain ⟨s,hs,eq⟩ := one le_rfl; unfold outputAt; change ∃ H, (alg5Cfg G id lab adv R T (R+T) v).bind _ = some H; rw [hs]; simp [alg5,eq]
  · intro r lt; obtain ⟨s,hs,eq⟩ := one lt.le; unfold outputAt; change (alg5Cfg G id lab adv R T r v).bind _ = none; rw [hs]; simp [alg5,eq,lt.ne]
end

section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (a : Adversary V) (t : ℕ) (inj : Function.Injective id)
include inj in
private theorem starsFromQ {v} (al : a.alive t v) : Kset G id lab a t v = starOf G id lab '' Qset G id lab a t v := by
  classical
  obtain ⟨s,hs⟩ := (M8.live_cfg G id lab (gather t) a t v).mpr al; change gatherCfg G id lab a t t v = some s at hs
  have eq (σ) : M8.has G id lab a t t v σ ↔ σ ∈ s.K := by unfold M8.has M8.cfg; rw [hs]; constructor; rintro ⟨z,e,h⟩; obtain rfl := Option.some.inj e; exact h; intro h; exact ⟨_,rfl,h⟩
  simp only [Kset,hs]; ext σ; constructor
  · intro h; obtain ⟨x,rfl⟩ := M8.genuine G id lab a t inj le_rfl ((eq _).mpr h); exact ⟨x,(eq _).mpr h,rfl⟩
  · rintro ⟨_,h,rfl⟩; exact (eq _).mp h
end

section
variable {V L O : Type} (G : SimpleGraph V) (id : V → ℕ) (a : Adversary V) (P : NodeProgram L O)
private theorem inboxWitness (inj : Function.Injective id) (c : V → Option P.State) (k : ℕ) (v : V) (ok : P.Msg → Prop) :
    (∃ b M, inbox G id P a c k v b = some M ∧ ok M) ↔ ∃ u, M8.edgeOK G a k u v ∧ ∃ s, c u = some s ∧ ok (P.send s (id v)) := by
  classical
  have msg u : (∃ M, msgFrom G id P a c k u v = some M ∧ ok M) ↔ M8.edgeOK G a k u v ∧ ∃ s, c u = some s ∧ ok (P.send s (id v)) := by
    unfold msgFrom M8.edgeOK; split
    next he => cases h : c u <;> simp [Option.map,he.1,he.2]; exact fun _ => he.2
    next he => simp [he]
  constructor
  · rintro ⟨b,M,hi,hm⟩; unfold inbox at hi; split at hi
    next h => exact ⟨h.choose,(msg _).mp ⟨M,hi,hm⟩⟩
    next => contradiction
  · rintro ⟨u,hu⟩; obtain ⟨M,hM,hm⟩ := (msg _).mpr hu; refine ⟨id u,M,?_,hm⟩; unfold inbox; split
    next ex => rwa [inj ex.choose_spec]
    next no => exact (no ⟨u,rfl⟩).elim
end
section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (a : Adversary V) (R T : ℕ) (inj : Function.Injective id)
private def pack (s : GatherState L) : RPState L := ⟨s.me,s.round,s.K,{s.me}⟩
include inj in
private theorem phaseI {r} (rt : r≤R) (v : V) : alg5Cfg G id lab a R T r v = (gatherCfg G id lab a R r v).map pack := by
  classical
  induction r generalizing v with
  | zero => unfold alg5Cfg gatherCfg config; split <;> rfl
  | succ r ih =>
    have lt : r<R := rt
    let c := alg5Cfg G id lab a R T r; let g := gatherCfg G id lab a R r
    have prev u : c u = (g u).map pack := ih lt.le u
    have received (σ : CrashLocal.ConsNbhd.Star L) : (∃ (b : ℕ) (M : Set (CrashLocal.ConsNbhd.Star L) × Set ℕ), inbox G id (alg5 R T) a c (r+1) v b = some M ∧ σ ∈ M.1) ↔ ∃ (b : ℕ) (M : Set (CrashLocal.ConsNbhd.Star L)), inbox G id (gather R) a g (r+1) v b = some M ∧ σ ∈ M := by
      refine (inboxWitness G id a (alg5 R T) inj c (r+1) v (fun M => σ ∈ M.1)).trans (Iff.trans ?_ (inboxWitness G id a (gather R) inj g (r+1) v (fun (M : Set (CrashLocal.ConsNbhd.Star L)) => σ ∈ M)).symm)
      apply exists_congr; intro u; apply and_congr_right; intro _; rw [prev]; cases he : g u with
      | none => simp [Option.map]
      | some s => have eq := M8.clock G id lab a R lt.le he; simp [Option.map,pack,alg5,gather,gatherThen,eq,lt]
    change (if a.crashTime v = some (r+1) then none else (c v).map _) = (if a.crashTime v = some (r+1) then none else (g v).map _).map pack
    split; · rfl
    rw [prev]; cases he : g v with
    | none => rfl
    | some s =>
      have eq := M8.clock G id lab a R lt.le he
      simp only [Option.map_some,Option.some.injEq]; dsimp [alg5,gather,gatherThen,pack]; simp only [eq,lt,if_true]; congr 1
      congr 1; ext σ; exact or_congr_right (received σ)
include inj in
private theorem fixedK {j v s} (jt : j ≤ T) (hs : alg5Cfg G id lab a R T (R+j) v = some s) : s.K = Kset G id lab a R v := by
  classical
  induction j generalizing s with
  | zero => rw [Nat.add_zero,phaseI G id lab a R T inj le_rfl] at hs; cases he : gatherCfg G id lab a R R v <;> simp [he,Option.map] at hs; subst s; simp [Kset,he,pack]
  | succ j ih =>
    change (if a.crashTime v = some (R+j+1) then none else (alg5Cfg G id lab a R T (R+j) v).map _) = some s at hs
    split at hs; · contradiction
    cases hz : alg5Cfg G id lab a R T (R+j) v with
    | none => rw [hz] at hs; contradiction
    | some z => rw [hz] at hs; injection hs with eq; subst s; have time := (rpTime G id lab a R T (by omega) hz).1
                dsimp [alg5]; simp only [time,show ¬R+j<R by omega,if_false,show R+j<R+T by omega,if_true]; exact ih (by omega) hz
private theorem phaseAlive {r v s} (hs : alg5Cfg G id lab a R T r v = some s) : a.alive r v := (M8.live_cfg G id lab (alg5 R T) a r v).mp ⟨_,hs⟩
include inj in
private theorem rootsAt {v x j s} (jt : j ≤ T) (hs : alg5Cfg G id lab a R T (R+j) v = some s) :
    (∃ σ ∈ s.K, σ.root = id x) ↔ x ∈ Qset G id lab a R v := by
  rw [fixedK G id lab a R T inj jt hs]; have hv := M8.aliveEarlier a (phaseAlive G id lab a R T hs) (Nat.le_add_right ..)
  rw [starsFromQ G id lab a R inj hv]; constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,eq⟩; have ex : u=x := inj eq; rwa [← ex]
  · intro h; exact ⟨_,⟨x,h,rfl⟩,rfl⟩
end

section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (a : Adversary V) (R T : ℕ) (inj : Function.Injective id)
private theorem tokLive {r u x} (h : storesToken G id lab a R T r u x) : a.alive r u := phaseAlive G id lab a R T h.choose_spec.1
include inj in
private theorem tokStart {v x} : storesToken G id lab a R T R v x ↔ a.alive R v ∧ v=x := by
  unfold storesToken; rw [phaseI G id lab a R T inj le_rfl]; cases hs : gatherCfg G id lab a R R v with
  | none => have no : ¬a.alive R v := by intro hv; obtain ⟨s,h⟩ := (M8.live_cfg G id lab (gather R) a R v).mpr hv; change gatherCfg G id lab a R R v = some s at h; simp [hs] at h
            simp [Option.map,no]
  | some s => have me := myID G id lab a R hs; have hv := (M8.live_cfg G id lab (gather R) a R v).mp ⟨_,hs⟩; simp [Option.map,pack,me,inj.eq_iff,hv,eq_comm]
include inj in
private theorem tokStep {j v x} (jt : j<T) : storesToken G id lab a R T (R+(j+1)) v x ↔ a.alive (R+(j+1)) v ∧ (storesToken G id lab a R T (R+j) v x ∨ x ∈ Qset G id lab a R v ∧ ∃ u, M8.edgeOK G a (R+(j+1)) u v ∧ storesToken G id lab a R T (R+j) u x) := by
  classical
  let c := alg5Cfg G id lab a R T (R+j)
  have received : (∃ (b : ℕ) (M : Set (CrashLocal.ConsNbhd.Star L) × Set ℕ), inbox G id (alg5 R T) a c (R+j+1) v b = some M ∧ id x ∈ M.2) ↔ ∃ u, M8.edgeOK G a (R+j+1) u v ∧ storesToken G id lab a R T (R+j) u x := by
    refine (inboxWitness G id a (alg5 R T) inj c (R+j+1) v (fun M => id x ∈ M.2)).trans ?_; apply exists_congr; intro u; apply and_congr_right; intro _
    unfold storesToken; change (∃ s, c u = some s ∧ _) ↔ (∃ s, c u = some s ∧ _); apply exists_congr; intro s; apply and_congr_right; intro hs; have eq := (rpTime G id lab a R T (by omega) hs).1; simp [alg5,eq,show ¬R+j<R by omega, show R+j<R+T by omega]
  by_cases hv : a.alive (R+j+1) v
  · have ne : a.crashTime v ≠ some (R+j+1) := fun h => Nat.lt_irrefl _ (hv _ h)
    obtain ⟨s,hs⟩ := (M8.live_cfg G id lab (alg5 R T) a (R+j) v).mpr (M8.aliveEarlier a hv (by omega)); change c v = some s at hs
    have eq := (rpTime G id lab a R T (by omega) hs).1
    have old : storesToken G id lab a R T (R+j) v x ↔ id x ∈ s.W := by unfold storesToken; change (∃ z, c v = some z ∧ _) ↔ _; rw [hs]; exact ⟨fun ⟨_,e,h⟩ => Option.some.inj e ▸ h,fun h => ⟨_,rfl,h⟩⟩
    have nex : alg5Cfg G id lab a R T (R+(j+1)) v = some ((alg5 R T).update s (inbox G id (alg5 R T) a c (R+j+1) v)) := by change (if _ then none else (c v).map _) = _; simp [ne,hs]; rfl
    rw [old]; erw [← received,← rootsAt G id lab a R T inj jt.le hs]; unfold storesToken; rw [nex]; simp [alg5,eq,show ¬R+j<R by omega,show R+j<R+T by omega]; exact fun _ => hv
  · exact ⟨fun h => (hv (tokLive G id lab a R T h)).elim,fun h => (hv h.1).elim⟩
include inj in
private theorem tokKeep {i j v x} (h : storesToken G id lab a R T (R+i) v x) (ij : i≤j) (jt : j≤T) (av : a.alive (R+j) v) : storesToken G id lab a R T (R+j) v x := by
  induction j,ij using Nat.le_induction with
  | base => exact h
  | succ j _ ih => exact (tokStep G id lab a R T inj (by omega)).mpr ⟨av,Or.inl (ih (by omega) (M8.aliveEarlier a av (by omega)))⟩
end

section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (a : Adversary V) (R T : ℕ) (inj : Function.Injective id)
include inj in
private theorem tokKnown {j v x} (jt : j≤T) (h : storesToken G id lab a R T (R+j) v x) : x ∈ Qset G id lab a R v := by
  induction j with
  | zero => rw [Nat.add_zero] at h; obtain ⟨al,eq⟩ := (tokStart G id lab a R T inj).mp h; subst x; exact M8.owns G id lab a R inj le_rfl al
  | succ j ih => rcases ((tokStep G id lab a R T inj (by omega)).mp h).2 with old|⟨hq,_⟩; exact ih (by omega) old; exact hq
include inj in
private theorem outputTokens {v H} (h : outputAt G id lab (alg5 R T) a (R+T) v = some H) :
    a.alive (R+T) v ∧ Represents id lab H (induced G {x | storesToken G id lab a R T (R+T) v x}) := by
  classical
  unfold outputAt at h; change (alg5Cfg G id lab a R T (R+T) v).bind _ = some H at h
  cases hs : alg5Cfg G id lab a R T (R+T) v with
  | none => rw [hs] at h; contradiction
  | some s =>
    have alive := phaseAlive G id lab a R T hs
    have ar := M8.aliveEarlier a alive (Nat.le_add_right ..)
    have eq := (rpTime G id lab a R T le_rfl hs).1
    rw [hs] at h; change (if s.round=R+T then some _ else none) = some H at h; rw [if_pos eq] at h; injection h with hh; subst H
    have tokens x : storesToken G id lab a R T (R+T) v x ↔ id x ∈ s.W := by unfold storesToken; rw [hs]; constructor; rintro ⟨_,e,h⟩; obtain rfl := Option.some.inj e; exact h; intro h; exact ⟨_,rfl,h⟩
    have same : Qset G id lab a R v ∩ id ⁻¹' s.W = {x | storesToken G id lab a R T (R+T) v x} := by
      ext x; exact ⟨fun h => (tokens x).mpr h.2,fun h => ⟨tokKnown G id lab a R T inj le_rfl h,(tokens x).mp h⟩⟩
    refine ⟨alive,?_⟩; rw [fixedK G id lab a R T inj le_rfl hs,← same]; exact repCut G id lab _ _ inj (M8.decode G id lab a R inj v ar) s.W
include inj in
private theorem ownToken {j v} (jt : j≤T) (av : a.alive (R+j) v) : storesToken G id lab a R T (R+j) v v := by
  have h := (tokStart G id lab a R T inj (v:=v) (x:=v)).mpr ⟨M8.aliveEarlier a av (Nat.le_add_right ..),rfl⟩
  exact tokKeep G id lab a R T inj (i:=0) h (Nat.zero_le _) jt av
end

private theorem indexedRoute {V : Type} (G : SimpleGraph V) (p : ℕ → V) (r : ℕ) (unique : Set.InjOn p (Set.Iic r)) (edge : ∀ i<r, G.Adj (p i) (p (i+1))) :
    ∃ w : G.Walk (p r) (p 0), w.length = r ∧ w.IsPath ∧ ∀ z ∈ w.support, ∃ i ≤ r, p i = z := by
  induction r with
  | zero => exact ⟨.nil,rfl,by simp,by simp⟩
  | succ r ih =>
    obtain ⟨w,len,path,mem⟩ := ih (unique.mono (Set.Iic_subset_Iic.mpr (Nat.le_succ _))) (fun i hi => edge i (by omega))
    refine ⟨.cons (edge r (by omega)).symm w,by simp [len],?_,?_⟩
    · rw [SimpleGraph.Walk.cons_isPath_iff]; refine ⟨path,?_⟩; intro h; obtain ⟨i,hi,eq⟩ := mem _ h
      have same := unique (show i≤r+1 by omega) (show r+1≤r+1 by omega) eq; omega
    · intro z hz; rcases List.mem_cons.mp hz with eq|h; exact ⟨_,le_rfl,eq.symm⟩; obtain ⟨i,hi,rfl⟩ := mem _ h; exact ⟨_,by omega,rfl⟩
private theorem onlyPath {V : Type} (G : SimpleGraph V) {r : ℕ} (girth : ((2*r : ℕ) : ℕ∞) < G.egirth) {x y} {p q : G.Walk x y} (hp : p.IsPath) (hq : q.IsPath) (lp : p.length ≤ r) (lq : q.length ≤ r) : p=q := by
  by_contra ne; obtain ⟨_,_,_,c,hc,le⟩ := hp.exists_isCycle_length_le_add_of_ne hq ne
  exact (not_le_of_gt girth) ((SimpleGraph.egirth_le_length hc).trans (by exact_mod_cast (show c.length ≤ 2*r by omega)))
private theorem closeWalk {V : Type} (G : SimpleGraph V) {x y : V} {k : ℕ} (h : y ∈ gBall G x k) : ∃ w : G.Walk x y, w.length ≤ k := by
  change G.edist x y ≤ (k:ℕ∞) at h; obtain ⟨w,eq⟩ := SimpleGraph.exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by simp) h); exact ⟨w,by rw [← eq] at h; exact_mod_cast h⟩
private theorem shareNear {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (adv : Adversary V) {R : ℕ} (hr : 1≤R) (girth : ((2*R : ℕ) : ℕ∞) < G.egirth) (inj : Function.Injective id) {u v x} (au : adv.alive R u) (av : adv.alive R v) (e : G.Adj u v) (known : x ∈ Qset G id lab adv R u) (near : x ∈ gBall G u (R-1) ∪ gBall G v (R-1)) : x ∈ Qset G id lab adv R v := by
  classical
  have ex : ∃ i, holdsStar G id lab adv R i u x := ⟨R,known⟩
  let r := Nat.find ex; have rt : r≤R := Nat.find_min' ex known
  have h : firstLearns G id lab adv R r u x := ⟨Nat.find_spec ex,fun i hi => Nat.find_min ex hi⟩
  rcases rt.lt_or_eq with early|late
  · exact M8.keepStar G id lab adv R inj (M8.deliverStar G id lab adv R inj early (M8.goodEdge G adv e (M8.aliveEarlier adv au early)) (M8.aliveEarlier adv av early) h.1) early le_rfl av
  obtain ⟨p,hd,last,fs,adj,_,_⟩ := M8.chain G id lab adv R inj rt h
  have unique : Set.InjOn p (Set.Iic r) := by
    intro i hi j hj eq; have fi := fs i hi; have fj := fs j hj
    rcases lt_trichotomy i j with lt|same|gt; exact (fj.2 i lt (eq ▸ fi.1)).elim; exact same; exact (fi.2 j gt (eq.symm ▸ fj.1)).elim
  obtain ⟨w,lw,pw,mem⟩ := indexedRoute G p r unique adj
  have route : ∃ w : G.Walk u x, w.length = R ∧ w.IsPath ∧ ∀ z ∈ w.support, adv.alive R z → x ∈ Qset G id lab adv R z := by
    rw [← last,← hd]; refine ⟨w,lw.trans late,pw,?_⟩; intro z hz az; obtain ⟨i,hi,rfl⟩ := mem z hz
    rw [hd]; exact M8.keepStar G id lab adv R inj (fs i hi).1 (hi.trans rt) le_rfl az
  obtain ⟨w,len,path,remember⟩ := route
  have shortest (b : G.Walk u x) (le : b.length ≤ R) : b=w := by
    have same := onlyPath G girth b.bypass_isPath path (b.length_bypass_le_length.trans le) len.le
    have lb : b.length ≤ b.bypass.length := by rw [same,len]; exact le
    exact (b.bypass_eq_self_of_length_le_length_bypass lb).symm.trans same
  rcases near with left|right
  · obtain ⟨b,lb⟩ := closeWalk G left; have eq := shortest b (by omega); rw [eq,len] at lb; omega
  · obtain ⟨b,lb⟩ := closeWalk G right; have eq := shortest (.cons e b) (by simp; omega); apply remember v _ av; rw [← eq]; simp [b.start_mem_support]

private theorem pathBallTransfer {V : Type} (G : SimpleGraph V) (U W : Set V) (u v : V) (k : ℕ)
    (h : ∀ x ∈ U, x ∈ gBall G u k ∪ gBall G v k → x ∈ W) :
    ballIn G U u k ∪ ballIn G U v k ⊆ ballIn G W u k ∪ ballIn G W v k := by
  have one (z : V) (hz : z=u ∨ z=v) {x : V} (mem : x ∈ ballIn G U z k) : x ∈ ballIn G W z k := by
    classical
    obtain ⟨p,lp,inside⟩ := mem; refine ⟨p,lp,fun b hb => h b (inside b hb) ?_⟩
    have near : b ∈ gBall G z k := (G.edist_le (p.takeUntil b hb)).trans (by exact_mod_cast ((p.length_takeUntil_le_length hb).trans lp))
    rcases hz with rfl|rfl; exact Or.inl near; exact Or.inr near
  rintro x (hu|hv); exact Or.inl (one _ (Or.inl rfl) hu); exact Or.inr (one _ (Or.inr rfl) hv)

theorem checked : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ {V L : Type} [Fintype V] (n cID Δ R T : ℕ), 2 ≤ Δ → 1 ≤ R →
    ∀ (G : SimpleGraph V) (id : V → ℕ) (lab : V → L), StandingGraph n cID id → MaxDegLe G Δ →
    ∀ adv : Adversary V, Choice2 c Δ R T adv → (∀ v, adv.crashTime v = none) →
    ∀ v, ∃ H, outputAt G id lab (alg5 R T) adv (R + T) v = some H ∧
      Represents id lab H ((⊤ : G.Subgraph).induce (gBall G v R)) := by
  classical
  refine ⟨1,fun c hc V L _ n cID Δ R T hΔ hR G id lab hG deg a choice free v => ?_⟩
  have alive (r : ℕ) (w : V) : a.alive r w := by intro s hs; simp [free w] at hs
  have enough : R ≤ T := by
    rcases choice with ⟨big,rfl⟩|⟨f,hf,rfl,_⟩|⟨_,rfl⟩
    · have pos (i : ℕ) : 1 ≤ (Δ-1)^i := Nat.one_le_pow i _ (by omega)
      have le := Finset.sum_le_sum (s := Finset.range R) (fun i _ => pos i); simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one] at le
      exact le.trans (Nat.le_mul_of_pos_left _ (by omega))
    · have mul := Nat.mul_le_mul_left R (show 1 ≤ c*Δ*f by exact Nat.mul_pos (Nat.mul_pos hc (by omega)) hf); simp at mul; nlinarith only [mul]
    · omega
  have full := (M8.checked n cID G id lab hG R a).2.2.2 free
  have get {u x} (w : G.Walk u x) (wr : w.length ≤ R) : storesToken G id lab a R T (R+w.length) u x := by
    induction w with
    | nil => exact ownToken G id lab a R T hG.2.1 (by simp) (alive _ _)
    | @cons u y x e p ih =>
      simp only [SimpleGraph.Walk.length_cons] at wr ⊢
      have q : x ∈ Qset G id lab a R u := by rw [full]; exact (G.edist_le (.cons e p)).trans (by exact_mod_cast wr)
      exact (tokStep G id lab a R T hG.2.1 (j:=p.length) (by omega)).mpr ⟨alive _ _,Or.inr ⟨q,y,M8.goodEdge G a e.symm (alive _ _),ih (by omega)⟩⟩
  obtain ⟨H,hH⟩ := (rpFirst G id lab a R T (alive _ v)).1; refine ⟨H,hH,?_⟩
  have eq : {x | storesToken G id lab a R T (R+T) v x} = gBall G v R := by
    ext x; constructor
    · intro h; rw [← full]; exact tokKnown G id lab a R T hG.2.1 le_rfl h
    · intro h; obtain ⟨w,eq⟩ := closeWalk G h; exact tokKeep G id lab a R T hG.2.1 (get w eq) (eq.trans enough) le_rfl (alive _ _)
  rw [← eq]; exact (outputTokens G id lab a R T hG.2.1 hH).2


end M16
namespace M17
section
variable {V L O : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (P : NodeProgram L O) (a : Adversary V)
private theorem live_cfg (t : ℕ) (v : V) : (∃ s, config G id lab P a t v = some s) ↔ a.alive t v := by
  classical
  induction t with
  | zero => by_cases h : a.crashTime v = some 0
            · simp [config,h,Adversary.alive]
            · simp [config,h,Adversary.alive]; intro s hs; cases s <;> simp_all
  | succ t ih =>
    have step : a.alive (t+1) v ↔ a.crashTime v ≠ some (t+1) ∧ a.alive t v := by
      unfold Adversary.alive; constructor
      · intro h; exact ⟨fun e => (Nat.lt_irrefl _ (h _ e)),fun s hs => Nat.lt_trans (Nat.lt_succ_self _) (h _ hs)⟩
      · rintro ⟨ne,h⟩ s e; have := h s e; by_contra! hh; exact ne (by convert e using 2 <;> omega)
    rw [step,← ih]; by_cases h : a.crashTime v = some (t+1) <;> simp [config,h]
end

section
variable {W : Type} (H : SimpleGraph W) (id : W → ℕ) (X : Set W) (adv : Adversary W)
private theorem aliveEarlier {i j} {w : W} (h : adv.alive j w) (ij : i ≤ j) : adv.alive i w := fun s e => lt_of_le_of_lt ij (h s e)
end
section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (adv : Adversary V) (R T : ℕ)
private theorem rpTime {r v s} (rle : r ≤ R+T) (hs : alg5Cfg G id lab adv R T r v = some s) : s.round = r ∧ s.me = id v := by
  classical
  induction r generalizing s with
  | zero => unfold alg5Cfg config at hs; split at hs <;> simp_all [alg5] <;> subst s <;> simp
  | succ r ih =>
    change (if adv.crashTime v = some (r+1) then none else (alg5Cfg G id lab adv R T r v).map _) = some s at hs
    split at hs; · contradiction
    cases hh : alg5Cfg G id lab adv R T r v with
    | none => rw [hh] at hs; contradiction
    | some z =>
      rw [hh] at hs; injection hs with eq; subst s; have ⟨time,me⟩ := ih (by omega) hh
      simp [alg5,time,me,show r < R+T by omega]; split <;> simp [me,time]
private theorem rpFirst {v} (hv : adv.alive (R+T) v) : (∃ H, outputAt G id lab (alg5 R T) adv (R+T) v = some H) ∧ ∀ r < R+T, outputAt G id lab (alg5 R T) adv r v = none := by
  classical
  have one {r} (le : r ≤ R+T) : ∃ s, alg5Cfg G id lab adv R T r v = some s ∧ s.round=r := by
    obtain ⟨s,hs⟩ := (live_cfg G id lab (alg5 R T) adv r v).mpr (aliveEarlier adv hv le); exact ⟨s,hs,(rpTime G id lab adv R T le hs).1⟩
  constructor
  · obtain ⟨s,hs,eq⟩ := one le_rfl; unfold outputAt; change ∃ H, (alg5Cfg G id lab adv R T (R+T) v).bind _ = some H; rw [hs]; simp [alg5,eq]
  · intro r lt; obtain ⟨s,hs,eq⟩ := one lt.le; unfold outputAt; change (alg5Cfg G id lab adv R T r v).bind _ = none; rw [hs]; simp [alg5,eq,lt.ne]
end

theorem checked {V L : Type} [Fintype V] (n cID Δ R T : ℕ) (hΔ : 2 ≤ Δ)
    (hR : 1 ≤ R) (hT : 1 ≤ T) (G : SimpleGraph V) (id : V → ℕ) (lab : V → L)
    (hG : StandingGraph n cID id) (hdeg : MaxDegLe G Δ) (adv : Adversary V) (v : V)
    (hv : adv.alive (R + T) v) :
    (∃ H, outputAt G id lab (alg5 R T) adv (R + T) v = some H) ∧
    ∀ t < R + T, outputAt G id lab (alg5 R T) adv t v = none := by
  exact rpFirst G id lab adv R T hv


end M17
namespace M18
section
variable {V L O : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (P : NodeProgram L O) (a : Adversary V)
private theorem live_cfg (t : ℕ) (v : V) : (∃ s, config G id lab P a t v = some s) ↔ a.alive t v := by
  classical
  induction t with
  | zero => by_cases h : a.crashTime v = some 0
            · simp [config,h,Adversary.alive]
            · simp [config,h,Adversary.alive]; intro s hs; cases s <;> simp_all
  | succ t ih =>
    have step : a.alive (t+1) v ↔ a.crashTime v ≠ some (t+1) ∧ a.alive t v := by
      unfold Adversary.alive; constructor
      · intro h; exact ⟨fun e => (Nat.lt_irrefl _ (h _ e)),fun s hs => Nat.lt_trans (Nat.lt_succ_self _) (h _ hs)⟩
      · rintro ⟨ne,h⟩ s e; have := h s e; by_contra! hh; exact ne (by convert e using 2 <;> omega)
    rw [step,← ih]; by_cases h : a.crashTime v = some (t+1) <;> simp [config,h]
end

section
variable {W : Type} (H : SimpleGraph W) (id : W → ℕ) (X : Set W) (adv : Adversary W)
private theorem aliveEarlier {i j} {w : W} (h : adv.alive j w) (ij : i ≤ j) : adv.alive i w := fun s e => lt_of_le_of_lt ij (h s e)
end
section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (adv : Adversary V) (R T : ℕ)
private theorem rpTime {r v s} (rle : r ≤ R+T) (hs : alg5Cfg G id lab adv R T r v = some s) : s.round = r ∧ s.me = id v := by
  classical
  induction r generalizing s with
  | zero => unfold alg5Cfg config at hs; split at hs <;> simp_all [alg5] <;> subst s <;> simp
  | succ r ih =>
    change (if adv.crashTime v = some (r+1) then none else (alg5Cfg G id lab adv R T r v).map _) = some s at hs
    split at hs; · contradiction
    cases hh : alg5Cfg G id lab adv R T r v with
    | none => rw [hh] at hs; contradiction
    | some z =>
      rw [hh] at hs; injection hs with eq; subst s; have ⟨time,me⟩ := ih (by omega) hh
      simp [alg5,time,me,show r < R+T by omega]; split <;> simp [me,time]
private theorem rpFirst {v} (hv : adv.alive (R+T) v) : (∃ H, outputAt G id lab (alg5 R T) adv (R+T) v = some H) ∧ ∀ r < R+T, outputAt G id lab (alg5 R T) adv r v = none := by
  classical
  have one {r} (le : r ≤ R+T) : ∃ s, alg5Cfg G id lab adv R T r v = some s ∧ s.round=r := by
    obtain ⟨s,hs⟩ := (live_cfg G id lab (alg5 R T) adv r v).mpr (aliveEarlier adv hv le); exact ⟨s,hs,(rpTime G id lab adv R T le hs).1⟩
  constructor
  · obtain ⟨s,hs,eq⟩ := one le_rfl; unfold outputAt; change ∃ H, (alg5Cfg G id lab adv R T (R+T) v).bind _ = some H; rw [hs]; simp [alg5,eq]
  · intro r lt; obtain ⟨s,hs,eq⟩ := one lt.le; unfold outputAt; change (alg5Cfg G id lab adv R T r v).bind _ = none; rw [hs]; simp [alg5,eq,lt.ne]
end

theorem checked : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∃ C : ℕ,
    ∀ {V L : Type} [Fintype V] (n cID Δ R T : ℕ), 2 ≤ Δ → 1 ≤ R →
    ∀ (G : SimpleGraph V) (id : V → ℕ) (lab : V → L), StandingGraph n cID id → MaxDegLe G Δ →
    ∀ adv : Adversary V, Choice2 c Δ R T adv →
      (∀ v, adv.alive (R + T) v → ∃ H, outputAt G id lab (alg5 R T) adv (R + T) v = some H) ∧
      (3 ≤ Δ → T = Δ * ∑ i ∈ Finset.range R, (Δ - 1) ^ i → R + T ≤ C * (Δ - 1) ^ R) ∧
      (∀ f, 1 ≤ f → T = c * Δ * R * f → R + T ≤ C * (Δ * R * f)) ∧
      (Δ = 2 → T = 2 * R → R + T = 3 * R) := by
  refine ⟨1,fun c hc => ⟨c+4,?_⟩⟩
  intro V L _ n cID Δ R T hΔ hR G id lab hG deg a _
  refine ⟨fun v hv => (rpFirst G id lab a R T hv).1,?_,?_,?_⟩
  · intro big eq; subst T; let b := Δ-1; have b2 : 2≤b := by dsimp [b]; omega
    have bd : Δ + 3 ≤ 3*b := by dsimp [b]; omega
    have geo (k : ℕ) : 3 + Δ * ∑ i ∈ Finset.range k, b^i ≤ 3*b^k := by
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ,Nat.mul_add,pow_succ]; have step := Nat.mul_le_mul_right (b^k) bd; nlinarith only [step,ih]
    have cap (k : ℕ) : k+1 ≤ b^k := by induction k with
                                         | zero => simp
                                         | succ k ih => rw [pow_succ]; nlinarith [Nat.mul_le_mul_left (b^k) b2]
    change R + Δ * ∑ i ∈ Finset.range R, b^i ≤ (c+4)*b^R; nlinarith [geo R,cap R]
  · intro f hf eq; subst T; have d := Nat.mul_le_mul_right R hΔ; have f' := Nat.mul_le_mul_left (Δ*R) hf; simp at f'; nlinarith only [d,f',Nat.mul_assoc c Δ R,Nat.mul_assoc c (Δ*R) f,Nat.mul_assoc (c*Δ) R f]
  · intro _ eq; omega


end M18
namespace M19
namespace M8
section
variable {V L O : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (P : NodeProgram L O) (a : Adversary V)
private theorem live_cfg (t : ℕ) (v : V) : (∃ s, config G id lab P a t v = some s) ↔ a.alive t v := by
  classical
  induction t with
  | zero => by_cases h : a.crashTime v = some 0
            · simp [config,h,Adversary.alive]
            · simp [config,h,Adversary.alive]; intro s hs; cases s <;> simp_all
  | succ t ih =>
    have step : a.alive (t+1) v ↔ a.crashTime v ≠ some (t+1) ∧ a.alive t v := by
      unfold Adversary.alive; constructor
      · intro h; exact ⟨fun e => (Nat.lt_irrefl _ (h _ e)),fun s hs => Nat.lt_trans (Nat.lt_succ_self _) (h _ hs)⟩
      · rintro ⟨ne,h⟩ s e; have := h s e; by_contra! hh; exact ne (by convert e using 2 <;> omega)
    rw [step,← ih]; by_cases h : a.crashTime v = some (t+1) <;> simp [config,h]
end

section
variable {W : Type} (H : SimpleGraph W) (id : W → ℕ) (X : Set W) (adv : Adversary W)
private theorem aliveEarlier {i j} {w : W} (h : adv.alive j w) (ij : i ≤ j) : adv.alive i w := fun s e => lt_of_le_of_lt ij (h s e)
end
section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (a : Adversary V) (t : ℕ)
private noncomputable abbrev cfg := gatherCfg G id lab a t
private def has (r : ℕ) (v : V) (σ : CrashLocal.ConsNbhd.Star L) := ∃ s, cfg G id lab a t r v = some s ∧ σ ∈ s.K
private theorem clock {r v s} (rt : r ≤ t) (h : cfg G id lab a t r v = some s) : s.round = r := by
  classical
  induction r generalizing s with
  | zero => unfold cfg gatherCfg config at h; split at h <;> simp_all [gather,gatherThen] <;> subst s <;> rfl
  | succ r ih =>
    change (if a.crashTime v = some (r+1) then none else (cfg G id lab a t r v).map _) = some s at h
    split at h
    · contradiction
    · cases hz : cfg G id lab a t r v with
      | none => rw [hz] at h; contradiction
      | some z => rw [hz] at h; injection h with h; subst s; have eq := ih (by omega) hz; simp [gather,gatherThen,eq,show r<t by omega]
private theorem initHas (v : V) (σ : CrashLocal.ConsNbhd.Star L) : has G id lab a t 0 v σ ↔ a.alive 0 v ∧ σ = starOf G id lab v := by
  classical
  unfold has cfg gatherCfg config; by_cases e : a.crashTime v = some 0
  · simp [e,Adversary.alive]
  · have live : a.alive 0 v := by intro s hs; cases s <;> simp_all
    simp [e,live,gather,gatherThen,starOf]
private def edgeOK (r : ℕ) (u v : V) := G.Adj u v ∧ (a.crashTime u = some r → a.delivered u v)
private theorem msgHas {r u v σ} (rt : r < t) :
    (∃ M : Set (CrashLocal.ConsNbhd.Star L), msgFrom G id (gather (L:=L) t) a (cfg G id lab a t r) (r+1) u v = some M ∧ σ ∈ M) ↔ edgeOK G a (r+1) u v ∧ has G id lab a t r u σ := by
  classical
  unfold msgFrom edgeOK has
  split
  next he =>
    cases hs : cfg G id lab a t r u with
    | none => simp [he.1,he.2,Option.map]
    | some s => simp [he.1,he.2,Option.map,gather,gatherThen,clock G id lab a t rt.le hs,rt]; exact fun _ => he.2
  next he => simp [he]
private theorem hasStep (inj : Function.Injective id) {r v σ} (rt : r<t) :
    has G id lab a t (r+1) v σ ↔ a.alive (r+1) v ∧ (has G id lab a t r v σ ∨ ∃ u, edgeOK G a (r+1) u v ∧ has G id lab a t r u σ) := by
  classical
  let c := cfg G id lab a t r
  have inb : (∃ (i : ℕ) (M : Set (CrashLocal.ConsNbhd.Star L)), inbox G id (gather t) a c (r+1) v i = some M ∧ σ ∈ M) ↔ ∃ u, edgeOK G a (r+1) u v ∧ has G id lab a t r u σ := by
    unfold inbox; constructor
    · rintro ⟨i,M,hi,hm⟩; split at hi
      next h => exact ⟨h.choose,(msgHas G id lab a t rt).mp ⟨M,hi,hm⟩⟩
      next => contradiction
    · rintro ⟨u,hu⟩; obtain ⟨M,hh,hm⟩ := (msgHas G id lab a t rt).mpr hu
      refine ⟨id u,M,?_,hm⟩; split
      next h => rwa [inj h.choose_spec]
      next h => exact (h ⟨_,rfl⟩).elim
  by_cases hv : a.alive (r+1) v
  · have ne : a.crashTime v ≠ some (r+1) := fun e => Nat.lt_irrefl _ (hv _ e)
    obtain ⟨s,hs⟩ := (live_cfg G id lab (gather t) a r v).mpr (aliveEarlier a hv (Nat.le_succ _)); change c v = some s at hs
    have current : has G id lab a t r v σ ↔ σ ∈ s.K := by unfold has; change (∃ z,c v = some z ∧ _) ↔ _; rw [hs]; exact ⟨fun ⟨_,e,h⟩ => Option.some.inj e ▸ h,fun h => ⟨_,rfl,h⟩⟩
    have nextCfg : cfg G id lab a t (r+1) v = some ((gather t).update s (inbox G id (gather t) a c (r+1) v)) := by change (if _ then none else (c v).map _) = _; simp [ne,hs]; rfl
    rw [← inb,current]; unfold has; simp [nextCfg,hv,gather,gatherThen,clock G id lab a t rt.le hs,rt]
  · exact ⟨fun ⟨s,hs,_⟩ => (hv ((live_cfg G id lab (gather t) a _ _).mp ⟨s,hs⟩)).elim,fun h => (hv h.1).elim⟩
end

section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (a : Adversary V) (t : ℕ) (inj : Function.Injective id)
include inj in
private theorem zeroStar {v x} : holdsStar G id lab a t 0 v x ↔ a.alive 0 v ∧ x=v := by
  change has _ _ _ _ _ _ _ _ ↔ _; rw [initHas]; constructor
  · rintro ⟨h,e⟩; exact ⟨h,inj (congrArg CrashLocal.ConsNbhd.Star.root e)⟩
  · rintro ⟨h,rfl⟩; exact ⟨h,rfl⟩
include inj in
private theorem keepStar {i k v x} (h : holdsStar G id lab a t i v x) (ik : i ≤ k) (kt : k ≤ t) (alive : a.alive k v) : holdsStar G id lab a t k v x := by
  induction k,ik using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact (hasStep G id lab a t inj (by omega)).mpr ⟨alive,Or.inl (ih (by omega) (aliveEarlier a alive (by omega)))⟩
include inj in
private theorem owns {k v} (kt : k ≤ t) (av : a.alive k v) : holdsStar G id lab a t k v v := keepStar G id lab a t inj ((zeroStar G id lab a t inj).mpr ⟨aliveEarlier a av (Nat.zero_le _),rfl⟩) (Nat.zero_le _) kt av
private theorem starLive {k v x} (h : holdsStar G id lab a t k v x) : a.alive k v := (live_cfg G id lab (gather t) a k v).mp ⟨_,h.choose_spec.1⟩
include inj in
private theorem deliverStar {k u v x} (kt : k<t) (e : edgeOK G a (k+1) u v) (hv : a.alive (k+1) v) (h : holdsStar G id lab a t k u x) : holdsStar G id lab a t (k+1) v x := (hasStep G id lab a t inj kt).mpr ⟨hv,Or.inr ⟨u,e,h⟩⟩
private theorem goodEdge {k u v} (e : G.Adj u v) (hu : a.alive k u) : edgeOK G a k u v := ⟨e,fun hh => (Nat.lt_irrefl _ (hu _ hh)).elim⟩
include inj in
private theorem chain {r v x} (rt : r ≤ t) (h : firstLearns G id lab a t r v x) :
    ∃ p : ℕ → V, p 0 = x ∧ p r = v ∧ (∀ i ≤ r, firstLearns G id lab a t i (p i) x) ∧
      (∀ i < r, G.Adj (p i) (p (i+1))) ∧ (∀ i, 1 ≤ i → i ≤ r → receivesStar G id lab a t i (p (i-1)) (p i) x) ∧
      ∀ i ≤ r, holdsStar G id lab a t r v (p i) := by
  induction r generalizing v with
  | zero =>
    obtain ⟨av,eq⟩ := (zeroStar G id lab a t inj).mp h.1; subst x
    refine ⟨fun _ => v,rfl,rfl,?_,by simp,by omega,?_⟩
    · intro i hi; obtain rfl : i=0 := by omega
      exact h
    · intro i _; exact h.1
  | succ r ih =>
    have lt : r<t := by omega
    obtain ⟨av,st⟩ := (hasStep G id lab a t inj lt).mp h.1
    obtain ⟨u,edge,hu⟩ := st.resolve_left (h.2 r (Nat.lt_succ_self _))
    have au := starLive G id lab a t hu
    have fu : firstLearns G id lab a t r u x := ⟨hu,fun j jr hj => h.2 (j+1) (by omega) (deliverStar G id lab a t inj (by omega) (goodEdge G a edge.1 (aliveEarlier a au jr)) (aliveEarlier a av (by omega)) hj)⟩
    obtain ⟨p,head,tail,first,adj,recs,known⟩ := ih lt.le fu
    let q i := if i ≤ r then p i else v
    have old i (hi : i≤r) : q i = p i := if_pos hi
    have last : q (r+1) = v := if_neg (by omega)
    have recV : receivesStar G id lab a t (r+1) u v x := ⟨edge.1,av,(msgHas G id lab a t lt).mpr ⟨edge,hu⟩⟩
    refine ⟨q,(old 0 (by omega)).trans head,last,?_,?_,?_,?_⟩
    · intro i hi; by_cases e : i≤r; rw [old i e]; exact first i e
      obtain rfl : i = r+1 := by omega
      rwa [last]
    · intro i hi; by_cases e : i<r; rw [old i e.le,old (i+1) e]; exact adj i e
      have eq : i=r := by omega
      subst i; rw [old r le_rfl,tail,last]; exact edge.1
    · intro i lo hi; by_cases e : i≤r; rw [old i e,old (i-1) (by omega)]; exact recs i lo e
      obtain rfl : i=r+1 := by omega
      simpa only [Nat.add_sub_cancel,last,old r le_rfl,tail] using recV
    · intro i hi; by_cases e : i≤r; rw [old i e]; exact deliverStar G id lab a t inj lt edge av (known i e)
      obtain rfl : i=r+1 := by omega
      rw [last]; exact owns G id lab a t inj rt av
end

section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (a : Adversary V) (t : ℕ) (inj : Function.Injective id)
include inj in
private theorem genuine {r v σ} (rt : r ≤ t) (h : has G id lab a t r v σ) : ∃ x, σ = starOf G id lab x := by
  induction r generalizing v with
  | zero => exact ⟨v,((initHas G id lab a t v σ).mp h).2⟩
  | succ r ih => rcases ((hasStep G id lab a t inj (by omega)).mp h).2 with old|⟨_,_,old⟩ <;> exact ih (by omega) old
include inj in
private theorem decode (v : V) (hv : a.alive t v) : Represents id lab (reconstruct (Kset G id lab a t v)) ((⊤ : G.Subgraph).induce (Qset G id lab a t v)) := by
  classical
  obtain ⟨s,hs⟩ := (live_cfg G id lab (gather t) a t v).mpr hv
  change gatherCfg G id lab a t t v = some s at hs
  let Q := Qset G id lab a t v
  have spec σ : has G id lab a t t v σ ↔ σ ∈ s.K := by
    unfold has cfg; rw [hs]; constructor
    · rintro ⟨z,e,h⟩; obtain rfl := Option.some.inj e; exact h
    · intro h; exact ⟨_,rfl,h⟩
  have image : s.K = starOf G id lab '' Q := by
    ext σ; constructor
    · intro h; obtain ⟨x,rfl⟩ := genuine G id lab a t inj le_rfl ((spec _).mpr h); exact ⟨x,(spec _).mpr h,rfl⟩
    · rintro ⟨x,h,rfl⟩; exact (spec _).mp h
  have keq : Kset G id lab a t v = starOf G id lab '' Q := by simpa [Kset,hs] using image
  rw [keq]; change Represents id lab (reconstruct (starOf G id lab '' Q)) ((⊤ : G.Subgraph).induce Q)
  refine ⟨?_,?_,?_⟩
  · ext j; constructor
    · rintro ⟨_,⟨u,hu,rfl⟩,e⟩; exact ⟨u,hu,e⟩
    · rintro ⟨u,hu,rfl⟩; exact ⟨_,⟨u,hu,rfl⟩,rfl⟩
  · ext e; constructor
    · rintro ⟨_,⟨u,hu,rfl⟩,_,⟨w,hw,rfl⟩,⟨j,hj,he⟩,rfl⟩
      have ej : j=w := inj he
      subst j
      exact ⟨s(u,w),⟨hu,hw,hj⟩,rfl⟩
    · rintro ⟨e,he,rfl⟩; induction e using Sym2.inductionOn with
      | _ u w => exact ⟨_,⟨u,he.1,rfl⟩,_,⟨w,he.2.1,rfl⟩,⟨w,he.2.2,rfl⟩,rfl⟩
  · intro u hu; unfold reconstruct; dsimp only; split
    next h =>
      obtain ⟨w,hw,eq⟩ := h.choose_spec.1
      have same : w=u := inj ((congrArg CrashLocal.ConsNbhd.Star.root eq).trans h.choose_spec.2)
      rw [← eq,same]; rfl
    next h => exact (h ⟨_,⟨u,hu,rfl⟩,rfl⟩).elim
end

private theorem pathWalk {V : Type} (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) (e : ∀ j<n, G.Adj (p j) (p (j+1))) :
    ∃ walk : G.Walk (p n) (p 0), walk.length = n ∧ ∀ z ∈ walk.support, ∃ i ≤ n, p i=z := by
  induction n with
  | zero => exact ⟨.nil,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨w,len,mem⟩ := ih (fun j hj => e j (by omega)); refine ⟨.cons (e n (by omega)).symm w,by simp [len],?_⟩
    intro z hz; rcases List.mem_cons.mp hz with eq|old
    · exact ⟨_,le_rfl,eq.symm⟩
    · obtain ⟨i,hi,rfl⟩ := mem z old; exact ⟨_,by omega,rfl⟩


theorem checked {V L : Type} [Fintype V] (n cID : ℕ) (G : SimpleGraph V)
    (id : V → ℕ) (lab : V → L) (hG : StandingGraph n cID id) (t : ℕ) (adv : Adversary V) :
    (∀ v, adv.alive t v →
      (ballIn G {w | adv.alive t w} v t ⊆ Qset G id lab adv t v ∧
        Qset G id lab adv t v ⊆ gBall G v t) ∧
      (∀ x r, r ≤ t → firstLearns G id lab adv t r v x →
        ∃ p : ℕ → V, p 0 = x ∧ p r = v ∧ Set.InjOn p (Set.Iic r) ∧
          (∀ i < r, G.Adj (p i) (p (i + 1))) ∧
          (∀ i, 1 ≤ i → i ≤ r → firstLearns G id lab adv t i (p i) x ∧
            receivesStar G id lab adv t i (p (i - 1)) (p i) x) ∧
          (∀ i ≤ r, p i ∈ Qset G id lab adv t v)) ∧
      (∀ x ∈ Qset G id lab adv t v, x ∈ ballIn G (Qset G id lab adv t v) v t)) ∧
    (∀ v x r, r ≤ t → firstLearns G id lab adv t r v x →
      ∃ p : ℕ → V, p 0 = x ∧ p r = v ∧ Set.InjOn p (Set.Iic r) ∧
        (∀ i < r, G.Adj (p i) (p (i + 1))) ∧
        (∀ i, 1 ≤ i → i ≤ r → firstLearns G id lab adv t i (p i) x ∧
          receivesStar G id lab adv t i (p (i - 1)) (p i) x)) ∧
    (∀ v, adv.alive t v →
      Represents id lab (reconstruct (Kset G id lab adv t v))
        ((⊤ : G.Subgraph).induce (Qset G id lab adv t v))) ∧
    ((∀ v, adv.crashTime v = none) → ∀ v, Qset G id lab adv t v = gBall G v t) := by
  classical
  have inj := hG.2.1
  let Q := Qset G id lab adv t
  have overlap {v x} (h : x ∈ ballIn G {w | adv.alive t w} v t) : x ∈ Q v := by
    obtain ⟨p,pt,live⟩ := h
    have go {v x} (w : G.Walk v x) (wt : w.length ≤ t) (alive : ∀ z ∈ w.support, adv.alive t z) : holdsStar G id lab adv t w.length v x := by
      induction w with
      | nil => exact owns G id lab adv t inj (Nat.zero_le _) (aliveEarlier _ (alive _ (by simp)) (Nat.zero_le _))
      | @cons v u x edge w ih =>
        have lt : w.length < t := by simpa using wt
        have au := alive u (by simp [w.start_mem_support]); have av := alive v (by simp)
        exact deliverStar G id lab adv t inj lt (goodEdge G adv edge.symm (aliveEarlier _ au lt)) (aliveEarlier _ av lt) (ih lt.le (fun z hz => alive z (by simp [hz])))
    exact keepStar G id lab adv t inj (go p pt live) pt le_rfl (live _ p.start_mem_support)
  have getsWalk {v x} (hv : adv.alive t v) (hx : x ∈ Q v) : x ∈ ballIn G (Q v) v t := by
    have ex : ∃ j, holdsStar G id lab adv t j v x := ⟨t,hx⟩
    have lim : Nat.find ex ≤ t := Nat.find_min' ex hx
    obtain ⟨p,head,tail,_,adj,_,known⟩ := chain G id lab adv t inj lim ⟨Nat.find_spec ex,fun i hi => Nat.find_min ex hi⟩
    obtain ⟨w,len,mem⟩ := pathWalk G p _ adj
    have res : p 0 ∈ ballIn G (Q v) (p (Nat.find ex)) t := by
      refine ⟨w,by simpa only [len] using lim,?_⟩; intro z hz; obtain ⟨i,hi,rfl⟩ := mem z hz
      exact keepStar G id lab adv t inj (known i hi) lim le_rfl hv
    simpa only [head,tail] using res
  have outer {v x} (hv : adv.alive t v) (hx : x ∈ Q v) : x ∈ gBall G v t := by
    obtain ⟨w,le,_⟩ := getsWalk hv hx; exact (G.edist_le w).trans (by exact_mod_cast le)
  have nodup {p : ℕ → V} {r x} (all : ∀ i≤r, firstLearns G id lab adv t i (p i) x) : Set.InjOn p (Set.Iic r) := by
    intro i hi j hj eq; have u := all i hi; have v := all j hj; rcases lt_trichotomy i j with lt|e|gt
    · exact (v.2 i lt (eq ▸ u.1)).elim
    · exact e
    · exact (u.2 j gt (eq.symm ▸ v.1)).elim
  refine ⟨?_,?_,fun v hv => decode G id lab adv t inj v hv,?_⟩
  · intro v hv; refine ⟨⟨fun _ hx => overlap hx,fun _ hx => outer hv hx⟩,?_,fun _ hx => getsWalk hv hx⟩
    intro x r rt h; obtain ⟨p,head,tail,first,adj,rec,known⟩ := chain G id lab adv t inj rt h
    exact ⟨p,head,tail,nodup first,adj,fun i il ir => ⟨first i ir,rec i il ir⟩,fun i hi => keepStar G id lab adv t inj (known i hi) rt le_rfl hv⟩
  · intro v x r rt h; obtain ⟨p,head,tail,first,adj,rec,_⟩ := chain G id lab adv t inj rt h
    exact ⟨p,head,tail,nodup first,adj,fun i il ir => ⟨first i ir,rec i il ir⟩⟩
  · intro safe v; have alive (z : V) : adv.alive t z := by intro s hs; simp [safe z] at hs
    ext x; constructor
    · exact outer (alive v)
    · intro hx; change G.edist v x ≤ (t:ℕ∞) at hx
      have ne : G.edist v x ≠ ⊤ := ne_top_of_le_ne_top (by simp) hx
      obtain ⟨w,eq⟩ := SimpleGraph.exists_walk_of_edist_ne_top ne
      exact overlap ⟨w,by rw [← eq] at hx; exact_mod_cast hx, fun z _ => alive z⟩


end M8
section
variable {L : Type} (H : View L)
private theorem ballGrow (x r : ℕ) : H.ballSet x r ⊆ H.ballSet x (r+1) := fun _ h => Or.inl h
private theorem ballMono (x : ℕ) {i j : ℕ} (h : i ≤ j) : H.ballSet x i ⊆ H.ballSet x j := by
  induction j,h using Nat.le_induction with
  | base => rfl
  | succ k _ ih => exact ih.trans (ballGrow H x k)
private theorem selfBall {x : ℕ} (h : x ∈ H.nodes) (r : ℕ) : x ∈ H.ballSet x r := ballMono H x (Nat.zero_le r) ⟨rfl,h⟩
private theorem ballNodes (x k : ℕ) : H.ballSet x k ⊆ H.nodes := by
  induction k with
  | zero => rintro _ ⟨rfl,h⟩; exact h
  | succ k ih => rintro _ (h|h); exact ih h; exact h.1
private theorem neighborBall {x y : ℕ} (hx : x ∈ H.nodes) (e : s(x,y) ∈ H.edges) (r : ℕ) : H.ballSet y r ⊆ H.ballSet x (r+1) := by
  induction r with
  | zero => rintro z ⟨rfl,hz⟩; exact Or.inr ⟨hz,x,⟨rfl,hx⟩,e⟩
  | succ r ih =>
    rintro z (old|⟨hz,b,hb,edge⟩); exact Or.inl (ih old); exact Or.inr ⟨hz,b,ih hb,edge⟩
private theorem trimBall (S : Set ℕ) (x k : ℕ) (keep : H.ballSet x k ⊆ S) : (H.induce S).ballSet x k = H.ballSet x k := by
  induction k with
  | zero => ext z; change (z=x ∧ x ∈ H.nodes ∩ S) ↔ (z=x ∧ x ∈ H.nodes); exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,keep ⟨rfl,h.2⟩⟩⟩
  | succ k ih =>
    have small := (ballGrow H x k).trans keep
    simp only [View.ballSet,ih small]; ext z; constructor
    · rintro (h|⟨hz,b,hb,he⟩); exact Or.inl h; exact Or.inr ⟨hz.1,b,hb,he.1⟩
    · rintro (h|⟨hz,b,hb,he⟩); exact Or.inl h
      have sz := keep (Or.inr ⟨hz,b,hb,he⟩); exact Or.inr ⟨⟨hz,sz⟩,b,hb,he,by simpa using And.intro (small hb) sz⟩
private theorem doubleTrim {S T : Set ℕ} (ts : T ⊆ S) : (H.induce S).induce T = H.induce T := by
  unfold View.induce; congr 1
  · ext i; change ((_ ∧ _) ∧ _) ↔ _ ∧ _; exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,ts h.2⟩,h.2⟩⟩
  · ext e; change ((_ ∧ _) ∧ _) ↔ _ ∧ _; exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun i hi => ts (h.2 i hi)⟩,h.2⟩⟩
private theorem compareTrim {x y R : ℕ} (hr : 1 ≤ R) (hx : x ∈ H.nodes) (hy : y ∈ H.nodes) (edge : s(x,y) ∈ H.edges) :
    let U := H.induce (H.ballSet x R); let V := H.induce (H.ballSet y R)
    View.LabEq (U.induce (U.compSet R x y)) (V.induce (V.compSet R x y)) := by
  have k : R-1+1 = R := by omega
  have xx := ballMono H x (Nat.sub_le R 1); have yy := ballMono H y (Nat.sub_le R 1)
  have xy := neighborBall H hx edge (R-1); have yx := neighborBall H hy (by rw [Sym2.eq_swap]; exact edge : s(y,x) ∈ H.edges) (R-1)
  rw [k] at xy yx; dsimp only; simp only [View.compSet,trimBall H _ _ _ xx,trimBall H _ _ _ yy,trimBall H _ _ _ xy,trimBall H _ _ _ yx,
    doubleTrim H (Set.union_subset xx xy),doubleTrim H (Set.union_subset yx yy)]
  exact ⟨rfl,rfl,fun _ _ => rfl⟩
end

section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (H : View L) (U : Set V) (inj : Function.Injective id)
private abbrev induced (A : Set V) := (⊤ : G.Subgraph).induce A
variable (rep : Represents id lab H (induced G U))
include rep inj in
private theorem codedEdge {u v} : s(id u,id v) ∈ H.edges ↔ u ∈ U ∧ v ∈ U ∧ G.Adj u v := by
  rw [rep.2.1]; constructor
  · rintro ⟨e,he,eq⟩; have eq' : e = s(u,v) := Sym2.map.injective inj eq; subst e; exact he
  · intro h; exact ⟨s(u,v),h,rfl⟩
include rep inj in
private theorem repCut (S : Set ℕ) : Represents id lab (H.induce S) (induced G (U ∩ id ⁻¹' S)) := by
  refine ⟨?_,?_,fun v hv => rep.2.2 v hv.1⟩
  · ext k; change (k ∈ H.nodes ∧ k ∈ S) ↔ ∃ v ∈ U ∩ id ⁻¹' S, id v = k
    rw [rep.1]; constructor
    · rintro ⟨⟨v,hv,rfl⟩,hk⟩; exact ⟨v,⟨hv,hk⟩,rfl⟩
    · rintro ⟨v,⟨hv,hk⟩,rfl⟩; exact ⟨⟨v,hv,rfl⟩,hk⟩
  · ext e; constructor
    · rintro ⟨he,cut⟩; rw [rep.2.1] at he; obtain ⟨b,hb,rfl⟩ := he
      induction b using Sym2.inductionOn with
      | _ u v => exact ⟨s(u,v),⟨⟨hb.1,cut (id u) (by simp)⟩,⟨hb.2.1,cut (id v) (by simp)⟩,hb.2.2⟩,rfl⟩
    · rintro ⟨b,hb,rfl⟩; induction b using Sym2.inductionOn with
      | _ u v => exact ⟨(codedEdge G id lab H U inj rep).mpr ⟨hb.1.1,hb.2.1.1,hb.2.2⟩,by simpa using And.intro hb.1.2 hb.2.1.2⟩
include rep inj in
private theorem ballModel (v : V) (k : ℕ) : H.ballSet (id v) k = id '' ballIn G U v k := by
  induction k with
  | zero =>
    ext j; constructor
    · rintro ⟨rfl,hv⟩; rw [rep.1] at hv; obtain ⟨u,hu,eq⟩ := hv; have e := inj eq; subst u; exact ⟨v,⟨.nil,by simp,by simpa using hu⟩,rfl⟩
    · rintro ⟨w,⟨p,hp,inside⟩,rfl⟩; cases p with
      | nil => exact ⟨rfl,rep.1 ▸ Set.mem_image_of_mem _ (inside _ (by simp))⟩
      | cons => simp at hp
  | succ k ih =>
    ext j; constructor
    · rintro (old|⟨hj,b,hb,edge⟩)
      · rw [ih] at old; obtain ⟨z,⟨p,pl,mem⟩,rfl⟩ := old; exact ⟨z,⟨p,by omega,mem⟩,rfl⟩
      · rw [rep.1] at hj; obtain ⟨z,hz,rfl⟩ := hj; rw [ih] at hb; obtain ⟨u,⟨p,pl,mem⟩,rfl⟩ := hb
        obtain ⟨_,_,e⟩ := (codedEdge G id lab H U inj rep).mp edge
        exact ⟨z,⟨p.concat e,by simp; omega,by intro y hy; rw [SimpleGraph.Walk.support_concat,List.mem_append] at hy; rcases hy with h|h; exact mem y h; simpa [List.mem_singleton.mp h] using hz⟩,rfl⟩
    · rintro ⟨w,⟨p,pl,mem⟩,rfl⟩
      induction p using SimpleGraph.Walk.concatRec with
      | Hnil => exact Or.inl (selfBall H (rep.1 ▸ ⟨_,mem _ (by simp),rfl⟩) k)
      | Hconcat p e _ =>
        rw [SimpleGraph.Walk.support_concat] at mem; simp only [SimpleGraph.Walk.length_concat] at pl
        have old : ∀ z ∈ p.support, z ∈ U := fun z hz => mem z (List.mem_append_left _ hz)
        have h1 := old _ p.end_mem_support; have h2 := mem _ (List.mem_append_right _ (List.mem_singleton_self _))
        exact Or.inr ⟨rep.1 ▸ ⟨_,h2,rfl⟩,_,ih ▸ ⟨_,⟨p,by omega,old⟩,rfl⟩,(codedEdge G id lab H U inj rep).mpr ⟨h1,h2,e⟩⟩
end

section
variable {V L Out : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (a : Adversary V) (t : ℕ) (fin : ℕ → Set (CrashLocal.ConsNbhd.Star L) → Out)
private theorem gatherAgree (r : ℕ) : config G id lab (gatherThen t fin) a r = gatherCfg G id lab a t r := by
  induction r with
  | zero => rfl
  | succ r ih => funext v; unfold gatherCfg; simp only [config,ih]; rfl
private theorem myID {r v s} (h : gatherCfg G id lab a t r v = some s) : s.me = id v := by
  classical
  induction r generalizing s with
  | zero => unfold gatherCfg config at h; split at h <;> simp_all [gather,gatherThen] <;> subst s <;> rfl
  | succ r ih =>
    change (if a.crashTime v = some (r+1) then none else (gatherCfg G id lab a t r v).map _) = some s at h
    split at h; · contradiction
    cases hz : gatherCfg G id lab a t r v with
    | none => rw [hz] at h; contradiction
    | some z => rw [hz] at h; injection h with he; subst s; have h := ih hz; dsimp [gather,gatherThen]; split <;> exact h
private theorem gatherResult {r v} (rt : r ≤ t) (alive : a.alive r v) : outputAt G id lab (gatherThen t fin) a r v =
    if r=t then some (fin (id v) (Kset G id lab a t v)) else none := by
  classical
  obtain ⟨s,hs⟩ := (M8.live_cfg G id lab (gather t) a r v).mpr alive
  change gatherCfg G id lab a t r v = some s at hs
  unfold outputAt; rw [gatherAgree,hs]; change (if s.round=t then some (fin s.me s.K) else none) = _
  rw [M8.clock G id lab a t rt hs,myID G id lab a t hs]; by_cases h : r=t; subst r; simp [Kset,hs]; simp [h]
end

private theorem indexedRoute {V : Type} (G : SimpleGraph V) (p : ℕ → V) (r : ℕ) (unique : Set.InjOn p (Set.Iic r)) (edge : ∀ i<r, G.Adj (p i) (p (i+1))) :
    ∃ w : G.Walk (p r) (p 0), w.length = r ∧ w.IsPath ∧ ∀ z ∈ w.support, ∃ i ≤ r, p i = z := by
  induction r with
  | zero => exact ⟨.nil,rfl,by simp,by simp⟩
  | succ r ih =>
    obtain ⟨w,len,path,mem⟩ := ih (unique.mono (Set.Iic_subset_Iic.mpr (Nat.le_succ _))) (fun i hi => edge i (by omega))
    refine ⟨.cons (edge r (by omega)).symm w,by simp [len],?_,?_⟩
    · rw [SimpleGraph.Walk.cons_isPath_iff]; refine ⟨path,?_⟩; intro h; obtain ⟨i,hi,eq⟩ := mem _ h
      have same := unique (show i≤r+1 by omega) (show r+1≤r+1 by omega) eq; omega
    · intro z hz; rcases List.mem_cons.mp hz with eq|h; exact ⟨_,le_rfl,eq.symm⟩; obtain ⟨i,hi,rfl⟩ := mem _ h; exact ⟨_,by omega,rfl⟩
private theorem onlyPath {V : Type} (G : SimpleGraph V) {r : ℕ} (girth : ((2*r : ℕ) : ℕ∞) < G.egirth) {x y} {p q : G.Walk x y} (hp : p.IsPath) (hq : q.IsPath) (lp : p.length ≤ r) (lq : q.length ≤ r) : p=q := by
  by_contra ne; obtain ⟨_,_,_,c,hc,le⟩ := hp.exists_isCycle_length_le_add_of_ne hq ne
  exact (not_le_of_gt girth) ((SimpleGraph.egirth_le_length hc).trans (by exact_mod_cast (show c.length ≤ 2*r by omega)))
private theorem closeWalk {V : Type} (G : SimpleGraph V) {x y : V} {k : ℕ} (h : y ∈ gBall G x k) : ∃ w : G.Walk x y, w.length ≤ k := by
  change G.edist x y ≤ (k:ℕ∞) at h; obtain ⟨w,eq⟩ := SimpleGraph.exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by simp) h); exact ⟨w,by rw [← eq] at h; exact_mod_cast h⟩
private theorem shareNear {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (adv : Adversary V) {R : ℕ} (hr : 1≤R) (girth : ((2*R : ℕ) : ℕ∞) < G.egirth) (inj : Function.Injective id) {u v x} (au : adv.alive R u) (av : adv.alive R v) (e : G.Adj u v) (known : x ∈ Qset G id lab adv R u) (near : x ∈ gBall G u (R-1) ∪ gBall G v (R-1)) : x ∈ Qset G id lab adv R v := by
  classical
  have ex : ∃ i, holdsStar G id lab adv R i u x := ⟨R,known⟩
  let r := Nat.find ex; have rt : r≤R := Nat.find_min' ex known
  have h : firstLearns G id lab adv R r u x := ⟨Nat.find_spec ex,fun i hi => Nat.find_min ex hi⟩
  rcases rt.lt_or_eq with early|late
  · exact M8.keepStar G id lab adv R inj (M8.deliverStar G id lab adv R inj early (M8.goodEdge G adv e (M8.aliveEarlier adv au early)) (M8.aliveEarlier adv av early) h.1) early le_rfl av
  obtain ⟨p,hd,last,fs,adj,_,_⟩ := M8.chain G id lab adv R inj rt h
  have unique : Set.InjOn p (Set.Iic r) := by
    intro i hi j hj eq; have fi := fs i hi; have fj := fs j hj
    rcases lt_trichotomy i j with lt|same|gt; exact (fj.2 i lt (eq ▸ fi.1)).elim; exact same; exact (fi.2 j gt (eq.symm ▸ fj.1)).elim
  obtain ⟨w,lw,pw,mem⟩ := indexedRoute G p r unique adj
  have route : ∃ w : G.Walk u x, w.length = R ∧ w.IsPath ∧ ∀ z ∈ w.support, adv.alive R z → x ∈ Qset G id lab adv R z := by
    rw [← last,← hd]; refine ⟨w,lw.trans late,pw,?_⟩; intro z hz az; obtain ⟨i,hi,rfl⟩ := mem z hz
    rw [hd]; exact M8.keepStar G id lab adv R inj (fs i hi).1 (hi.trans rt) le_rfl az
  obtain ⟨w,len,path,remember⟩ := route
  have shortest (b : G.Walk u x) (le : b.length ≤ R) : b=w := by
    have same := onlyPath G girth b.bypass_isPath path (b.length_bypass_le_length.trans le) len.le
    have lb : b.length ≤ b.bypass.length := by rw [same,len]; exact le
    exact (b.bypass_eq_self_of_length_le_length_bypass lb).symm.trans same
  rcases near with left|right
  · obtain ⟨b,lb⟩ := closeWalk G left; have eq := shortest b (by omega); rw [eq,len] at lb; omega
  · obtain ⟨b,lb⟩ := closeWalk G right; have eq := shortest (.cons e b) (by simp; omega); apply remember v _ av; rw [← eq]; simp [b.start_mem_support]

private theorem pathBallTransfer {V : Type} (G : SimpleGraph V) (U W : Set V) (u v : V) (k : ℕ)
    (h : ∀ x ∈ U, x ∈ gBall G u k ∪ gBall G v k → x ∈ W) :
    ballIn G U u k ∪ ballIn G U v k ⊆ ballIn G W u k ∪ ballIn G W v k := by
  have one (z : V) (hz : z=u ∨ z=v) {x : V} (mem : x ∈ ballIn G U z k) : x ∈ ballIn G W z k := by
    classical
    obtain ⟨p,lp,inside⟩ := mem; refine ⟨p,lp,fun b hb => h b (inside b hb) ?_⟩
    have near : b ∈ gBall G z k := (G.edist_le (p.takeUntil b hb)).trans (by exact_mod_cast ((p.length_takeUntil_le_length hb).trans lp))
    rcases hz with rfl|rfl; exact Or.inl near; exact Or.inr near
  rintro x (hu|hv); exact Or.inl (one _ (Or.inl rfl) hu); exact Or.inr (one _ (Or.inr rfl) hv)

section
variable {V L : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (inj : Function.Injective id)
private def window (U : Set V) (u v : V) (R : ℕ) := ballIn G U u (R-1) ∪ ballIn G U v (R-1)
include inj in
private theorem windowRep (U : Set V) (H : View L) (rep : Represents id lab H (induced G U)) (u v : V) (R : ℕ) :
    Represents id lab (H.induce (H.compSet R (id u) (id v))) (induced G (window G U u v R)) := by
  have eq : H.compSet R (id u) (id v) = id '' window G U u v R := by simp only [View.compSet,window,Set.image_union,ballModel G id lab H U inj rep]
  have sub : window G U u v R ⊆ U := by rintro x (⟨p,_,mem⟩|⟨p,_,mem⟩) <;> exact mem x p.end_mem_support
  have cut := repCut G id lab H U inj rep (id '' window G U u v R); rw [eq]; simpa only [Set.preimage_image_eq _ inj,Set.inter_eq_right.mpr sub] using cut
private theorem sameRep {U : Set V} {A B : View L} (hA : Represents id lab A (induced G U)) (hB : Represents id lab B (induced G U)) : View.LabEq A B := by
  refine ⟨hA.1.trans hB.1.symm,hA.2.1.trans hB.2.1.symm,?_⟩
  intro k hk; rw [hA.1] at hk; obtain ⟨z,hz,rfl⟩ := hk; exact (hA.2.2 _ hz).trans (hB.2.2 _ hz).symm
end

theorem checked {V L : Type} [Fintype V] (n cID R : ℕ) (hR : 1 ≤ R)
    (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (hG : StandingGraph n cID id)
    (hgirth : ((2 * R : ℕ) : ℕ∞) < G.egirth) :
    SolvesCNWithin G id lab (girthAlg R) R R (fun _ => True) := by
  classical
  intro a _; let Q := Qset G id lab a R; let J v := reconstruct (Kset G id lab a R v)
  have live {v} (h : v ∈ a.survivors) (r : ℕ) : a.alive r v := by intro s e; change a.crashTime v = none at h; simp [h] at e
  have rep {v} (h : v ∈ a.survivors) : Represents id lab (J v) (induced G (Q v)) := M8.decode G id lab a R hG.2.1 v (live h R)
  have own {v} (h : v ∈ a.survivors) : v ∈ Q v := M8.owns G id lab a R hG.2.1 le_rfl (live h R)
  have lem := M8.checked n cID G id lab hG R a
  have keep {u v} (hu : u ∈ a.survivors) (hv : v ∈ a.survivors) (e : G.Adj u v) : v ∈ Q u := by
    exact (lem.1 u (live hu R)).1.1 ⟨e.toWalk,by simpa using hR,by simpa using And.intro (live hu R) (live hv R)⟩
  have ed {u v} (hu : u ∈ a.survivors) (hv : v ∈ a.survivors) (e : G.Adj u v) : s(id u,id v) ∈ (J u).edges := (codedEdge G id lab _ _ hG.2.1 (rep hu)).mpr ⟨own hu,keep hu hv e,e⟩
  have share {u v} (hu : u ∈ a.survivors) (hv : v ∈ a.survivors) (e : G.Adj u v) : window G (Q u) u v R ⊆ window G (Q v) u v R := pathBallTransfer G _ _ _ _ _ (fun x hx near => shareNear G id lab a hR hgirth hG.2.1 (live hu R) (live hv R) e hx near)
  refine ⟨fun v => some (J v),?_,?_,?_,?_,?_⟩
  · intro v hv; exact ⟨R,le_rfl,(gatherResult G id lab a R _ le_rfl (live hv R)).trans (if_pos rfl),fun s st => (gatherResult G id lab a R _ st.le (live hv s)).trans (if_neg st.ne)⟩
  · intro v hv; exact ⟨_,rfl,_,rep hv,own hv,(lem.1 _ (live hv R)).1.2⟩
  · intro u hu v hv e A B ha hb; cases Option.some.inj ha; cases Option.some.inj hb; exact ⟨ed hu hv e,by rw [Sym2.eq_swap]; exact ed hv hu e.symm⟩
  · intro u hu v hv e A B ha hb; cases Option.some.inj ha; cases Option.some.inj hb
    have eq := Set.Subset.antisymm (share hu hv e) (by simpa only [window,Set.union_comm (ballIn G _ v _)] using share hv hu e.symm)
    apply sameRep G id lab (windowRep G id lab hG.2.1 _ _ (rep hu) u v R); rw [eq]; exact windowRep G id lab hG.2.1 _ _ (rep hv) u v R
  · intro free v; have h : v ∈ a.survivors := free v; exact ⟨_,rfl,by rw [← lem.2.2.2 free v]; exact rep h⟩


end M19
private theorem longer {V L : Type} {G : SimpleGraph V} {id : V → ℕ} {lab : V → L} {P : NodeProgram L (View L)} {R t t' : ℕ} {ok : Adversary V → Prop} (h : SolvesCNWithin G id lab P R t ok) (le : t≤t') : SolvesCNWithin G id lab P R t' ok := by
  intro a ha; obtain ⟨out,time,rest⟩ := h a ha; refine ⟨out,?_,rest⟩; intro v hv; obtain ⟨s,st,later⟩ := time v hv; exact ⟨s,st.trans le,later⟩

theorem solution : ∃ C : ℕ,
    -- (i) `C·n` rounds, any number of crashes
    (∀ R n Δ : ℕ, 1 ≤ R → 2 ≤ Δ → ∀ L : Type, ∃ P : NodeProgram L (View L),
      ∀ cID : ℕ, 1 ≤ cID → ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (id : V → ℕ)
        (lab : V → L), StandingGraph n cID id → MaxDegLe G Δ →
        SolvesCNWithin G id lab P R (C * n) (fun _ => True)) ∧
    -- (ii) `C·(Δ−1)^R` rounds when `Δ ≥ 3`, any number of crashes
    (∀ R n Δ : ℕ, 1 ≤ R → 3 ≤ Δ → ∀ L : Type, ∃ P : NodeProgram L (View L),
      ∀ cID : ℕ, 1 ≤ cID → ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (id : V → ℕ)
        (lab : V → L), StandingGraph n cID id → MaxDegLe G Δ →
        SolvesCNWithin G id lab P R (C * (Δ - 1) ^ R) (fun _ => True)) ∧
    -- (iii) `C·Δ·R·f` rounds against at most `f` crashes, `f ≥ 1` known
    (∀ R n Δ f : ℕ, 1 ≤ R → 2 ≤ Δ → 1 ≤ f → ∀ L : Type, ∃ P : NodeProgram L (View L),
      ∀ cID : ℕ, 1 ≤ cID → ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (id : V → ℕ)
        (lab : V → L), StandingGraph n cID id → MaxDegLe G Δ →
        SolvesCNWithin G id lab P R (C * Δ * R * f) (fun adv => adv.crashCount ≤ f)) ∧
    -- (iv) `C·R` rounds when `Δ = 2`, any number of crashes
    (∀ R n Δ : ℕ, 1 ≤ R → Δ = 2 → ∀ L : Type, ∃ P : NodeProgram L (View L),
      ∀ cID : ℕ, 1 ≤ cID → ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (id : V → ℕ)
        (lab : V → L), StandingGraph n cID id → MaxDegLe G Δ →
        SolvesCNWithin G id lab P R (C * R) (fun _ => True)) ∧
    -- (iv) `C·R` rounds on graphs of girth greater than `2R` (forests included), any crashes
    (∀ R n Δ : ℕ, 1 ≤ R → 2 ≤ Δ → ∀ L : Type, ∃ P : NodeProgram L (View L),
      ∀ cID : ℕ, 1 ≤ cID → ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (id : V → ℕ)
        (lab : V → L), StandingGraph n cID id → MaxDegLe G Δ →
        ((2 * R : ℕ) : ℕ∞) < G.egirth →
        SolvesCNWithin G id lab P R (C * R) (fun _ => True)) := by
  classical
  obtain ⟨c₁,windows⟩ := M15.checked; obtain ⟨c₂,full⟩ := M16.checked; obtain ⟨c₃,times⟩ := M18.checked
  let c := c₁+c₂+c₃+1; obtain ⟨K,clock⟩ := times c (by dsimp [c]; omega); let C := max 3 K
  have c1 : c₁≤c := by dsimp [c]; omega
  have c2 : c₂≤c := by dsimp [c]; omega
  have kC : K≤C := le_max_right ..; have three : 3≤C := le_max_left ..
  have phased {V L : Type} [Fintype V] (n cID Δ R T bound : ℕ) (hd : 2≤Δ) (hr : 1≤R) (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (hg : StandingGraph n cID id) (deg : MaxDegLe G Δ) (ok : Adversary V → Prop) (choice : ∀ a, ok a → Choice2 c Δ R T a) (time : ∀ a, ok a → R+T ≤ bound) : SolvesCNWithin G id lab (alg5 R T) R bound ok := by
    intro a ha; have ch := choice a ha
    have ht : 1 ≤ T := by
      rcases ch with ⟨_,rfl⟩|⟨f,hf,rfl,_⟩|⟨_,rfl⟩
      · have h := Finset.single_le_sum (f:=fun i => (Δ-1)^i) (fun _ _ => Nat.zero_le _) (show 0 ∈ Finset.range R by simp; omega); simp at h; exact Nat.mul_pos (by omega) h
      · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by dsimp [c]; omega) (by omega)) hr) hf
      · omega
    let out := outputAt G id lab (alg5 R T) a (R+T)
    have when {v} (hv : v ∈ a.survivors) := M17.checked n cID Δ R T hd hr ht G id lab hg deg a v (M15.M13.M9.survivesLive a hv _)
    obtain ⟨rad,edge⟩ := M14.checked n cID Δ R T hd hr ht G id lab hg deg a
    refine ⟨out,fun v hv => ⟨R+T,time a ha,rfl,(when hv).2⟩,?_,fun u _ v _ e A B => edge u v A B e,fun u _ v _ e A B => windows c c1 n cID Δ R T hd hr G id lab hg deg a ch u v A B e,full c c2 n cID Δ R T hd hr G id lab hg deg a ch⟩
    intro v hv; obtain ⟨H,hH⟩ := (when hv).1; obtain ⟨U,rep,own,sub⟩ := rad v H hH; exact ⟨H,hH,_,rep,own,sub⟩
  refine ⟨C,?_,?_,?_,?_,?_⟩
  · intro R n Δ hr _ L; refine ⟨alg4 n R,fun cID _ V _ G id lab hg _ => longer (M11.checked n cID R hr G id lab hg) ?_⟩; exact (Nat.sub_le ..).trans (Nat.le_mul_of_pos_left _ (by omega))
  · intro R n Δ hr hd L; let T := Δ*∑ i ∈ Finset.range R,(Δ-1)^i; refine ⟨alg5 R T,fun cID _ V _ G id lab hg deg => phased n cID Δ R T _ (by omega) hr G id lab hg deg _ (fun _ _ => Or.inl ⟨hd,rfl⟩) ?_⟩
    intro a _; exact ((clock n cID Δ R T (by omega) hr G id lab hg deg a (Or.inl ⟨hd,rfl⟩)).2.1 hd rfl).trans (Nat.mul_le_mul_right _ kC)
  · intro R n Δ f hr hd hf L; let T := c*Δ*R*f; refine ⟨alg5 R T,fun cID _ V _ G id lab hg deg => phased n cID Δ R T _ hd hr G id lab hg deg _ (fun a ha => Or.inr (Or.inl ⟨f,hf,rfl,ha⟩)) ?_⟩
    intro a ha; have ch : Choice2 c Δ R T a := Or.inr (Or.inl ⟨f,hf,rfl,ha⟩); have le := ((clock n cID Δ R T hd hr G id lab hg deg a ch).2.2.1 f hf rfl).trans (Nat.mul_le_mul_right _ kC); simpa only [Nat.mul_assoc] using le
  · intro R n Δ hr hd L; refine ⟨alg5 R (2*R),fun cID _ V _ G id lab hg deg => phased n cID Δ R (2*R) _ (by omega) hr G id lab hg deg _ (fun _ _ => Or.inr (Or.inr ⟨hd,rfl⟩)) (fun _ _ => ?_)⟩; have := Nat.mul_le_mul_right R three; omega
  · intro R n Δ hr _ L; refine ⟨girthAlg R,fun cID _ V _ G id lab hg _ girth => longer (M19.checked n cID R hr G id lab hg girth) (Nat.le_mul_of_pos_left _ (by omega))⟩

