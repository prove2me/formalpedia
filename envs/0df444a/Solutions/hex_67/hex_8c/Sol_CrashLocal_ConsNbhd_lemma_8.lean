-- Prove2me | solution 1 for CrashLocal.ConsNbhd.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-03T06:52:27.013409+00:00
-- url     : https://prove2.me/submissions/cf5f6019-4c52-4ef0-ab68-c1c22145702e

import Mathlib
import Definitions.hex_e0.hex_4a.Def_CrashLocal_ConsNbhd_Algorithms
import Definitions.hex_c2.hex_61.Def_CrashLocal_ConsNbhd_Problem

open Classical
open CrashLocal.ConsNbhd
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


theorem solution {V L : Type} [Fintype V] (n cID : ℕ) (G : SimpleGraph V)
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

