-- Prove2me | solution 1 for CrashLocal.ConsNbhd.lemma_19
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-03T07:09:27.826512+00:00
-- url     : https://prove2.me/submissions/63950d82-80fc-4b68-9565-d9c9902e7be6

import Mathlib
import Definitions.hex_e0.hex_4a.Def_CrashLocal_ConsNbhd_Algorithms
import Definitions.hex_c2.hex_61.Def_CrashLocal_ConsNbhd_Problem

open Classical
open CrashLocal.ConsNbhd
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

theorem solution {V L : Type} [Fintype V] (n cID R : ℕ) (hR : 1 ≤ R)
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

