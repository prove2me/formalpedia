-- Prove2me | solution 1 for LegalAssign.lemma_A_3
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:41:50.180698+00:00
-- url     : https://prove2.me/submissions/4d86332f-d0ac-4721-be06-f09ab588c1cf

import Mathlib
import Definitions.hex_2c.hex_1c.Def_LegalAssign_Instance
import Definitions.hex_fe.hex_e6.Def_LegalAssign_legalSeq

open LegalAssign

namespace AssignmentSupport

private theorem best {X : Type*} [Finite X] (r : X → X → Prop)
    [IsStrictTotalOrder X r] (D : X → Prop) (h : ∃ x, D x) :
    ∃ x, D x ∧ ∀ y, D y → y ≠ x → r x y := by
  obtain ⟨x, hx, hm⟩ := (Finite.wellFounded_of_trans_of_irrefl r).has_min {x | D x} h
  refine ⟨x, hx, fun y hy hne => ?_⟩
  exact ((trichotomous (r := r) y x).resolve_left (hm y hy)).resolve_left hne

private theorem worst {X : Type*} [Finite X] (r : X → X → Prop)
    [IsStrictTotalOrder X r] (D : X → Prop) (h : ∃ x, D x) :
    ∃ x, D x ∧ ∀ y, D y → y ≠ x → r y x := by
  let r' : X → X → Prop := fun x y => r y x
  have : IsTrans X r' := ⟨fun _ _ _ h₁ h₂ => trans_of r h₂ h₁⟩
  have : Std.Irrefl r' := ⟨fun x => irrefl (r := r) x⟩
  obtain ⟨x, hx, hm⟩ := (Finite.wellFounded_of_trans_of_irrefl r').has_min {x | D x} h
  refine ⟨x, hx, fun y hy hne => ?_⟩
  exact ((trichotomous (r := r) x y).resolve_left (hm y hy)).resolve_left (Ne.symm hne)

private theorem cycleOf {X : Type*} [Finite X] (D : X → Prop) (h : ∃ x, D x)
    (R : X → X → Prop) (step : ∀ x, D x → ∃ y, D y ∧ R x y) :
    ∃ (C : Set X) (f : X → X), C.Nonempty ∧ Set.BijOn f C C ∧
      ∀ x ∈ C, D x ∧ R x (f x) := by
  classical
  have hs : ∀ x, ∃ y, D x → D y ∧ R x y := by
    intro x
    by_cases hx : D x
    · obtain ⟨y, hy⟩ := step x hx
      exact ⟨y, fun _ => hy⟩
    exact ⟨x, fun hd => (hx hd).elim⟩
  choose f hf using hs
  let U : Set (Set X) := {C | C.Nonempty ∧ (∀ x ∈ C, D x) ∧ Set.MapsTo f C C}
  have hU : U.Nonempty :=
    ⟨{x | D x}, h, fun _ hx => hx, fun x hx => (hf x hx).1⟩
  obtain ⟨C, ⟨⟨hc, hd, hm⟩, hmin⟩⟩ := (Set.toFinite U).exists_minimal hU
  have hsur : Set.SurjOn f C C := by
    apply hmin (show f '' C ∈ U from ?_) hm.image_subset
    exact ⟨hc.image f, fun x hx => hd x (hm.image_subset hx),
      fun x hx => ⟨x, hm.image_subset hx, rfl⟩⟩
  have hinj := Finite.injective_iff_surjective.mpr (hm.restrict_surjective_iff.mpr hsur)
  refine ⟨C, f, hc, ⟨hm, ?_, hsur⟩, fun x hx => ⟨hd x hx, (hf x (hd x hx)).2⟩⟩
  intro x hx y hy he
  exact congrArg Subtype.val (hinj (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (Subtype.ext he))

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {G : Instance A B} {M N : Finset (A × B)} {a : A} {b c : B}

omit [Fintype A] in
private theorem st : b ∈ studentPartners M a ↔ (a,b) ∈ M := by
  simp [studentPartners]

omit [Fintype B] in
private theorem sch : a ∈ schoolPartners M b ↔ (a,b) ∈ M := by
  simp [schoolPartners]

private theorem uniq (h : G.IsAssignment M) (hb : (a,b) ∈ M) (hc : (a,c) ∈ M) :
    b = c :=
  Finset.card_le_one.mp (h.student_le a) b (st.mpr hb) c (st.mpr hc)

private theorem likes (h : G.IsAssignment M) (hc : (a,c) ∈ M) (hp : G.prefA a b c) :
    G.PrefersToPartner M a b := by
  intro d hd
  rwa [uniq h (st.mp hd) hc]

omit [Fintype A] in
private theorem absent (hp : G.PrefersToPartner M a b) : (a,b) ∉ M := by
  have := G.prefA_strict a
  exact fun he => irrefl b (hp b (st.mpr he))

private theorem rejected (hM : G.IsAssignment M) (hN : G.IsAssignment N)
    (hn : ¬ G.Blocks M N) (he : (a,b) ∈ M) (hp : G.PrefersToPartner N a b) :
    (schoolPartners N b).card = G.q b ∧ ∀ x ∈ schoolPartners N b, G.prefB b x a := by
  have := G.prefB_strict b
  have hh : ¬ ((∃ x ∈ schoolPartners N b, G.prefB b a x) ∨
      (schoolPartners N b).card < G.q b) :=
    fun hh => hn ⟨(a,b), he, hM.subset he, hp, hh⟩
  refine ⟨le_antisymm (hN.school_le b) (le_of_not_gt fun h => hh (.inr h)), ?_⟩
  intro x hx
  rcases trichotomous (r := G.prefB b) x a with h | h | h
  · exact h
  · subst x
    exact (absent hp (sch.mp hx)).elim
  · exact (hh (.inl ⟨x, hx, h⟩)).elim

-- At a school receiving an improving student, every displaced student improves too.
private theorem displaced (hM : G.IsAssignment M) (hN : G.IsAssignment N)
    (hm : ¬ G.Blocks M N) (hn : ¬ G.Blocks N M)
    (he : (a,b) ∈ M) (hp : G.PrefersToPartner N a b)
    {x : A} (hx : (x,b) ∈ N) (ho : (x,b) ∉ M) :
    ∃ d, (x,d) ∈ M ∧ G.prefA x d b := by
  have := G.prefA_strict x
  have h : ¬ G.PrefersToPartner M x b := fun h =>
    hn ⟨(x,b), hx, hN.subset hx, h, .inl ⟨a, sch.mpr he,
      (rejected hM hN hm he hp).2 x (sch.mpr hx)⟩⟩
  unfold Instance.PrefersToPartner at h
  push Not at h
  obtain ⟨d, hd, hn'⟩ := h
  refine ⟨d, st.mp hd, ?_⟩
  rcases (trichotomous (r := G.prefA x) b d).resolve_left hn' with rfl | h'
  · exact (ho (st.mp hd)).elim
  exact h'

-- Improved students inject into the students displaced at their destinations.
-- Finiteness makes this injection onto, so their old schools see improvements too.
private theorem balance (hM : G.IsAssignment M) (hN : G.IsAssignment N)
    (hm : ¬ G.Blocks M N) (hn : ¬ G.Blocks N M)
    (he : (a,b) ∈ M) (hp : G.PrefersToPartner N a b) :
    ∃ c, (a,c) ∈ N ∧ (schoolPartners M c).card = G.q c ∧
      (∀ x, (x,c) ∈ M → (x,c) ∉ N → G.PrefersToPartner N x c) ∧
      ∃ x, (x,c) ∈ M ∧ G.PrefersToPartner N x c := by
  classical
  let D := {x : A // ∃ d, (x,d) ∈ M ∧ G.PrefersToPartner N x d}
  choose dest hd hl using fun x : D => x.property
  let X := fun d => (schoolPartners M d \ schoolPartners N d).filter
    (fun x => G.PrefersToPartner N x d)
  let Y := fun d => schoolPartners N d \ schoolPartners M d
  have emb : ∀ d, Nonempty (↥(X d) ↪ ↥(Y d)) := by
    intro d
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe, Fintype.card_coe]
    by_cases hh : (X d).Nonempty
    · obtain ⟨x, hx⟩ := hh
      obtain ⟨hx, hx'⟩ := Finset.mem_filter.mp hx
      have hf := (rejected hM hN hm (sch.mp (Finset.mem_sdiff.mp hx).1) hx').1
      apply (Finset.card_le_card (Finset.filter_subset _ _)).trans
      have h₁ := Finset.card_sdiff_add_card_inter (schoolPartners N d) (schoolPartners M d)
      have h₂ := Finset.card_sdiff_add_card_inter (schoolPartners M d) (schoolPartners N d)
      rw [Finset.inter_comm] at h₂
      have h₃ := hM.school_le d
      unfold Y
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hh, Finset.card_empty]
      exact Nat.zero_le _
  let j := fun d => Classical.choice (emb d)
  have hx (x : D) : x.val ∈ X (dest x) :=
    Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨sch.mpr (hd x), fun hh => absent (hl x) (sch.mp hh)⟩, hl x⟩
  let y := fun x : D => (j (dest x) ⟨x.val, hx x⟩).val
  have hy (x : D) : (y x, dest x) ∈ N ∧ (y x, dest x) ∉ M := by
    have hh := Finset.mem_sdiff.mp (j (dest x) ⟨x.val, hx x⟩).property
    exact ⟨sch.mp hh.1, fun h => hh.2 (sch.mpr h)⟩
  let f : D → D := fun x => ⟨y x, by
    obtain ⟨d, h, h'⟩ := displaced hM hN hm hn (hd x) (hl x) (hy x).1 (hy x).2
    exact ⟨d, h, likes hN (hy x).1 h'⟩⟩
  have inj : Function.Injective f := by
    intro x z heq
    have he' : y x = y z := congrArg Subtype.val heq
    have eq := uniq hN (he' ▸ (hy x).1 : (y z, dest x) ∈ N) (hy z).1
    have same (u v : B) (hu : x.val ∈ X u) (hv : z.val ∈ X v) (e : u = v)
        (h : (j u ⟨x.val, hu⟩).val = (j v ⟨z.val, hv⟩).val) : x = z := by
      subst v
      exact Subtype.ext (congrArg (fun w : ↥(X u) => w.val) ((j u).injective (Subtype.ext h)))
    exact same _ _ (hx x) (hx z) eq he'
  have hs := Finite.surjective_of_injective inj
  obtain ⟨x, heq⟩ := hs ⟨a, b, he, hp⟩
  have he' : y x = a := congrArg Subtype.val heq
  let d := dest x
  have sur : Function.Surjective (j d) := by
    intro w
    obtain ⟨hw, hw'⟩ := Finset.mem_sdiff.mp w.property
    have hnw := sch.mp hw
    obtain ⟨u, hu, hu'⟩ := displaced hM hN hm hn (hd x) (hl x) hnw
      (fun h => hw' (sch.mpr h))
    obtain ⟨z, hz⟩ := hs ⟨w.val, u, hu, likes hN hnw hu'⟩
    have ew : y z = w.val := congrArg Subtype.val hz
    have ed := uniq hN (ew ▸ (hy z).1 : (w.val, dest z) ∈ N) hnw
    have transfer (v : B) (hv : z.val ∈ X v) (ev : v = d)
        (heq : (j v ⟨z.val, hv⟩).val = w.val) : ∃ t, j d t = w := by
      subst v
      exact ⟨_, Subtype.ext heq⟩
    exact transfer _ (hx z) ed ew
  have hle := Fintype.card_le_of_surjective (j d) sur
  rw [Fintype.card_coe, Fintype.card_coe] at hle
  have hf : (schoolPartners N d).card = G.q d := (rejected hM hN hm (hd x) (hl x)).1
  have h₁ := Finset.card_sdiff_add_card_inter (schoolPartners N d) (schoolPartners M d)
  have h₂ := Finset.card_sdiff_add_card_inter (schoolPartners M d) (schoolPartners N d)
  rw [Finset.inter_comm] at h₂
  have h₃ := hM.school_le d
  have hsub : X d ⊆ schoolPartners M d \ schoolPartners N d := Finset.filter_subset _ _
  have h₄ := Finset.card_le_card hsub
  unfold Y at hle
  have hX := Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨d, he' ▸ (hy x).1, by omega, ?_, x.val, hd x, hl x⟩
  intro t ht ht'
  have htX : t ∈ X d := hX.symm ▸ Finset.mem_sdiff.mpr
    ⟨sch.mpr ht, fun h => ht' (sch.mp h)⟩
  exact (Finset.mem_filter.mp htX).2

-- Every edge is witnessed by an assignment compatible with all stable assignments.
private def Supported (G : Instance A B) : Prop :=
  ∀ a b, (a,b) ∈ G.E → ∃ M, G.IsAssignment M ∧ (a,b) ∈ M ∧
    ∀ N ∈ G.stable, ¬ G.Blocks N M

private theorem noBlock (hN : N ∈ G.stable) : ¬ G.Blocks M N := by
  rintro ⟨e, _, he⟩
  exact hN.2 _ _ he

-- If a student has a worse option, that option can displace the school's
-- worst incumbent, who in turn has a worse option.
private theorem nextStudent (hs : Supported G) (hN : N ∈ G.stable)
    (he : (a,b) ∈ G.E) (hc : (a,c) ∈ N) (hp : G.prefA a c b) :
    (schoolPartners N b).card = G.q b ∧
    ∃ w, (w,b) ∈ N ∧ G.prefB b a w ∧
      (∀ y ∈ schoolPartners N b, y ≠ w → G.prefB b y w) ∧
      ∃ d, (w,d) ∈ G.E ∧ G.prefA w b d := by
  have := G.prefB_strict b
  obtain ⟨M, hM, h, hm⟩ := hs a b he
  obtain ⟨u, hu, full, all, x, hx, better⟩ :=
    balance hN.1 hM (hm N hN) (noBlock hN) hc (likes hM h hp)
  have eu := uniq hM hu h
  subst u
  obtain ⟨w, hw, hworst⟩ := worst (G.prefB b) (fun y => y ∈ schoolPartners N b)
    ⟨x, sch.mpr hx⟩
  have above (z : A) (hz : (z,b) ∈ M) : G.prefB b z w := by
    have hz' := (rejected hN.1 hM (hm N hN) hx better).2 z (sch.mpr hz)
    by_cases eq : x = w
    · rwa [← eq]
    exact trans_of _ hz' (hworst x (sch.mpr hx) eq)
  have hw' := all w (sch.mp hw) (fun hwM => irrefl w (above w hwM))
  obtain ⟨d, hd, _⟩ := balance hN.1 hM (hm N hN) (noBlock hN) (sch.mp hw) hw'
  exact ⟨full, w, sch.mp hw, above a h, hworst, d, hM.subset hd, hw' d (st.mpr hd)⟩

-- A proposal is rejected if its school has at least its quota of better proposals.
private def Lost (G : Instance A B) (P : Set (A × B)) (a : A) (b : B) : Prop :=
  ∃ s : Finset A, G.q b ≤ s.card ∧ ∀ x ∈ s, (x,b) ∈ P ∧ G.prefB b x a

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
private theorem lostMono {P Q : Set (A × B)} (h : P ⊆ Q) :
    Lost G P a b → Lost G Q a b := by
  rintro ⟨s, hs, all⟩
  exact ⟨s, hs, fun x hx => ⟨h (all x hx).1, (all x hx).2⟩⟩

private def propose (G : Instance A B) : Set (A × B) →o Set (A × B) where
  toFun P := {e | e ∈ G.E ∧ ∀ c, (e.1,c) ∈ G.E → G.prefA e.1 c e.2 → Lost G P e.1 c}
  monotone' := by
    intro P Q h e he
    exact ⟨he.1, fun c hc hp => lostMono h (he.2 c hc hp)⟩

private theorem proposals (G : Instance A B) :
    ∃ (P : Set (A × B)) (N : Finset (A × B)), N ∈ G.stable ∧
      (∀ Q, Q ⊆ propose G Q → Q ⊆ P) ∧ P ⊆ propose G P ∧
      (∀ a b, (a,b) ∈ N ↔ (a,b) ∈ P ∧ ¬ Lost G P a b) ∧
      (∀ a b, (a,b) ∈ G.E → ((a,b) ∉ P ↔ ∃ c, (a,c) ∈ N ∧ G.prefA a c b)) := by
  classical
  let P := OrderHom.gfp (propose G)
  have fp : propose G P = P := OrderHom.map_gfp _
  have hp : ∀ a b, (a,b) ∈ P ↔ (a,b) ∈ G.E ∧
      ∀ c, (a,c) ∈ G.E → G.prefA a c b → Lost G P a c := by
    intro a b
    exact Set.ext_iff.mp fp.symm (a,b)
  let N := Finset.univ.filter (fun e : A × B => e ∈ P ∧ ¬ Lost G P e.1 e.2)
  have hn (a : A) (b : B) : (a,b) ∈ N ↔ (a,b) ∈ P ∧ ¬ Lost G P a b := by
    simp [N]
  have sub : N ⊆ G.E := by
    rintro ⟨a,b⟩ he
    exact ((hp a b).mp ((hn a b).mp he).1).1
  have out (a : A) (b : B) (he : (a,b) ∈ G.E) :
      (a,b) ∉ P ↔ ∃ c, (a,c) ∈ N ∧ G.prefA a c b := by
    have := G.prefA_strict a
    constructor
    · intro h
      rw [hp a b] at h
      have h' : ¬ ∀ c, (a,c) ∈ G.E → G.prefA a c b → Lost G P a c :=
        fun k => h ⟨he, k⟩
      push Not at h'
      obtain ⟨d, hd, hd', hd''⟩ := h'
      obtain ⟨c, ⟨hc, hc'⟩, hbest⟩ := best (G.prefA a)
        (fun c => (a,c) ∈ G.E ∧ ¬ Lost G P a c) ⟨d, hd, hd''⟩
      refine ⟨c, (hn a c).mpr ⟨(hp a c).mpr ⟨hc, ?_⟩, hc'⟩, ?_⟩
      · intro u hu hu'
        by_contra hnu
        exact asymm hu' (hbest u ⟨hu, hnu⟩ (fun e => by subst u; exact irrefl c hu'))
      · by_cases eq : d = c
        · rwa [← eq]
        exact trans_of _ (hbest d ⟨hd, hd''⟩ eq) hd'
    · rintro ⟨c, hc, hc'⟩ h
      exact ((hn a c).mp hc).2 (((hp a b).mp h).2 c (sub hc) hc')
  refine ⟨P, N, ⟨⟨sub, ?_, ?_⟩, ?_⟩, fun Q h => (propose G).le_gfp h,
    fp.ge, hn, out⟩
  · intro a
    have := G.prefA_strict a
    apply Finset.card_le_one.mpr
    intro b hb c hc
    rcases trichotomous (r := G.prefA a) b c with h | h | h
    · exact ((out a c (sub (st.mp hc)) |>.mpr ⟨b, st.mp hb, h⟩)
        ((hn a c).mp (st.mp hc)).1).elim
    · exact h
    exact ((out a b (sub (st.mp hb)) |>.mpr ⟨c, st.mp hc, h⟩)
      ((hn a b).mp (st.mp hb)).1).elim
  · intro b
    have := G.prefB_strict b
    by_contra! h
    obtain ⟨w, hw, hw'⟩ := worst (G.prefB b) (fun x => x ∈ schoolPartners N b)
      (Finset.card_pos.mp (Nat.zero_lt_of_lt h))
    apply ((hn w b).mp (sch.mp hw)).2
    refine ⟨(schoolPartners N b).erase w, ?_, ?_⟩
    · rw [Finset.card_erase_of_mem hw]
      omega
    intro x hx
    obtain ⟨ne, hx'⟩ := Finset.mem_erase.mp hx
    exact ⟨((hn x b).mp (sch.mp hx')).1, hw' x hx' ne⟩
  · rintro a b ⟨he, hl, hb⟩
    have := G.prefA_strict a
    have := G.prefB_strict b
    have ha : (a,b) ∈ P := by
      by_contra ha
      obtain ⟨c, hc, hc'⟩ := (out a b he).mp ha
      exact asymm hc' (hl c (st.mpr hc))
    have lost : Lost G P a b := by
      by_contra h
      exact absent hl ((hn a b).mpr ⟨ha, h⟩)
    rcases hb with ⟨x, hx, hx'⟩ | hlt
    · obtain ⟨s, hs, all⟩ := lost
      exact ((hn x b).mp (sch.mp hx)).2
        ⟨s, hs, fun y hy => ⟨(all y hy).1, trans_of _ (all y hy).2 hx'⟩⟩
    obtain ⟨w, ⟨_, s, hs, all⟩, hw⟩ := best (G.prefB b)
      (fun x => (x,b) ∈ P ∧ Lost G P x b) ⟨a, ha, lost⟩
    have hsub : s ⊆ schoolPartners N b := by
      intro x hx
      obtain ⟨hx', hx''⟩ := all x hx
      refine sch.mpr ((hn x b).mpr ⟨hx', fun h => ?_⟩)
      exact asymm hx'' (hw x ⟨hx', h⟩ (fun e => by subst x; exact irrefl w hx''))
    exact not_le.mpr hlt (hs.trans (Finset.card_le_card hsub))

-- An omitted proposal yields a cycle of new proposals, contradicting maximality.
private theorem bottom (hs : Supported G) :
    ∃ N ∈ G.stable, ∀ a b, (a,b) ∈ G.E → (a,b) ∈ N ∨ G.PrefersToPartner N a b := by
  classical
  obtain ⟨P, N, hN, maxP, hP, hn, out⟩ := proposals G
  let U (x : A) (d : B) := (x,d) ∈ G.E ∧ (x,d) ∉ P
  let D (x : A) := ∃ d, U x d
  let Next (x : A) (d : B) := U x d ∧ ∀ v, U x v → v ≠ d → G.prefA x d v
  let R (x w : A) := ∃ d, Next x d ∧ (w,d) ∈ N ∧ G.prefB d x w ∧
    (schoolPartners N d).card = G.q d ∧
    ∀ y ∈ schoolPartners N d, y ≠ w → G.prefB d y w
  have step (x : A) (hx : D x) : ∃ w, D w ∧ R x w := by
    have := G.prefA_strict x
    obtain ⟨d, hd, hd'⟩ := best (G.prefA x) (U x) hx
    obtain ⟨c, hc, hc'⟩ := (out x d hd.1).mp hd.2
    obtain ⟨hf, w, hw, hw', all, v, hv, hv'⟩ := nextStudent hs hN hd.1 hc hc'
    exact ⟨w, ⟨v, hv, (out w v hv).mpr ⟨d, hw, hv'⟩⟩,
      d, ⟨hd, hd'⟩, hw, hw', hf, all⟩
  refine ⟨N, hN, ?_⟩
  intro a b he
  have := G.prefA_strict a
  by_cases hem : (a,b) ∈ N
  · exact .inl hem
  right
  intro c hc
  rcases trichotomous (r := G.prefA a) b c with h | h | h
  · exact h
  · subst c
    exact (hem (st.mp hc)).elim
  have ha : D a := ⟨b, he, (out a b he).mpr ⟨c, st.mp hc, h⟩⟩
  obtain ⟨C, f, hC, hbij, hr⟩ := cycleOf D ⟨a, ha⟩ R step
  let Q := P ∪ {e : A × B | e.1 ∈ C ∧ Next e.1 e.2}
  have sub : P ⊆ Q := Set.subset_union_left
  have lose (w : A) (hw : w ∈ C) (v : B) (hv : (w,v) ∈ N) : Lost G Q w v := by
    obtain ⟨x, hx, rfl⟩ := hbij.surjOn hw
    obtain ⟨d, hd, hwd, hxw, hf, all⟩ := (hr x hx).2
    have ev := uniq hN.1 hv hwd
    subst v
    have hnot : x ∉ schoolPartners N d := fun h => hd.1.2 ((hn x d).mp (sch.mp h)).1
    have hmem := sch.mpr hwd
    refine ⟨insert x ((schoolPartners N d).erase (f x)), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (fun h => hnot (Finset.mem_erase.mp h).2),
        Finset.card_erase_of_mem hmem]
      omega
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ⟨.inr ⟨hx, hd⟩, hxw⟩
    obtain ⟨hne, hy'⟩ := Finset.mem_erase.mp hy
    exact ⟨sub ((hn y d).mp (sch.mp hy')).1, all y hy' hne⟩
  have post : Q ⊆ propose G Q := by
    rintro ⟨x,d⟩ (hx | ⟨hx, hd⟩)
    · exact (propose G).monotone sub (hP hx)
    have := G.prefA_strict x
    refine ⟨hd.1.1, ?_⟩
    intro v hv hv'
    change G.prefA x v d at hv'
    have hvP : (x,v) ∈ P := by
      by_contra h
      exact asymm hv' (hd.2 v ⟨hv, h⟩ (fun eq => by subst v; exact irrefl d hv'))
    by_cases h : Lost G P x v
    · exact lostMono sub h
    exact lose x hx v ((hn x v).mpr ⟨hvP, h⟩)
  obtain ⟨x, hx⟩ := hC
  obtain ⟨d, hd, _⟩ := (hr x hx).2
  exact (hd.1.2 (maxP Q post (show (x,d) ∈ Q from .inr ⟨hx, hd⟩))).elim

private def wanted (G : Instance A B) (N : Finset (A × B)) : Set (A × B) :=
  {e | e ∈ G.E ∧ G.PrefersToPartner N e.1 e.2}

-- Rotate the best applicants along a school cycle. Each school loses one
-- student and receives one; every previously wanted edge is either still
-- wanted or matched, since the school still prefers its entire intake to it.
private theorem improve (hs : Supported G) (hN : N ∈ G.stable)
    (he : (a,b) ∈ wanted G N) :
    ∃ L ∈ G.stable, wanted G L ⊂ wanted G N ∧ ((a,b) ∈ L ∨ (a,b) ∈ wanted G L) := by
  classical
  let D (d : B) := ∃ x, (x,d) ∈ wanted G N
  let Top (d : B) (x : A) := (x,d) ∈ wanted G N ∧
    ∀ y, (y,d) ∈ wanted G N → y ≠ x → G.prefB d x y
  let R (d c : B) := ∃ x, Top d x ∧ (x,c) ∈ N
  have step (d : B) (hd : D d) : ∃ c, D c ∧ R d c := by
    have := G.prefB_strict d
    obtain ⟨x, hx, hx'⟩ := best (G.prefB d) (fun x => (x,d) ∈ wanted G N) hd
    obtain ⟨M, hM, hm, free⟩ := hs x d hx.1
    obtain ⟨c, hc, _, _, y, hy, hy'⟩ :=
      balance hM hN.1 (noBlock hN) (free N hN) hm hx.2
    exact ⟨c, ⟨y, hM.subset hy, hy'⟩, x, ⟨hx, hx'⟩, hc⟩
  obtain ⟨C, f, hC, hbij, hr⟩ := cycleOf D ⟨b, a, he⟩ R step
  have sel (d : B) : ∃ x, d ∈ C → Top d x ∧ (x,f d) ∈ N := by
    by_cases hd : d ∈ C
    · obtain ⟨x, hx⟩ := (hr d hd).2
      exact ⟨x, fun _ => hx⟩
    exact ⟨a, fun h => (hd h).elim⟩
  choose i hi using sel
  have old {d : B} (hd : d ∈ C) : (i d, f d) ∈ N := (hi d hd).2
  have top {d : B} (hd : d ∈ C) : Top d (i d) := (hi d hd).1
  let moved (x : A) := ∃ d ∈ C, i d = x
  let L := Finset.univ.filter (fun e : A × B =>
    (e.2 ∈ C ∧ i e.2 = e.1) ∨ (e ∈ N ∧ ¬ moved e.1))
  have mem (x : A) (d : B) :
      (x,d) ∈ L ↔ (d ∈ C ∧ i d = x) ∨ ((x,d) ∈ N ∧ ¬ moved x) := by
    simp [L]
  have new {d : B} (hd : d ∈ C) : (i d,d) ∈ L := (mem _ _).mpr (.inl ⟨hd, rfl⟩)
  have count (d : B) : (schoolPartners L d).card = (schoolPartners N d).card := by
    by_cases hd : d ∈ C
    · obtain ⟨c, hc, ef⟩ := hbij.surjOn hd
      have hoc : (i c,d) ∈ N := ef ▸ old hc
      have eq : schoolPartners L d = insert (i d) ((schoolPartners N d).erase (i c)) := by
        ext x
        rw [sch, mem, Finset.mem_insert, Finset.mem_erase, sch]
        constructor
        · rintro (⟨_, rfl⟩ | ⟨hx, hx'⟩)
          · exact .inl rfl
          exact .inr ⟨fun h => hx' ⟨c, hc, h.symm⟩, hx⟩
        · rintro (rfl | ⟨hne, hx⟩)
          · exact .inl ⟨hd, rfl⟩
          refine .inr ⟨hx, ?_⟩
          rintro ⟨u, hu, rfl⟩
          have eq' := hbij.injOn hu hc ((uniq hN.1 (old hu) hx).trans ef.symm)
          exact hne (congrArg i eq')
      have hnot : i d ∉ schoolPartners N d :=
        fun h => absent (top hd).1.2 (sch.mp h)
      have hmem := sch.mpr hoc
      have hpos := Finset.card_pos.mpr (show (schoolPartners N d).Nonempty from ⟨_, hmem⟩)
      rw [eq, Finset.card_insert_of_notMem (fun h => hnot (Finset.mem_erase.mp h).2),
        Finset.card_erase_of_mem hmem]
      omega
    · have eq : schoolPartners L d = schoolPartners N d := by
        ext x
        rw [sch, mem, sch]
        constructor
        · rintro (⟨h, _⟩ | ⟨hx, _⟩)
          · exact (hd h).elim
          exact hx
        · intro hx
          refine .inr ⟨hx, ?_⟩
          rintro ⟨u, hu, rfl⟩
          exact hd (uniq hN.1 (old hu) hx ▸ hbij.mapsTo hu)
      rw [eq]
  have assign : G.IsAssignment L := by
    refine ⟨?_, ?_, fun d => (count d).le.trans (hN.1.school_le d)⟩
    · rintro ⟨x,d⟩ hx
      rcases (mem x d).mp hx with ⟨hd, rfl⟩ | ⟨hx', _⟩
      · exact (top hd).1.1
      exact hN.1.subset hx'
    intro x
    apply Finset.card_le_one.mpr
    intro d hd c hc
    rcases (mem x d).mp (st.mp hd) with ⟨hd', rfl⟩ | ⟨hxd, hnd⟩
    · rcases (mem _ c).mp (st.mp hc) with ⟨hc', eq⟩ | ⟨_, hnc⟩
      · have hxc : (i d, f c) ∈ N := eq ▸ old hc'
        exact hbij.injOn hd' hc' (uniq hN.1 (old hd') hxc)
      exact (hnc ⟨d, hd', rfl⟩).elim
    rcases (mem x c).mp (st.mp hc) with ⟨hc', eq⟩ | ⟨hxc, _⟩
    · exact (hnd ⟨c, hc', eq⟩).elim
    exact uniq hN.1 hxd hxc
  have sub : wanted G L ⊆ wanted G N := by
    rintro ⟨x,d⟩ ⟨hed, hp⟩
    have := G.prefA_strict x
    refine ⟨hed, ?_⟩
    intro c hc
    by_cases h : moved x
    · obtain ⟨u, hu, rfl⟩ := h
      exact trans_of (G.prefA (i u)) (hp u (st.mpr (new hu))) ((top hu).1.2 c hc)
    exact hp c (st.mpr ((mem x c).mpr (.inr ⟨st.mp hc, h⟩)))
  have refuse (x : A) (d : B) (hw : (x,d) ∈ wanted G N) (ho : (x,d) ∉ L) :
      (schoolPartners L d).card = G.q d ∧ ∀ y ∈ schoolPartners L d, G.prefB d y x := by
    obtain ⟨M, hM, hm, _⟩ := hs x d hw.1
    obtain ⟨full, above⟩ := rejected hM hN.1 (noBlock hN) hm hw.2
    refine ⟨(count d).trans full, ?_⟩
    intro y hy
    rcases (mem y d).mp (sch.mp hy) with ⟨hd, rfl⟩ | ⟨hy', _⟩
    · exact (top hd).2 x hw (fun h => ho (h.symm ▸ new hd))
    exact above y (sch.mpr hy')
  have stable : L ∈ G.stable := by
    refine ⟨assign, ?_⟩
    rintro x d ⟨hed, hp, hb⟩
    have := G.prefB_strict d
    obtain ⟨full, above⟩ := refuse x d (sub ⟨hed, hp⟩) (absent hp)
    rcases hb with ⟨y, hy, hy'⟩ | hlt
    · exact asymm hy' (above y hy)
    exact (ne_of_lt hlt) full
  refine ⟨L, stable, ⟨sub, ?_⟩, ?_⟩
  · obtain ⟨d, hd⟩ := hC
    intro h
    exact absent (h (top hd).1).2 (new hd)
  by_cases hab : (a,b) ∈ L
  · exact .inl hab
  refine .inr ⟨he.1, ?_⟩
  intro d hd
  have := G.prefA_strict a
  have := G.prefB_strict b
  rcases trichotomous (r := G.prefA a) b d with h | h | h
  · exact h
  · subst d
    exact (hab (st.mp hd)).elim
  obtain ⟨_, w, hw, hw', _⟩ := nextStudent hs stable he.1 (st.mp hd) h
  exact (asymm hw' ((refuse a b he hab).2 w (sch.mpr hw))).elim

private theorem realizes (hs : Supported G) (he : (a,b) ∈ G.E) :
    ∃ L ∈ G.stable, (a,b) ∈ L := by
  obtain ⟨N, hN, low⟩ := bottom hs
  rcases low a b he with h | h
  · exact ⟨N, hN, h⟩
  let U := {M | M ∈ G.stable ∧ (a,b) ∈ wanted G M}
  obtain ⟨K, ⟨⟨hk, he'⟩, hmin⟩⟩ :=
    (Set.toFinite U).exists_minimalFor (wanted G) U ⟨N, hN, he, h⟩
  obtain ⟨L, hL, sub, hm | hw⟩ := improve hs hk he'
  · exact ⟨L, hL, hm⟩
  exact (sub.2 (hmin (show L ∈ U from ⟨hL, hw⟩) sub.1)).elim

variable {S : Set (Finset (A × B))} {e : A × B}

private theorem used : e ∈ edgeUnion S ↔ ∃ M ∈ S, e ∈ M := by
  simp [edgeUnion]

private theorem inGraph (hS : S ⊆ G.assignments) (he : e ∈ edgeUnion S) : e ∈ G.E := by
  obtain ⟨M, hm, hm'⟩ := used.mp he
  exact (show G.IsAssignment M from hS hm).subset hm'

private theorem restricted (hS : S ⊆ G.assignments) :
    (G.restrict (edgeUnion S)).stable ⊆ G.assignments \ G.blockedBy S := by
  intro N hN
  refine ⟨⟨fun _ he => inGraph hS (hN.1.subset he), hN.1.student_le, hN.1.school_le⟩, ?_⟩
  rintro ⟨_, M, hm, e, he, _, hp⟩
  exact hN.2 e.1 e.2 ⟨used.mpr ⟨M, hm, he⟩, hp⟩

end AssignmentSupport

open AssignmentSupport

theorem solution {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (G : Instance A B) (S : Set (Finset (A × B)))
    (hS : S ⊆ G.assignments) (hfix : G.legalOp S = S) :
    S = (G.restrict (edgeUnion (G.assignments \ G.blockedBy S))).stable := by
  let T := G.assignments \ G.blockedBy S
  have hT : T ⊆ G.assignments := fun _ h => h.1
  have free (M : Finset (A × B)) (hm : M ∈ S) (N : Finset (A × B)) (hn : N ∈ T) :
      ¬ G.Blocks N M := by
    have hl : M ∈ G.legalOp S := hfix.symm ▸ hm
    exact fun h => hl.2 ⟨hS hm, N, hn, h⟩
  have supp : Supported (G.restrict (edgeUnion S)) := by
    intro a b he
    obtain ⟨M, hm, he'⟩ := used.mp he
    have hass : G.IsAssignment M := hS hm
    refine ⟨M, ⟨fun _ h => used.mpr ⟨M, hm, h⟩, hass.student_le, hass.school_le⟩, he', ?_⟩
    rintro N hn ⟨e, hen, hed, hp⟩
    exact free M hm N (restricted hS hn) ⟨e, hen, inGraph hS hed, hp⟩
  apply Set.Subset.antisymm
  · intro M hm
    have hass : G.IsAssignment M := hS hm
    refine ⟨⟨?_, hass.student_le, hass.school_le⟩, ?_⟩
    · rintro ⟨a,b⟩ he
      obtain ⟨N, hn, he'⟩ := realizes supp (a := a) (b := b) (used.mpr ⟨M, hm, he⟩)
      exact used.mpr ⟨N, restricted hS hn, he'⟩
    rintro a b ⟨he, hp⟩
    obtain ⟨N, hn, he'⟩ := used.mp he
    exact free M hm N hn ⟨(a,b), he', inGraph hT he, hp⟩
  · exact (restricted hT).trans (show G.legalOp S ⊆ S from hfix.le)
