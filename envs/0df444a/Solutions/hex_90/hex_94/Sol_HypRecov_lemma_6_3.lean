-- Prove2me | solution 1 for HypRecov.lemma_6_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:33:39.972268+00:00
-- url     : https://prove2.me/submissions/a0ec8adf-724f-48d7-9316-c7a860249616

import Mathlib
import Theorems.hex_61.hex_24.Thm_HypRecov_theorem_5_3
import Definitions.hex_90.hex_7a.Def_HypRecov_IsCompOf

open HypRecov

namespace HypRecov.FH

open Classical in
/-- The component of `G - X` containing `z` (vertices reachable from `z` avoiding `X`). -/
noncomputable def rc {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) (z : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter (fun v => Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∉ X ∧ b ∉ X) z v)

open Classical in
theorem mem_rc {n : ℕ} {G : SimpleGraph (Fin n)} {X : Finset (Fin n)} {z v : Fin n} :
    v ∈ rc G X z ↔ Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∉ X ∧ b ∉ X) z v := by
  unfold rc
  rw [Finset.mem_filter]
  simp

theorem self_mem_rc {n : ℕ} {G : SimpleGraph (Fin n)} {X : Finset (Fin n)} {z : Fin n} :
    z ∈ rc G X z := mem_rc.2 Relation.ReflTransGen.refl

theorem rc_notMem {n : ℕ} {G : SimpleGraph (Fin n)} {X : Finset (Fin n)} {z v : Fin n}
    (hz : z ∉ X) (hv : v ∈ rc G X z) : v ∉ X := by
  have h := mem_rc.1 hv
  cases h with
  | refl => exact hz
  | tail _ hab => exact hab.2.2

theorem rc_subset {n : ℕ} {G : SimpleGraph (Fin n)} {X : Finset (Fin n)} {z : Fin n}
    {Y : Fin n → Prop} (hz : Y z)
    (hY : ∀ a b, Y a → G.Adj a b → a ∉ X → b ∉ X → Y b) : ∀ v ∈ rc G X z, Y v := by
  intro v hv
  have h := mem_rc.1 hv
  clear hv
  induction h with
  | refl => exact hz
  | tail _ hab ih => exact hY _ _ ih hab.1 hab.2.1 hab.2.2

theorem rc_mono {n : ℕ} {G : SimpleGraph (Fin n)} {X X' : Finset (Fin n)} {z : Fin n}
    (h : ∀ v ∈ rc G X z, v ∉ X') : rc G X z ⊆ rc G X' z := by
  intro v hv
  have hr := mem_rc.1 hv
  clear hv
  induction hr with
  | refl => exact self_mem_rc
  | tail hza hab ih =>
    rename_i a b
    have ha : a ∈ rc G X z := mem_rc.2 hza
    have hb : b ∈ rc G X z := mem_rc.2 (Relation.ReflTransGen.tail hza hab)
    exact mem_rc.2 (Relation.ReflTransGen.tail (mem_rc.1 ih) ⟨hab.1, h a ha, h b hb⟩)

theorem rc_isComp {n : ℕ} {G : SimpleGraph (Fin n)} {X : Finset (Fin n)} {z : Fin n}
    (hz : z ∉ X) : IsCompOf G X (rc G X z) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hv
    exact rc_notMem hz hv
  · have hzL : z ∈ ((rc G X z : Finset (Fin n)) : Set (Fin n)) := Finset.mem_coe.2 self_mem_rc
    have key : ∀ v (hv : v ∈ ((rc G X z : Finset (Fin n)) : Set (Fin n))),
        (G.induce ((rc G X z : Finset (Fin n)) : Set (Fin n))).Reachable ⟨z, hzL⟩ ⟨v, hv⟩ := by
      intro v hv
      have h := mem_rc.1 (Finset.mem_coe.1 hv)
      induction h with
      | refl => exact SimpleGraph.Reachable.refl _
      | tail hza hab ih =>
        rename_i a b
        have ha : a ∈ ((rc G X z : Finset (Fin n)) : Set (Fin n)) :=
          Finset.mem_coe.2 (mem_rc.2 hza)
        exact (ih ha).trans (SimpleGraph.Adj.reachable (by simpa using hab.1))
    rw [SimpleGraph.connected_iff]
    exact ⟨fun u v => (key u.1 u.2).symm.trans (key v.1 v.2), ⟨⟨z, hzL⟩⟩⟩
  · intro u hu v huv
    by_cases hv : v ∈ X
    · exact Or.inr hv
    · exact Or.inl (mem_rc.2 (Relation.ReflTransGen.tail (mem_rc.1 hu) ⟨huv, rc_notMem hz hu, hv⟩))

open Classical in
theorem mem_nbhd {n : ℕ} {G : SimpleGraph (Fin n)} {L : Finset (Fin n)} {v : Fin n} :
    v ∈ nbhd G L ↔ v ∉ L ∧ ∃ u ∈ L, G.Adj u v := by
  unfold nbhd
  rw [Finset.mem_filter]
  simp

theorem nbhd_subset {n : ℕ} {G : SimpleGraph (Fin n)} {X L : Finset (Fin n)}
    (hL : IsCompOf G X L) : nbhd G L ⊆ X := by
  intro v hv
  obtain ⟨hvL, u, hu, huv⟩ := mem_nbhd.1 hv
  exact (hL.2.2 u hu v huv).resolve_left hvL

/-- If `L` is a component of `G - T` (`T` a clique) whose neighbourhood is a proper subset of `T`,
then that neighbourhood is a minimal clique separator. -/
theorem minsep {n : ℕ} {G : SimpleGraph (Fin n)} {T L : Finset (Fin n)}
    (hT : G.IsClique (T : Set (Fin n))) (hL : IsCompOf G T L) (hne : nbhd G L ≠ T) :
    IsMinCliqueSep G (nbhd G L) := by
  have hsub := nbhd_subset hL
  obtain ⟨t', ht'T, ht'R⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)
  refine ⟨hT.subset (by exact_mod_cast hsub), L, rc G (nbhd G L) t', ?_, ?_, rc_isComp ht'R, rfl, ?_⟩
  · intro h
    have : t' ∈ L := h ▸ self_mem_rc
    exact Finset.disjoint_left.1 hL.1 this ht'T
  · refine ⟨?_, hL.2.1, ?_⟩
    · rw [Finset.disjoint_left]
      intro v hv hvR
      exact (mem_nbhd.1 hvR).1 hv
    · intro u hu v huv
      by_cases hv : v ∈ L
      · exact Or.inl hv
      · exact Or.inr (mem_nbhd.2 ⟨hv, u, hu, huv⟩)
  · ext v
    constructor
    · intro hv; exact nbhd_subset (rc_isComp ht'R) hv
    · intro hv
      have hvt : t' ≠ v := fun h => ht'R (h ▸ hv)
      refine mem_nbhd.2 ⟨fun h => rc_notMem ht'R h hv, t', self_mem_rc, ?_⟩
      exact hT (Finset.mem_coe.2 ht'T) (Finset.mem_coe.2 (hsub hv)) hvt

theorem adj_of_edge {n : ℕ} {J : Finset (Finset (Fin n))} {P : Fin n → Fin n}
    {e : Finset (Fin n)} {x y : Fin n} (he : e ∈ J) (hx : x ∈ e) (hy : y ∈ e) (hxy : x ≠ y) :
    (blockGraph J P).Adj x y := by
  refine ⟨hxy, Or.inr ?_⟩
  unfold codeg
  exact Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨he, hx, hy⟩⟩

theorem edge_of_adj {n : ℕ} {J : Finset (Finset (Fin n))} {P : Fin n → Fin n} {x y : Fin n}
    (h : (blockGraph J P).Adj x y) (hP : P x ≠ P y) : ∃ e ∈ J, x ∈ e ∧ y ∈ e := by
  have h2 := h.2.resolve_left hP
  unfold codeg at h2
  obtain ⟨e, he⟩ := Finset.card_pos.1 h2
  rw [Finset.mem_filter] at he
  exact ⟨e, he.1, he.2.1, he.2.2⟩

theorem mem_bdry {n : ℕ} {J : Finset (Finset (Fin n))} {X e : Finset (Fin n)} :
    e ∈ bdry J X ↔ e ∈ J ∧ (e ∩ X).Nonempty ∧ (e \ X).Nonempty := by
  unfold bdry
  rw [Finset.mem_filter]

/-- Abstract core of Lemma 6.3: given a shore `A` of `S` whose frontier `T` is a small nonempty clique
and through which every crossing pair of `G` passes. -/
theorem core {n r : ℕ} (J : Finset (Finset (Fin n))) (P : Fin n → Fin n) (S A T : Finset (Fin n))
    (hJ : ∀ e ∈ J, e.card = r)
    (hside : ∀ u v, P u = P v → (u ∈ A ↔ v ∈ A))
    (hbd : ∀ e ∈ J, ∀ a ∈ e, ∀ b ∈ e, a ∈ A → b ∉ A → e ∈ bdry J S)
    (hfr : ∀ e ∈ bdry J S, ∀ a ∈ e, a ∈ A → a ∈ T)
    (hTA : T ⊆ A)
    (hTne : ∃ t ∈ T, ∃ e ∈ J, t ∈ e ∧ ∃ b ∈ e, b ∉ A)
    (hTr : T.card < r)
    (hTcl : (blockGraph J P).IsClique (T : Set (Fin n)))
    (hsat : ∀ R : Finset (Fin n), R.Nonempty → R.card < r →
      IsMinCliqueSep (blockGraph J P) R → ∃ b : Fin n, ∀ v ∈ R, P v = b) :
    ∃ (u : Fin n) (C : Finset (Fin n)),
      IsCompOf (blockGraph J P) (Finset.univ.filter (fun v => P v = P u)) C ∧
        (bdry J C).Nonempty ∧ bdry J C ⊆ bdry J S := by
  -- crossing adjacencies pass through `T`
  have hcross : ∀ a b, (blockGraph J P).Adj a b → a ∈ A → b ∉ A → a ∈ T := by
    intro a b hab ha hb
    have hne : P a ≠ P b := fun h => hb ((hside a b h).1 ha)
    obtain ⟨e, he, hae, hbe⟩ := edge_of_adj hab hne
    exact hfr e (hbd e he a hae b hbe ha hb) a hae ha
  -- a crossing adjacency out of a set gives a nonempty boundary
  have hnonempty : ∀ (X : Finset (Fin n)) v w, v ∈ X → w ∉ X → v ∉ A → w ∈ A →
      (blockGraph J P).Adj v w → (bdry J X).Nonempty := by
    intro X v w hvX hwX hvA hwA hvw
    have hne : P v ≠ P w := fun h => hvA ((hside v w h).2 hwA)
    obtain ⟨e, he, hve, hwe⟩ := edge_of_adj hvw hne
    exact ⟨e, mem_bdry.2 ⟨he, ⟨v, Finset.mem_inter.2 ⟨hve, hvX⟩⟩,
      ⟨w, Finset.mem_sdiff.2 ⟨hwe, hwX⟩⟩⟩⟩
  -- components of `G - T` are monochromatic
  have hmono : ∀ z, z ∉ T → ∀ v ∈ rc (blockGraph J P) T z, (v ∈ A ↔ z ∈ A) := by
    intro z _
    apply rc_subset (Y := fun v => (v ∈ A ↔ z ∈ A)) Iff.rfl
    intro a b ha hab haT hbT
    rw [← ha]
    constructor
    · intro hbA
      by_contra haA
      exact hbT (hcross b a hab.symm hbA haA)
    · intro haA
      by_contra hbA
      exact haT (hcross a b hab haA hbA)
  obtain ⟨t, htT, e₀, he₀, hte₀, c₀, hc₀e, hc₀A⟩ := hTne
  have htA : t ∈ A := hTA htT
  have hc₀T : c₀ ∉ T := fun h => hc₀A (hTA h)
  have hCcomp : IsCompOf (blockGraph J P) T (rc (blockGraph J P) T c₀) := rc_isComp hc₀T
  have hCA : ∀ v ∈ rc (blockGraph J P) T c₀, v ∉ A := fun v hv h =>
    hc₀A ((hmono c₀ hc₀T v hv).1 h)
  have htc₀ : t ≠ c₀ := fun h => hc₀A (h ▸ htA)
  have htN : t ∈ nbhd (blockGraph J P) (rc (blockGraph J P) T c₀) :=
    mem_nbhd.2 ⟨fun h => hCA t h htA, c₀, self_mem_rc, adj_of_edge he₀ hc₀e hte₀ htc₀.symm⟩
  have hNT := nbhd_subset hCcomp
  have hbdC : bdry J (rc (blockGraph J P) T c₀) ⊆ bdry J S := by
    intro e he
    obtain ⟨heJ, ⟨x, hx⟩, ⟨y, hy⟩⟩ := mem_bdry.1 he
    rw [Finset.mem_inter] at hx
    rw [Finset.mem_sdiff] at hy
    have hxy : x ≠ y := fun h => hy.2 (h ▸ hx.2)
    rcases hCcomp.2.2 x hx.2 y (adj_of_edge heJ hx.1 hy.1 hxy) with h | h
    · exact absurd h hy.2
    · exact hbd e heJ y hy.1 x hx.1 (hTA h) (hCA x hx.2)
  by_cases hmin : IsMinCliqueSep (blockGraph J P) (nbhd (blockGraph J P) (rc (blockGraph J P) T c₀))
  · -- the neighbourhood of `C` is a small minimal clique separator: it lies in one block
    obtain ⟨b, hb⟩ := hsat _ ⟨t, htN⟩ (lt_of_le_of_lt (Finset.card_le_card hNT) hTr) hmin
    obtain ⟨hctN, c, hcC, hct⟩ := mem_nbhd.1 htN
    refine ⟨t, rc (blockGraph J P) T c₀, ⟨?_, hCcomp.2.1, ?_⟩,
      hnonempty _ c t hcC hctN (hCA c hcC) htA hct, hbdC⟩
    · rw [Finset.disjoint_left]
      intro v hv hvB
      exact hCA v hv ((hside t v (Finset.mem_filter.1 hvB).2.symm).1 htA)
    · intro u hu v huv
      rcases hCcomp.2.2 u hu v huv with h | h
      · exact Or.inl h
      · by_cases hvC : v ∈ rc (blockGraph J P) T c₀
        · exact Or.inl hvC
        · right
          have hvN : v ∈ nbhd (blockGraph J P) (rc (blockGraph J P) T c₀) :=
            mem_nbhd.2 ⟨hvC, u, hu, huv⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hb v hvN).trans (hb t htN).symm⟩
  · -- nonminimal frontier: `C` is the unique full component of `G - T`
    have hNeq : nbhd (blockGraph J P) (rc (blockGraph J P) T c₀) = T := by
      by_contra hne
      exact hmin (minsep hTcl hCcomp hne)
    have hTmin : ¬ IsMinCliqueSep (blockGraph J P) T := hNeq ▸ hmin
    have hBA : ∀ v ∈ Finset.univ.filter (fun v => P v = P t), v ∈ A := fun v hv =>
      (hside t v (Finset.mem_filter.1 hv).2.symm).1 htA
    have htB : t ∈ Finset.univ.filter (fun v => P v = P t) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
    have hc₀B : c₀ ∉ Finset.univ.filter (fun v => P v = P t) := fun h => hc₀A (hBA c₀ h)
    have hZcomp := rc_isComp (G := blockGraph J P) hc₀B
    have hCZ : rc (blockGraph J P) T c₀ ⊆
        rc (blockGraph J P) (Finset.univ.filter (fun v => P v = P t)) c₀ :=
      rc_mono (fun v hv hvB => hCA v hv (hBA v hvB))
    -- other components of `G - T` on shore `A` have neighbourhood inside `B` once they meet `B`
    have hL : ∀ z, z ∉ T → z ∈ A →
        (nbhd (blockGraph J P) (rc (blockGraph J P) T z) ∩
          Finset.univ.filter (fun v => P v = P t)).Nonempty →
        nbhd (blockGraph J P) (rc (blockGraph J P) T z) ⊆
          Finset.univ.filter (fun v => P v = P t) := by
      intro z hzT hzA hNB
      have hLcomp : IsCompOf (blockGraph J P) T (rc (blockGraph J P) T z) := rc_isComp hzT
      have hCL : rc (blockGraph J P) T c₀ ≠ rc (blockGraph J P) T z := by
        intro h
        exact hCA z (h ▸ self_mem_rc) hzA
      have hNL : nbhd (blockGraph J P) (rc (blockGraph J P) T z) ≠ T := by
        intro h
        exact hTmin ⟨hTcl, _, _, hCL, hCcomp, hLcomp, hNeq, h⟩
      obtain ⟨w, hw⟩ := hNB
      rw [Finset.mem_inter] at hw
      obtain ⟨b, hb⟩ := hsat _ ⟨w, hw.1⟩
        (lt_of_le_of_lt (Finset.card_le_card (nbhd_subset hLcomp)) hTr) (minsep hTcl hLcomp hNL)
      intro v hv
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        ((hb v hv).trans (hb w hw.1).symm).trans (Finset.mem_filter.1 hw.2).2⟩
    refine ⟨t, rc (blockGraph J P) (Finset.univ.filter (fun v => P v = P t)) c₀, hZcomp, ?_, ?_⟩
    · obtain ⟨hctN, c, hcC, hct⟩ := mem_nbhd.1 htN
      exact hnonempty _ c t (hCZ hcC) (fun h => rc_notMem hc₀B h htB) (hCA c hcC) htA hct
    · intro e he
      obtain ⟨heJ, ⟨x, hx⟩, ⟨y, hy⟩⟩ := mem_bdry.1 he
      rw [Finset.mem_inter] at hx
      rw [Finset.mem_sdiff] at hy
      have hxy : x ≠ y := fun h => hy.2 (h ▸ hx.2)
      have hyB := (hZcomp.2.2 x hx.2 y (adj_of_edge heJ hx.1 hy.1 hxy)).resolve_left hy.2
      have hyA := hBA y hyB
      by_cases hout : ∃ w ∈ e, w ∉ A
      · obtain ⟨w, hwe, hwA⟩ := hout
        exact hbd e heJ y hy.1 w hwe hyA hwA
      · exfalso
        have hout' : ∀ w ∈ e, w ∈ A := fun w hw => by
          by_contra h
          exact hout ⟨w, hw, h⟩
        obtain ⟨z, hze, hzT⟩ : ∃ z ∈ e, z ∉ T := by
          by_contra h
          have hsub : e ⊆ T := fun w hw => by
            by_contra hwT
            exact h ⟨w, hw, hwT⟩
          have := Finset.card_le_card hsub
          rw [hJ e heJ] at this
          omega
        have hLcomp : IsCompOf (blockGraph J P) T (rc (blockGraph J P) T z) := rc_isComp hzT
        have heL : ∀ w ∈ e, w ∈ rc (blockGraph J P) T z ∨
            w ∈ nbhd (blockGraph J P) (rc (blockGraph J P) T z) := by
          intro w hw
          by_cases hwz : w = z
          · exact Or.inl (hwz ▸ self_mem_rc)
          · have hadj := adj_of_edge (P := P) heJ hze hw (Ne.symm hwz)
            by_cases hwL : w ∈ rc (blockGraph J P) T z
            · exact Or.inl hwL
            · exact Or.inr (mem_nbhd.2 ⟨hwL, z, self_mem_rc, hadj⟩)
        by_cases hNB : (nbhd (blockGraph J P) (rc (blockGraph J P) T z) ∩
            Finset.univ.filter (fun v => P v = P t)).Nonempty
        · have hsubB := hL z hzT (hout' z hze) hNB
          have hc₀L : c₀ ∉ rc (blockGraph J P) T z := fun h =>
            hc₀A ((hmono z hzT c₀ h).2 (hout' z hze))
          have hLZ : ∀ v ∈ rc (blockGraph J P) (Finset.univ.filter (fun v => P v = P t)) c₀,
              v ∉ rc (blockGraph J P) T z :=
            rc_subset (Y := fun v => v ∉ rc (blockGraph J P) T z) hc₀L
              (fun a b ha hab haB _ hbL => haB (hsubB (mem_nbhd.2 ⟨ha, b, hbL, hab.symm⟩)))
          rcases heL x hx.1 with h | h
          · exact hLZ x hx.2 h
          · exact Finset.disjoint_left.1 hZcomp.1 hx.2 (hsubB h)
        · have hLB : ∀ v ∈ rc (blockGraph J P) T z,
              v ∉ Finset.univ.filter (fun v => P v = P t) := by
            intro v hvL hvB
            have htL : t ∉ rc (blockGraph J P) T z := fun h => rc_notMem hzT h htT
            have hvt : v ≠ t := fun h => htL (h ▸ hvL)
            have hadj : (blockGraph J P).Adj v t := ⟨hvt, Or.inl (Finset.mem_filter.1 hvB).2⟩
            exact hNB ⟨t, Finset.mem_inter.2 ⟨mem_nbhd.2 ⟨htL, v, hvL, hadj⟩, htB⟩⟩
          rcases heL y hy.1 with h | h
          · exact hLB y h hyB
          · exact hNB ⟨y, Finset.mem_inter.2 ⟨h, hyB⟩⟩

end HypRecov.FH

open HypRecov.FH in
theorem solution {n : ℕ} (E D : Finset (Finset (Fin n))) (r k : ℕ) (hr : 2 ≤ r) (hk : 3 ≤ k)
    (hE : ∀ e ∈ E, e.card = r) (hD : D ⊆ E) (P₀ P : Fin n → Fin n) (hco : Coarsens P₀ P)
    (hP : Safe E k P) (hterm : CompletionTerminal r (E \ D) P₀ P (Mpow k))
    (hsat : ∀ R : Finset (Fin n), R.Nonempty → R.card < r →
      IsMinCliqueSep (blockGraph (E \ D) P) R → ∃ b : Fin n, ∀ v ∈ R, P v = b)
    (S : Finset (Fin n)) (hS : cut E S < k) (hF : (bdry (E \ D) S).Nonempty) :
    ∃ (u : Fin n) (C : Finset (Fin n)),
      IsCompOf (blockGraph (E \ D) P) (Finset.univ.filter (fun v => P v = P u)) C ∧
        (bdry (E \ D) C).Nonempty ∧ bdry (E \ D) C ⊆ bdry (E \ D) S := by
  have hP₀ : Safe E k P₀ := fun S hS u v huv => hP S hS u v (hco u v huv)
  obtain ⟨A, hA, -, hT1, hTr, hTcl⟩ :=
    (theorem_5_3 E r k hr hk hE P₀ hP₀).2 D P hD hco hP hterm S hS hF
  have hside : ∀ u v, P u = P v → (u ∈ A ↔ v ∈ A) := by
    intro u v h
    rcases hA with rfl | rfl
    · exact hP A hS u v h
    · simp only [Finset.mem_compl]
      exact not_congr (hP S hS u v h)
  have hbd : ∀ e ∈ E \ D, ∀ a ∈ e, ∀ b ∈ e, a ∈ A → b ∉ A → e ∈ bdry (E \ D) S := by
    intro e he a ha b hb haA hbA
    rcases hA with rfl | rfl
    · exact mem_bdry.2 ⟨he, ⟨a, Finset.mem_inter.2 ⟨ha, haA⟩⟩, ⟨b, Finset.mem_sdiff.2 ⟨hb, hbA⟩⟩⟩
    · rw [Finset.mem_compl] at haA hbA
      exact mem_bdry.2 ⟨he, ⟨b, Finset.mem_inter.2 ⟨hb, not_not.1 hbA⟩⟩,
        ⟨a, Finset.mem_sdiff.2 ⟨ha, haA⟩⟩⟩
  have hfr : ∀ e ∈ bdry (E \ D) S, ∀ a ∈ e, a ∈ A → a ∈ HypRecov.frontier (E \ D) S A := by
    intro e he a ha haA
    unfold HypRecov.frontier
    exact Finset.mem_filter.2 ⟨haA, e, he, ha⟩
  have hTA : HypRecov.frontier (E \ D) S A ⊆ A := by
    unfold HypRecov.frontier
    exact Finset.filter_subset _ _
  have hTne : ∃ t ∈ HypRecov.frontier (E \ D) S A, ∃ e ∈ E \ D, t ∈ e ∧ ∃ b ∈ e, b ∉ A := by
    obtain ⟨t, ht⟩ := Finset.card_pos.1 hT1
    have ht' := ht
    unfold HypRecov.frontier at ht'
    obtain ⟨_, e, he, hte⟩ := Finset.mem_filter.1 ht'
    obtain ⟨heJ, ⟨x, hx⟩, ⟨y, hy⟩⟩ := mem_bdry.1 he
    rw [Finset.mem_inter] at hx
    rw [Finset.mem_sdiff] at hy
    refine ⟨t, ht, e, heJ, hte, ?_⟩
    rcases hA with rfl | rfl
    · exact ⟨y, hy.1, hy.2⟩
    · exact ⟨x, hx.1, fun h => (Finset.mem_compl.1 h) hx.2⟩
  have hcl : (blockGraph (E \ D) P).IsClique (HypRecov.frontier (E \ D) S A : Set (Fin n)) := by
    refine hTcl.mono ?_
    intro u v huv
    obtain ⟨hne, e, he, hu, hv⟩ := huv
    exact adj_of_edge he hu hv hne
  exact core (E \ D) P S A (HypRecov.frontier (E \ D) S A)
    (fun e he => hE e (Finset.mem_sdiff.1 he).1) hside hbd hfr hTA hTne hTr hcl hsat
