-- Prove2me | solution 1 for NetworkSumSecure.Solvability.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T09:45:56.47314+00:00
-- url     : https://prove2.me/submissions/26241084-298d-4061-9c33-95f7911d80d1

import Mathlib
import Definitions.hex_e3.hex_01.Def_NetworkSumSecure_Solvability_encoding
import Definitions.hex_7b.hex_37.Def_NetworkSumSecure_Solvability_network
import Definitions.hex_60.hex_8b.Def_NetworkSumSecure_Solvability_algorithm
import Theorems.hex_b5.hex_10.Thm_DirKECC1549_Main_edge_menger_avoid
import Theorems.hex_b1.hex_4a.Thm_NetworkSumSecure_Solvability_algorithm_1
import Theorems.hex_47.hex_ed.Thm_NetworkSumSecure_Solvability_theorem_6
import Theorems.hex_3f.hex_ec.Thm_NetworkSumSecure_Solvability_Supplement_lemma_7

section
open Classical

namespace NetworkSumSecure.Solvability
namespace Dev.Com

variable {V E U F : Type} [Field F] [Fintype E] {N : Network V E U} {z : U → ℕ}

/-- The causal traversal is a fixed point of the local rule. -/
theorem exec_fix (C : LocalCode N F z) (m : U → F) (k : Keys F z) (e : E) :
    execute C m k e = localSymbol C m k (execute C m k) e := by
  classical
  set l := List.ofFn C.order.edge with hl
  have hex : execute C m k = l.foldl
      (fun state e => Function.update state e (localSymbol C m k state e)) (fun _ => 0) := by
    unfold execute; rfl
  have hpw : l.Pairwise (fun a b => C.order.edge.symm a < C.order.edge.symm b) := by
    rw [hl, List.pairwise_ofFn]
    intro i j hij
    simpa using hij
  have hmem : e ∈ l := by
    rw [hl, List.mem_ofFn]
    exact ⟨C.order.edge.symm e, by simp⟩
  obtain ⟨l1, l2, h12⟩ := List.append_of_mem hmem
  have keep : ∀ (t : List E) (s : E → F) (x : E), x ∉ t →
      t.foldl (fun state e => Function.update state e (localSymbol C m k state e)) s x = s x := by
    intro t
    induction t with
    | nil => intro s x _; rfl
    | cons a t ih =>
      intro s x hx
      simp only [List.mem_cons, not_or] at hx
      rw [List.foldl_cons, ih _ _ hx.2, Function.update_of_ne hx.1]
  rw [h12] at hpw
  have h2 : ∀ b ∈ l2, C.order.edge.symm e < C.order.edge.symm b := by
    have := (List.pairwise_append.mp hpw).2.1
    exact (List.pairwise_cons.mp this).1
  set s1 := l1.foldl (fun state e => Function.update state e (localSymbol C m k state e))
    (fun _ => 0) with hs1
  set s2 := Function.update s1 e (localSymbol C m k s1 e) with hs2
  have hfin : execute C m k = l2.foldl
      (fun state e => Function.update state e (localSymbol C m k state e)) s2 := by
    rw [hex, h12, List.foldl_append, List.foldl_cons]
  have he2 : e ∉ l2 := fun h => lt_irrefl _ (h2 e h)
  have hval : execute C m k e = localSymbol C m k s1 e := by
    rw [hfin, keep l2 s2 e he2, hs2, Function.update_self]
  rw [hval]
  unfold localSymbol
  split_ifs with h
  · rfl
  · refine Finset.sum_congr rfl (fun d hd => ?_)
    have hd' : N.graph.head d = N.graph.tail e := by
      simpa [incoming] using hd
    have hlt := C.order.before d e hd'
    have hde : d ≠ e := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have hd2 : d ∉ l2 := fun h => lt_asymm hlt (h2 d h)
    rw [hfin, keep l2 s2 d hd2, hs2, Function.update_of_ne hde]

theorem col_source (C : LocalCode N F z) (e : E) (i : U) (h : N.graph.tail e = N.user i)
    (c : Coord z) :
    globalColumn C e c = if h' : c.1 = i then C.userCoeff i e (h' ▸ c.2) else 0 := by
  classical
  unfold globalColumn
  rw [exec_fix]
  unfold localSymbol
  have hex : ∃ i, N.graph.tail e = N.user i := ⟨i, h⟩
  rw [dif_pos hex]
  have hi : Classical.choose hex = i :=
    N.users_distinct ((Classical.choose_spec hex).symm.trans h)
  simp only []
  rw [hi]
  obtain ⟨u, o⟩ := c
  dsimp only
  by_cases hu : u = i
  · subst hu
    rw [dif_pos rfl]
    cases o with
    | none =>
      have h1 : ∀ x : Fin (z u), (⟨u, none⟩ : Coord z) ≠ ⟨u, some x⟩ := by
        intro x hx
        simp at hx
      simp [h1]
    | some j =>
      have h1 : (⟨u, some j⟩ : Coord z) ≠ ⟨u, none⟩ := by
        intro hx; simp at hx
      have h2 : ∀ x : Fin (z u), ((⟨u, some j⟩ : Coord z) = ⟨u, some x⟩) = (j = x) := by
        intro x; simp
      simp only [if_neg h1, h2]
      simp
  · rw [dif_neg hu]
    have h1 : (⟨u, o⟩ : Coord z) ≠ ⟨i, none⟩ := fun hx => hu (congrArg Sigma.fst hx)
    have h2 : ∀ x : Fin (z i), (⟨u, o⟩ : Coord z) ≠ ⟨i, some x⟩ :=
      fun x hx => hu (congrArg Sigma.fst hx)
    simp [h1, h2]

theorem col_relay (C : LocalCode N F z) (e : E) (h : ¬ ∃ i, N.graph.tail e = N.user i) :
    globalColumn C e = ∑ d ∈ incoming N (N.graph.tail e), C.relayCoeff d e • globalColumn C d := by
  classical
  funext c
  unfold globalColumn
  rw [exec_fix]
  unfold localSymbol
  rw [dif_neg h]
  simp

/-- Columns are determined by the two local rules. -/
theorem col_unique (C : LocalCode N F z) (g : E → Coord z → F)
    (hs : ∀ e i, N.graph.tail e = N.user i → g e = globalColumn C e)
    (hr : ∀ e, (¬ ∃ i, N.graph.tail e = N.user i) →
      g e = ∑ d ∈ incoming N (N.graph.tail e), C.relayCoeff d e • g d) :
    ∀ e, globalColumn C e = g e := by
  classical
  have key : ∀ n : ℕ, ∀ e : E, (C.order.edge.symm e).val = n → globalColumn C e = g e := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro e he
      by_cases h : ∃ i, N.graph.tail e = N.user i
      · obtain ⟨i, hi⟩ := h
        exact (hs e i hi).symm
      · rw [col_relay C e h, hr e h]
        refine Finset.sum_congr rfl (fun d hd => ?_)
        have hd' : N.graph.head d = N.graph.tail e := by simpa [incoming] using hd
        have hlt := C.order.before d e hd'
        rw [ih _ (he ▸ (Fin.lt_def.mp hlt)) d rfl]
  exact fun e => key _ e rfl

end Dev.Com
end NetworkSumSecure.Solvability
end

section
open Classical

namespace NetworkSumSecure.Solvability
namespace Dev.Path

variable {V E U : Type}

variable {N : Network V E U}

/-- Every user has a path to the server. -/
theorem exists_userPath (N : Network V E U) (i : U) : ∃ p : UserPath N, p.start = i := by
  obtain ⟨p, hp, h⟩ := N.reaches_server (N.user i) (N.user_ne_server i)
  exact ⟨⟨i, p, hp, h⟩, rfl⟩

end Dev.Path
end NetworkSumSecure.Solvability
end

section
open Classical

namespace NetworkSumSecure.Solvability
namespace Dev.Aug

variable {V E U : Type}

/-- The network with a super-source `none` and one source edge per coordinate. -/
def aug (N : Network V E U) (z : U → ℕ) :
    AtomicDynRouting.ResidenceTime.Network (Option V) (E ⊕ Coord z) :=
  { tail := Sum.elim (fun e => some (N.graph.tail e)) (fun _ => none)
    head := Sum.elim (fun e => some (N.graph.head e)) (fun c => some (N.user c.1)) }

theorem menger_generic {W A : Type} [Fintype W] [Fintype A]
    (G : AtomicDynRouting.ResidenceTime.Network W A) (s t : W) (k : ℕ)
    (h : ∀ X : Finset A, X.card < k → ∃ p, G.IsPathFrom s t p ∧ ∀ e ∈ p, e ∉ X) :
    ∃ P : Fin k → List A, (∀ i, G.IsPathFrom s t (P i)) ∧
      ∀ i j, i ≠ j → ∀ e, e ∈ P i → e ∉ P j := by
  classical
  let φV := Fintype.equivFin W
  let φE := Fintype.equivFin A
  let D : Fin (Fintype.card A) → Fin (Fintype.card W) × Fin (Fintype.card W) :=
    fun a => (φV (G.tail (φE.symm a)), φV (G.head (φE.symm a)))
  have toD : ∀ (p : List A) (u w : W), G.IsPathFrom u w p →
      DirKECC1549.Main.IsWalk D (φV u) (p.map φE) (φV w) := by
    intro p
    induction p with
    | nil => intro u w h; cases h; exact .nil _
    | cons e p ih =>
      intro u w h
      refine .cons (φE e) _ ?_ ?_
      · show φV (G.tail (φE.symm (φE e))) = φV u
        rw [Equiv.symm_apply_apply, h.1]
      · have := ih _ _ h.2
        show DirKECC1549.Main.IsWalk D (φV (G.head (φE.symm (φE e)))) _ _
        rw [Equiv.symm_apply_apply]; exact this
  have back : ∀ u p w, DirKECC1549.Main.IsWalk D u p w →
      G.IsPathFrom (φV.symm u) (φV.symm w) (p.map φE.symm) := by
    intro u p w h
    induction h with
    | nil u => exact rfl
    | cons e p he _ ih =>
      refine ⟨?_, ?_⟩
      · rw [← he]; simp [D]
      · simpa [D] using ih
  have := (DirKECC1549.Main.edge_menger_avoid D k (φV s) (φV t)).mpr (by
    intro X hX
    obtain ⟨p, hp, hav⟩ := h (X.map φE.symm.toEmbedding) (by simpa using hX)
    refine ⟨p.map φE, toD p _ _ hp, ?_⟩
    intro a ha hax
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    exact hav e he (Finset.mem_map.mpr ⟨φE e, hax, by simp⟩))
  obtain ⟨P, hP, hd⟩ := this
  refine ⟨fun i => (P i).map φE.symm, fun i => ?_, fun i j hij e hi hj => ?_⟩
  · have := back _ _ _ (hP i).1
    simpa using this
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
    obtain ⟨b, hb, hab⟩ := List.mem_map.mp hj
    have : b = a := φE.symm.injective hab
    subst this
    exact Finset.disjoint_left.mp (hd i j hij) (by simpa using ha) (by simpa using hb)

theorem lower_path (N : Network V E U) (z : U → ℕ) :
    ∀ (p : List (E ⊕ Coord z)) (u w : V), (aug N z).IsPathFrom (some u) (some w) p →
      ∃ q : List E, p = q.map Sum.inl ∧ N.graph.IsPathFrom u w q := by
  intro p
  induction p with
  | nil => intro u w h; exact ⟨[], rfl, Option.some.inj h⟩
  | cons e p ih =>
    intro u w h
    rcases e with e | c
    · obtain ⟨h1, h2⟩ := h
      obtain ⟨q, hq, hq'⟩ := ih _ _ h2
      exact ⟨e :: q, by simp [hq], Option.some.inj h1, hq'⟩
    · have := h.1
      simp [aug] at this

theorem paths_of_aug [Fintype V] [Fintype E] [Fintype U] (N : Network V E U) (z : U → ℕ) (k : ℕ)
    (h : ∀ X : Finset (E ⊕ Coord z), X.card < k →
      ∃ p, (aug N z).IsPathFrom none (some N.server) p ∧ ∀ e ∈ p, e ∉ X) :
    ∃ Q : Fin k → UserPath N, EdgeDisjoint Q ∧ ∀ i, pathCount Q i ≤ 1 + z i := by
  classical
  obtain ⟨P, hP, hd⟩ := menger_generic (aug N z) none (some N.server) k h
  have dec : ∀ j, ∃ (c : Coord z) (p : UserPath N), p.start = c.1 ∧
      P j = Sum.inr c :: p.edges.map Sum.inl := by
    intro j
    have hj := hP j
    rcases hPj : P j with _ | ⟨e, l⟩
    · rw [hPj] at hj
      exact absurd hj (by simp [AtomicDynRouting.ResidenceTime.Network.IsPathFrom])
    rw [hPj] at hj
    obtain ⟨h1, h2⟩ := hj
    rcases e with e | c
    · simp [aug] at h1
    obtain ⟨q, hq, hq'⟩ := lower_path N z l (N.user c.1) N.server h2
    have hne : q ≠ [] := by
      intro h0
      subst h0
      exact N.user_ne_server c.1 hq'
    exact ⟨c, ⟨c.1, q, hne, hq'⟩, rfl, by rw [hq]⟩
  choose c Q hs hQ using dec
  refine ⟨Q, ?_, ?_⟩
  · intro j k' hjk e hej hek
    refine hd j k' hjk (Sum.inl e) ?_ ?_
    · rw [hQ]; simp [hej]
    · rw [hQ]; simp [hek]
  · intro i
    unfold pathCount
    have : ∀ j, (Q j).start = i → ∃ o : Option (Fin (z i)), c j = ⟨i, o⟩ := by
      intro j hj
      rw [hs j] at hj
      rcases hcj : c j with ⟨u, o⟩
      rw [hcj] at hj
      subst hj
      exact ⟨o, rfl⟩
    choose o ho using this
    have hinj : Function.Injective (fun j : {j : Fin k // (Q j).start = i} => o j.1 j.2) := by
      intro a b hab
      by_contra hne
      have hne' : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
      have hc : c a.1 = c b.1 := by
        rw [ho a.1 a.2, ho b.1 b.2]
        exact congrArg (Sigma.mk (β := fun i => Option (Fin (z i))) i) hab
      refine hd a.1 b.1 hne' (Sum.inr (c a.1)) ?_ ?_
      · rw [hQ]; simp
      · rw [hQ, hc]; simp
    have := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_subtype, Fintype.card_option, Fintype.card_fin] at this
    omega

end Dev.Aug
end NetworkSumSecure.Solvability
end

section
open Classical
open scoped BigOperators

namespace NetworkSumSecure.Solvability
namespace Dev.T2

variable {V E U F : Type} [Field F] [Fintype E] {N : Network V E U} {z : U → ℕ}

/-- Every cut of the augmented network bounds the dimension of the server span. -/
theorem rank_le_cut [Fintype U] (C : LocalCode N F z) (X : Finset (E ⊕ Coord z))
    (hX : ¬ ∃ p, (Dev.Aug.aug N z).IsPathFrom none (some N.server) p ∧ ∀ e ∈ p, e ∉ X) :
    columnRank (globalColumn C) (incoming N N.server) ≤ X.card := by
  classical
  let Reach : Option V → Prop := fun v =>
    ∃ p, (Dev.Aug.aug N z).IsPathFrom none v p ∧ ∀ e ∈ p, e ∉ X
  have app : ∀ (P : List (E ⊕ Coord z)) (a b : Option V) (x : E ⊕ Coord z),
      (Dev.Aug.aug N z).IsPathFrom a b P → (Dev.Aug.aug N z).tail x = b →
      (Dev.Aug.aug N z).IsPathFrom a ((Dev.Aug.aug N z).head x) (P ++ [x]) := by
    intro P
    induction P with
    | nil => intro a b x h1 h2; cases h1; exact ⟨h2, rfl⟩
    | cons y P ih => intro a b x h1 h2; exact ⟨h1.1, ih _ _ _ h1.2 h2⟩
  have step : ∀ x, x ∉ X → Reach ((Dev.Aug.aug N z).tail x) → Reach ((Dev.Aug.aug N z).head x) := by
    rintro x hx ⟨p, hp, hav⟩
    refine ⟨p ++ [x], app _ _ _ _ hp rfl, fun e he => ?_⟩
    rcases List.mem_append.mp he with h | h
    · exact hav e h
    · rw [List.mem_singleton.mp h]; exact hx
  let gen : (E ⊕ Coord z) → (Coord z → F) :=
    Sum.elim (fun e => globalColumn C e) (fun c => Pi.single c 1)
  let W : Submodule F (Coord z → F) := Submodule.span F (X.image gen : Set (Coord z → F))
  have genmem : ∀ x ∈ X, gen x ∈ W := fun x hx =>
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
  have main : ∀ n : ℕ, ∀ e : E, (C.order.edge.symm e).val = n →
      ¬ Reach (some (N.graph.tail e)) → globalColumn C e ∈ W := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro e hn hr
      by_cases h : ∃ i, N.graph.tail e = N.user i
      · obtain ⟨i, hi⟩ := h
        have hsum : globalColumn C e
            = ∑ c : Coord z, globalColumn C e c • (Pi.single c 1 : Coord z → F) := by
          exact pi_eq_sum_univ' _
        rw [hsum]
        refine Submodule.sum_mem _ (fun c _ => ?_)
        by_cases hc : c.1 = i
        · refine Submodule.smul_mem _ _ (genmem (Sum.inr c) ?_)
          by_contra hcX
          apply hr
          have := step (Sum.inr c) hcX ⟨[], rfl, by simp⟩
          rw [hi, ← hc]
          exact this
        · rw [Dev.Com.col_source C e i hi, dif_neg hc, zero_smul]
          exact Submodule.zero_mem _
      · rw [Dev.Com.col_relay C e h]
        refine Submodule.sum_mem _ (fun d hd => Submodule.smul_mem _ _ ?_)
        have hd' : N.graph.head d = N.graph.tail e := by simpa [incoming] using hd
        by_cases hdX : Sum.inl d ∈ X
        · exact genmem _ hdX
        have hlt := C.order.before d e hd'
        refine ih _ (hn ▸ (Fin.lt_def.mp hlt)) d rfl (fun hrd => hr ?_)
        have := step (Sum.inl d) hdX hrd
        rw [← hd']
        exact this
  have hle : columnSpan (globalColumn C) (incoming N N.server) ≤ W := by
    unfold columnSpan
    rw [Submodule.span_le]
    rintro _ ⟨⟨d, hd⟩, rfl⟩
    have hd' : N.graph.head d = N.server := by simpa [incoming] using hd
    show globalColumn C d ∈ W
    by_cases hdX : Sum.inl d ∈ X
    · exact genmem _ hdX
    refine main _ d rfl (fun hrd => hX ?_)
    have := step (Sum.inl d) hdX hrd
    have h2 : (Dev.Aug.aug N z).head (Sum.inl d) = some N.server := congrArg some hd'
    rw [h2] at this
    exact this
  unfold columnRank
  refine (Submodule.finrank_mono hle).trans ?_
  exact (finrank_span_finset_le_card _).trans Finset.card_image_le

theorem pad [Fintype U] [Fintype F] {z' : U → ℕ} (C' : LocalCode N F z') (r : ℕ)
    (hR : RankValid C' r) (hz : ∀ i, z' i ≤ z i) :
    ∃ C : LocalCode N F z, RankValid C r := by
  classical
  let ι : (i : U) → Option (Fin (z' i)) → Option (Fin (z i)) :=
    fun i => Option.map (Fin.castLE (hz i))
  have ιinj : ∀ i, Function.Injective (ι i) :=
    fun i => Option.map_injective (Fin.castLE_injective (hz i))
  let κ : Coord z' → Coord z := fun c => ⟨c.1, ι c.1 c.2⟩
  have κinj : Function.Injective κ := by
    rintro ⟨a, x⟩ ⟨b, y⟩ h
    have h1 : a = b := congrArg Sigma.fst h
    subst h1
    have h2 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    have h3 : x = y := ιinj a h2
    exact congrArg (Sigma.mk (β := fun i => Option (Fin (z' i))) a) h3
  let ext : (Coord z' → F) →ₗ[F] (Coord z → F) := Function.ExtendByZero.linearMap F κ
  have extinj : Function.Injective ext := by
    intro v w h
    funext c
    have := congrFun h (κ c)
    simpa [ext, κinj.extend_apply] using this
  let C : LocalCode N F z :=
    { order := C'.order
      userCoeff := fun i e => Function.extend (ι i) (C'.userCoeff i e) 0
      relayCoeff := C'.relayCoeff }
  have hcol : ∀ e, globalColumn C e = ext (globalColumn C' e) := by
    refine Dev.Com.col_unique C (fun e => ext (globalColumn C' e)) ?_ ?_
    · intro e i hi
      funext c
      show Function.extend κ (globalColumn C' e) 0 c = globalColumn C e c
      rw [Dev.Com.col_source C e i hi]
      obtain ⟨u, o⟩ := c
      dsimp only
      by_cases ho : ∃ o', ι u o' = o
      · obtain ⟨o', rfl⟩ := ho
        show Function.extend κ (globalColumn C' e) 0 (κ ⟨u, o'⟩) = _
        rw [κinj.extend_apply, Dev.Com.col_source C' e i hi]
        dsimp only
        by_cases hu : u = i
        · subst hu
          rw [dif_pos rfl, dif_pos rfl]
          show C'.userCoeff u e o' = Function.extend (ι u) (C'.userCoeff u e) 0 (ι u o')
          rw [(ιinj u).extend_apply]
        · rw [dif_neg hu, dif_neg hu]
      · have h1 : ¬ ∃ c', κ c' = ⟨u, o⟩ := by
          rintro ⟨⟨a, x⟩, h⟩
          have h1 : a = u := congrArg Sigma.fst h
          subst h1
          exact ho ⟨x, eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
        rw [Function.extend_apply' _ _ _ h1]
        by_cases hu : u = i
        · subst hu
          rw [dif_pos rfl]
          show (0 : F) = Function.extend (ι u) (C'.userCoeff u e) 0 o
          rw [Function.extend_apply' _ _ _ ho]
          rfl
        · rw [dif_neg hu]; rfl
    · intro e he
      show ext (globalColumn C' e) = _
      rw [Dev.Com.col_relay C' e he, map_sum]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [map_smul]
  refine ⟨C, ?_, ?_⟩
  · have : columnSpan (globalColumn C) (incoming N N.server)
        = (columnSpan (globalColumn C') (incoming N N.server)).map ext := by
      unfold columnSpan
      rw [Submodule.map_span, ← Set.range_comp]
      congr 2
      funext d
      exact hcol d.val
    have h1 := hR.1
    unfold columnRank at h1 ⊢
    rw [this]
    rw [← (Submodule.equivMapOfInjective ext extinj _).finrank_eq]
    exact h1
  · intro i
    have h1 := hR.2 i
    unfold userRank at h1 ⊢
    rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero, Submodule.span_eq_bot] at h1 ⊢
    intro h
    apply h1
    rintro _ ⟨e, rfl⟩
    funext o
    have h2 := congrFun (h _ ⟨e, rfl⟩) (ι i o)
    have : (⟨i, ι i o⟩ : Coord z) = κ ⟨i, o⟩ := rfl
    simp only [hcol, Pi.zero_apply] at h2
    rw [this] at h2
    change Function.extend κ (globalColumn C' e.val) 0 (κ ⟨i, o⟩) = 0 at h2
    rw [κinj.extend_apply] at h2
    exact h2

end Dev.T2

namespace Supplement

theorem chk_theorem_2 {V E U : Type} [Fintype V] [Fintype E] [Fintype U]
    (N : Network V E U) (r : ℕ) (z : U → ℕ) :
    (∀ (F : Type) [Field F] [Fintype F],
      (∃ (C : LocalCode N F z) (φ : Decoder N F), Feasible C φ r) →
        ∃ Q : Fin (r + 1) → UserPath N,
          EdgeDisjoint Q ∧ ∀ i, pathCount Q i ≤ 1 + z i) ∧
    (∀ (F : Type) [Field F] [Fintype F],
      fieldThreshold (E := E) (U := U) r ≤ Fintype.card F →
        ((∃ (C : LocalCode N F z) (φ : Decoder N F), Feasible C φ r) ↔
          ∃ Q : Fin (r + 1) → UserPath N,
            EdgeDisjoint Q ∧ ∀ i, pathCount Q i ≤ 1 + z i)) := by
  classical
  have nec : ∀ (F : Type) [Field F] [Fintype F],
      (∃ (C : LocalCode N F z) (φ : Decoder N F), Feasible C φ r) →
        ∃ Q : Fin (r + 1) → UserPath N,
          EdgeDisjoint Q ∧ ∀ i, pathCount Q i ≤ 1 + z i := by
    intro F _ _ ⟨C, φ, h⟩
    refine Dev.Aug.paths_of_aug N z (r + 1) (fun X hX => ?_)
    by_contra hc
    have h7 := lemma_7 N r z C φ h
    have := Dev.T2.rank_le_cut C X hc
    omega
  refine ⟨nec, fun F _ _ hq => ⟨nec F, ?_⟩⟩
  rintro ⟨Q, hQ, hcnt⟩
  have aux : ∀ i : {i : U // pathCount Q i = 0}, ∃ p : UserPath N, p.start = i.val :=
    fun i => Dev.Path.exists_userPath N i.val
  choose p hp using aux
  let D : PathData N (r + 1) := ⟨Q, hQ, p, hp⟩
  have hq' : Fintype.card U + 1 < Fintype.card F := by
    have : 1 ≤ (wiretapSets (E := E) r).card := by
      refine Finset.card_pos.mpr ⟨∅, ?_⟩
      simp [wiretapSets]
    unfold fieldThreshold at hq
    omega
  obtain ⟨⟨O, I, trace, htr⟩, -, hout⟩ := algorithm_1 (F := F) N r D hq'
  obtain ⟨-, -, -, C', -, hR⟩ := hout O I trace htr
  have hz : ∀ i, pathKeys D.Q i ≤ z i := by
    intro i
    have := hcnt i
    show pathCount Q i - 1 ≤ z i
    omega
  obtain ⟨C₀, hC₀⟩ := Dev.T2.pad (z := z) C' r hR hz
  obtain ⟨B, C, φ, -, hF⟩ := theorem_6 N r hq z C₀ hC₀
  exact ⟨C, φ, hF⟩

end Supplement
end NetworkSumSecure.Solvability
end

theorem solution : type_of% @NetworkSumSecure.Solvability.Supplement.chk_theorem_2 := @NetworkSumSecure.Solvability.Supplement.chk_theorem_2
