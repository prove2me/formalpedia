-- Prove2me | solution 1 for SPGT.S58.crst_8_5_claim3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:09:49.23359+00:00
-- url     : https://prove2.me/submissions/aaa0529d-838e-4f8b-892a-063b733002d4

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem
import Theorems.hex_dd.hex_ab.Thm_SPGT_S58_crst_5_8
import Theorems.hex_f3.hex_22.Thm_SPGT_S58_outcome1_enlargement

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace S58l

theorem deg3 {W : Type*} [Fintype W] [DecidableEq W] (J : SimpleGraph W) (hJ : IsThreeConn J) (w : W) :
    ∃ v₁ v₂ v₃, J.Adj w v₁ ∧ J.Adj w v₂ ∧ J.Adj w v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ := by
  classical
  by_contra hcon
  push Not at hcon
  let T : Finset W := Finset.univ.filter (fun v => J.Adj w v)
  have hT : T.card ≤ 2 := by
    by_contra hT
    push Not at hT
    obtain ⟨v₁, h1, v₂, h2, v₃, h3, h12, h13, h23⟩ := Finset.two_lt_card.mp hT
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2 h3
    exact h23 (hcon v₁ v₂ v₃ h1 h2 h3 h12 h13)
  have hc := hJ.2 T hT
  have hwT : w ∉ T := by simp [T]
  obtain ⟨z, hz⟩ : ∃ z, z ∉ T ∧ z ≠ w := by
    by_contra hz
    push Not at hz
    have : (Finset.univ : Finset W) ⊆ insert w T := by
      intro z _
      by_cases h : z ∈ T
      · exact Finset.mem_insert_of_mem h
      · rw [hz z h]; exact Finset.mem_insert_self _ _
    have := Finset.card_le_card this
    have h2 := Finset.card_insert_le w T
    have h4 := hJ.1
    simp only [Finset.card_univ] at this
    omega
  obtain ⟨p⟩ := hc.preconnected ⟨w, by simpa using hwT⟩ ⟨z, by simpa using hz.1⟩
  cases p with
  | nil => exact hz.2 rfl
  | @cons _ x _ h _ =>
    rw [SimpleGraph.comap_adj] at h
    have hx := x.2
    simp only [Function.Embedding.subtype_apply] at h
    exact hx (by simp [T, h])

theorem nbr_ne {W : Type*} [Fintype W] [DecidableEq W] (J : SimpleGraph W) (hJ : IsThreeConn J)
    (w a : W) : ∃ v, J.Adj w v ∧ v ≠ a := by
  obtain ⟨v₁, v₂, v₃, h1, h2, h3, h12, h13, h23⟩ := deg3 J hJ w
  by_cases h : v₁ = a
  · exact ⟨v₂, h2, fun e => h12 (h.trans e.symm)⟩
  · exact ⟨v₁, h1, h⟩

theorem nbr_ne2 {W : Type*} [Fintype W] [DecidableEq W] (J : SimpleGraph W) (hJ : IsThreeConn J)
    (w a b : W) : ∃ v, J.Adj w v ∧ v ≠ a ∧ v ≠ b := by
  obtain ⟨v₁, v₂, v₃, h1, h2, h3, h12, h13, h23⟩ := deg3 J hJ w
  by_cases ha1 : v₁ = a
  · by_cases hb2 : v₂ = b
    · exact ⟨v₃, h3, fun e => h13 (ha1.trans e.symm), fun e => h23 (hb2.trans e.symm)⟩
    · exact ⟨v₂, h2, fun e => h12 (ha1.trans e.symm), hb2⟩
  · by_cases hb1 : v₁ = b
    · by_cases ha2 : v₂ = a
      · exact ⟨v₃, h3, fun e => h23 (ha2.trans e.symm), fun e => h13 (hb1.trans e.symm)⟩
      · exact ⟨v₂, h2, ha2, fun e => h12 (hb1.trans e.symm)⟩
    · exact ⟨v₁, h1, ha1, hb1⟩

theorem two_nbrs_ne {W : Type*} [Fintype W] [DecidableEq W] (J : SimpleGraph W) (hJ : IsThreeConn J)
    (w a : W) : ∃ v₁ v₂, J.Adj w v₁ ∧ J.Adj w v₂ ∧ v₁ ≠ v₂ ∧ v₁ ≠ a ∧ v₂ ≠ a := by
  obtain ⟨v₁, h1, h1a⟩ := nbr_ne J hJ w a
  obtain ⟨v₂, h2, h2a, h21⟩ := nbr_ne2 J hJ w a v₁
  exact ⟨v₁, v₂, h1, h2, fun e => h21 e.symm, h1a, h2a⟩

section strip
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {S : W → W → Set V} {N : W → Set V}

theorem ss_same_edge (hS : IsStripSystem J G S N) {a b c d : W} (hab : J.Adj a b) (hcd : J.Adj c d)
    {z : V} (h1 : z ∈ S a b) (h2 : z ∈ S c d) : s(a, b) = s(c, d) := by
  by_contra h
  exact Set.disjoint_left.mp (hS.2.1 a b c d hab hcd h) h1 h2

theorem ss_N_end (hS : IsStripSystem J G S N) {t a b : W} (hab : J.Adj a b) {z : V}
    (hz : z ∈ N t) (hzS : z ∈ S a b) : t = a ∨ t = b := by
  obtain ⟨c, htc, hc⟩ := hS.2.2.1 t z hz
  have := ss_same_edge hS htc hab hc hzS
  rcases Sym2.eq_iff.mp this with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr h

theorem rung_reverse (hS : IsStripSystem J G S N) {u v : W} (huv : J.Adj u v) {Q : List V}
    (hQ : IsRung G S N u v Q) : IsRung G S N v u Q.reverse := by
  obtain ⟨hP, hSm, hNu, hNv⟩ := hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by simpa using hP.1, List.nodup_reverse.mpr hP.2.1, ?_⟩
    intro i j
    have hi := i.2; have hj := j.2
    simp only [List.length_reverse] at hi hj
    simp only [List.get_eq_getElem, List.getElem_reverse]
    have := hP.2.2 ⟨Q.length - 1 - i.1, by omega⟩ ⟨Q.length - 1 - j.1, by omega⟩
    simp only [List.get_eq_getElem] at this
    rw [this]
    omega
  · intro z hz; rw [← hS.1 u v huv]; exact hSm z (List.mem_reverse.mp hz)
  · intro z hz; rw [List.head?_reverse]; exact hNv z (List.mem_reverse.mp hz)
  · intro z hz; rw [List.getLast?_reverse]; exact hNu z (List.mem_reverse.mp hz)

theorem choice_exists [Fintype W] (hS : IsStripSystem J G S N) (Q : W → W → List V)
    (hQ : ∀ u v, J.Adj u v → IsRung G S N u v (Q u v)) :
    ∃ R, IsChoiceOfRungs J G S N R ∧ ∀ u v, J.Adj u v → R u v = Q u v ∨ R u v = (Q v u).reverse := by
  classical
  let e := Fintype.equivFin W
  let R : W → W → List V := fun u v => if (e u).1 ≤ (e v).1 then Q u v else (Q v u).reverse
  refine ⟨R, fun u v huv => ⟨?_, ?_⟩, fun u v huv => ?_⟩
  · simp only [R]
    split_ifs
    · exact hQ u v huv
    · exact rung_reverse hS huv.symm (hQ v u huv.symm)
  · simp only [R]
    have hne : (e u).1 ≠ (e v).1 := by
      intro h; exact huv.ne (e.injective (Fin.ext h))
    split_ifs with h1 h2 h2
    · omega
    · simp
    · rfl
    · omega
  · simp only [R]; split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem choice_app_sub {R : W → W → List V} (hR : ∀ u v, J.Adj u v → IsRung G S N u v (R u v)) :
    appVerts J R ⊆ ssVerts J S := by
  rintro y ⟨u, v, huv, hy⟩
  exact ⟨u, v, huv, (hR u v huv).2.1 y hy⟩

end strip

theorem app_same_edge {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
    (hR : IsAppearance J G R) {a b c d : W} (hab : J.Adj a b) (hcd : J.Adj c d) {z : V}
    (h1 : z ∈ R a b) (h2 : z ∈ R c d) : s(a, b) = s(c, d) := by
  by_contra h
  exact hR.2.1 a b c d hab hcd h z h1 h2

theorem head_mem {V : Type*} {l : List V} {x : V} (h : l.head? = some x) : x ∈ l :=
  List.mem_of_head? h

theorem last_mem {V : Type*} {l : List V} {x : V} (h : l.getLast? = some x) : x ∈ l :=
  List.mem_of_getLast? h

theorem edge_has {W : Type*} {a b c : W} (h : s(a, b) = s(c, b) ∨ s(a, b) = s(b, c)) : True := trivial

theorem sym2_mem_left {W : Type*} {a b c d : W} (h : s(a, b) = s(c, d)) : c = a ∨ c = b := by
  rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact Or.inl h1.symm
  · exact Or.inr h2.symm

theorem conn_of_path {V : Type*} (G : SimpleGraph V) (l : List V) (hl : IsInducedPath G l) :
    IsConnectedSet G {z | z ∈ l} := by
  have hadj : ∀ i (h : i + 1 < l.length), G.Adj l[i] l[i+1] := by
    intro i h
    have := (hl.2.2 ⟨i, by omega⟩ ⟨i+1, h⟩).2 (Or.inl rfl)
    simpa using this
  have reach : ∀ k (hk : k < l.length),
      (G.induce {z | z ∈ l}).Reachable ⟨l[0], List.getElem_mem (by omega)⟩ ⟨l[k], List.getElem_mem hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; rfl
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      show G.Adj l[k] l[k+1]
      exact hadj k hk
  intro x hx y hy
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  exact (reach i hi).symm.trans (reach j hj)

end S58l

namespace S58l

theorem sym2_has {W : Type*} {c d b e : W} (h : s(c, d) = s(b, e)) : c = b ∨ d = b := by
  rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact Or.inl h1
  · exact Or.inr h2

theorem head_exists {V : Type*} {l : List V} (h : l ≠ []) : ∃ x, l.head? = some x := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => exact ⟨a, rfl⟩

theorem appN_not_on {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
    (hR : IsAppearance J G R) {b₁ b₂ : W} (hb : J.Adj b₁ b₂) {r₁ x : V}
    (hr : (R b₁ b₂).head? = some r₁) (hx : x ∈ appN J R b₁) (hxr : x ≠ r₁) : x ∉ R b₁ b₂ := by
  intro hxR
  obtain ⟨u, hb1u, hh⟩ := hx
  have e := app_same_edge hR hb1u hb (head_mem hh) hxR
  rcases Sym2.eq_iff.mp e with ⟨-, h⟩ | ⟨h, -⟩
  · subst h; rw [hr] at hh; exact hxr (Option.some.inj hh).symm
  · exact hb.ne h

end S58l

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace S58l

theorem claim3 {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (S : W → W → Set V) (N : W → Set V) (hmax : IsMaximalSS J G S N)
    (hnoE : ¬ EnlargementAppearsNondeg J G)
    (hK4 : IsK4Graph J → IsNondegenerateSS J G S N)
    (happ : ∀ R, IsChoiceOfRungs J G S N R → IsAppearance J G R ∧ (IsK4Graph J → ¬ IsDegenerateApp J R))
    (F : Set V) (hFc : IsConnectedSet G F) (hFd : ∀ f ∈ F, f ∉ ssVerts J S)
    (hsat : ∀ f ∈ F, ∀ R, IsChoiceOfRungs J G S N R → ¬ Saturates J (appS R) (appN J R) {x | G.Adj f x})
    (hmin : ∀ F' ⊆ F, F' ≠ F → IsConnectedSet G F' → IsLocal J S N (attachments G F' (ssVerts J S)))
    (hX : ¬ IsLocal J S N (attachments G F (ssVerts J S)))
    (h2 : ¬ ∃ v, ∀ x ∈ attachments G F (ssVerts J S), ∃ u, J.Adj u v ∧ x ∈ S u v) :
    ∃ a b c d, J.Adj a b ∧ J.Adj c d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
      (∃ x ∈ attachments G F (ssVerts J S), x ∈ S a b) ∧ (∃ x ∈ attachments G F (ssVerts J S), x ∈ S c d) := by
  classical
  have hS := hmax.1
  set X := attachments G F (ssVerts J S) with hXdef
  by_contra hno
  have hrung : ∀ u v, J.Adj u v → ∀ z ∈ S u v, ∃ Q, IsRung G S N u v Q ∧ z ∈ Q := hS.2.2.2.1
  obtain ⟨Rs, hRs, -⟩ := hS.2.2.2.2.2.2
  let Q : W → W → List V := fun u v =>
    if h : J.Adj u v ∧ ∃ x ∈ X, x ∈ S u v then
      Classical.choose (hrung u v h.1 _ (Classical.choose_spec h.2).2)
    else Rs u v
  have hQ : ∀ u v, J.Adj u v → IsRung G S N u v (Q u v) ∧
      ((∃ x ∈ X, x ∈ S u v) → ∃ x ∈ X, x ∈ Q u v) := by
    intro u v huv
    by_cases h : ∃ x ∈ X, x ∈ S u v
    · have hh : J.Adj u v ∧ ∃ x ∈ X, x ∈ S u v := ⟨huv, h⟩
      have e : Q u v = Classical.choose (hrung u v hh.1 _ (Classical.choose_spec hh.2).2) :=
        dif_pos hh
      have spec := Classical.choose_spec (hrung u v hh.1 _ (Classical.choose_spec hh.2).2)
      rw [e]
      exact ⟨spec.1, fun _ => ⟨_, (Classical.choose_spec hh.2).1, spec.2⟩⟩
    · have hh : ¬ (J.Adj u v ∧ ∃ x ∈ X, x ∈ S u v) := fun h' => h h'.2
      have e : Q u v = Rs u v := dif_neg hh
      rw [e]
      exact ⟨(hRs u v huv).1, fun h' => absurd h' h⟩
  obtain ⟨R, hRc, hRQ⟩ := choice_exists hS Q (fun u v h => (hQ u v h).1)
  have hmeet : ∀ a b, J.Adj a b → (∃ x ∈ X, x ∈ S a b) → ∃ x ∈ X, x ∈ R a b := by
    intro a b hab hK
    rcases hRQ a b hab with e | e
    · rw [e]; exact (hQ a b hab).2 hK
    · rw [e]
      have hK' : ∃ x ∈ X, x ∈ S b a := by rw [← hS.1 a b hab]; exact hK
      obtain ⟨x, hx, hxQ⟩ := (hQ b a hab.symm).2 hK'
      exact ⟨x, hx, List.mem_reverse.mpr hxQ⟩
  have hRapp := (happ R hRc).1
  have hRnd := (happ R hRc).2
  have hsub := choice_app_sub (fun u v h => (hRc u v h).1)

  have fin : (∃ v, ∀ c d, J.Adj c d → (∃ x ∈ X, x ∈ S c d) → c = v ∨ d = v) → False := by
    rintro ⟨v, hv⟩
    apply h2
    refine ⟨v, fun x hx => ?_⟩
    obtain ⟨c, d, hcd, hxS⟩ := hx.1
    rcases hv c d hcd ⟨x, hx, hxS⟩ with rfl | rfl
    · exact ⟨d, hcd.symm, by rw [← hS.1 c d hcd]; exact hxS⟩
    · exact ⟨c, hcd, hxS⟩
  apply fin
  by_cases hloc : IsLocal J (appS R) (appN J R) (attachments G F (appVerts J R))
  · rcases hloc with ⟨v, hv⟩ | ⟨a, b, hab, hsub'⟩
    · refine ⟨v, fun c d hcd hK => ?_⟩
      obtain ⟨x, hxX, hxR⟩ := hmeet c d hcd hK
      have hxA : x ∈ attachments G F (appVerts J R) := ⟨⟨c, d, hcd, hxR⟩, hxX.2⟩
      obtain ⟨w, hvw, hh⟩ := hv hxA
      have e := app_same_edge hRapp hcd hvw hxR (head_mem hh)
      exact sym2_has e
    · refine ⟨a, fun c d hcd hK => ?_⟩
      obtain ⟨x, hxX, hxR⟩ := hmeet c d hcd hK
      have hxA : x ∈ attachments G F (appVerts J R) := ⟨⟨c, d, hcd, hxR⟩, hxX.2⟩
      have hxab : x ∈ R a b := hsub' hxA
      have e := app_same_edge hRapp hcd hab hxR hxab
      rcases Sym2.eq_iff.mp e with ⟨h, -⟩ | ⟨-, h⟩
      · exact Or.inl h
      · exact Or.inr h
  · obtain ⟨P, hP, hPF, p₁, p₂, h₁, h₂, hout⟩ := SPGT.S58.crst_5_8 G hG J hJ R hRapp F hFc
      (fun f hf hfa => hFd f hf (hsub hfa)) hloc (fun f hf hmaj => hsat f hf R hRc hmaj.2)
    have hp1F : p₁ ∈ F := hPF p₁ (head_mem h₁)
    have hp2F : p₂ ∈ F := hPF p₂ (last_mem h₂)
    rcases hout with ⟨c₁, c₂, hc₁, hc₂, hnb, hd₁, hd₂, hoth⟩ | ⟨b₁, b₂, r₁, r₂, hb, hr1, hr2, hcase⟩
    · exact absurd (SPGT.S58.outcome1_enlargement G hG J hJ R hRapp hRnd P hP
        (fun z hz hza => hFd z (hPF z hz) (hsub hza)) p₁ p₂ h₁ h₂ c₁ c₂ hc₁ hc₂ hnb hd₁ hd₂ hoth) hnoE
    · have hRb := (hRc b₁ b₂ hb).1
      have hr2' : (R b₂ b₁).head? = some r₂ := by
        rw [(hRc b₁ b₂ hb).2, List.head?_reverse]; exact hr2

      have twoSides : ∀ q1 ∈ F, ∀ q2 ∈ F, (∀ x ∈ appN J R b₁, x ≠ r₁ → G.Adj q1 x) →
          (∀ x ∈ appN J R b₂, x ≠ r₂ → G.Adj q2 x) → False := by
        intro q1 hq1 q2 hq2 hA hB
        obtain ⟨w, hb1w, hw⟩ := nbr_ne J hJ b₁ b₂
        obtain ⟨w', hb2w', hw'1, hw'w⟩ := nbr_ne2 J hJ b₂ b₁ w
        obtain ⟨x1, hx1⟩ := head_exists (hRc b₁ w hb1w).1.1.1
        obtain ⟨x2, hx2⟩ := head_exists (hRc b₂ w' hb2w').1.1.1
        have hx1N : x1 ∈ appN J R b₁ := ⟨w, hb1w, hx1⟩
        have hx2N : x2 ∈ appN J R b₂ := ⟨w', hb2w', hx2⟩
        have hx1r : x1 ≠ r₁ := by
          intro e; subst e
          have := app_same_edge hRapp hb1w hb (head_mem hx1) (head_mem hr1)
          rcases Sym2.eq_iff.mp this with ⟨-, h⟩ | ⟨h, -⟩
          · exact hw h
          · exact hb.ne h
        have hx2r : x2 ≠ r₂ := by
          intro e; subst e
          have := app_same_edge hRapp hb2w' hb.symm (head_mem hx2) (head_mem hr2')
          rcases Sym2.eq_iff.mp this with ⟨-, h⟩ | ⟨h, -⟩
          · exact hw'1 h
          · exact hb.ne h.symm
        have hx1S : x1 ∈ S b₁ w := (hRc b₁ w hb1w).1.2.1 x1 (head_mem hx1)
        have hx2S : x2 ∈ S b₂ w' := (hRc b₂ w' hb2w').1.2.1 x2 (head_mem hx2)
        apply hno
        refine ⟨b₁, w, b₂, w', hb1w, hb2w', hb.ne, fun e => hw'1 e.symm, hw, fun e => hw'w e.symm,
          ⟨x1, ⟨⟨b₁, w, hb1w, hx1S⟩, q1, hq1, hA x1 hx1N hx1r⟩, hx1S⟩,
          ⟨x2, ⟨⟨b₂, w', hb2w', hx2S⟩, q2, hq2, hB x2 hx2N hx2r⟩, hx2S⟩⟩
      rcases hcase with ⟨hpa, ⟨y, hyR, hyr, hpy⟩, hothers⟩ | ⟨hpa, hpb, -, -⟩ |
          ⟨heq, hp, -, -⟩ | ⟨-, hpa, hpb, -, -⟩
      · 
        have hFP : {z | z ∈ P} = F := by
          by_contra hne
          have hloc' := hmin {z | z ∈ P} (fun z hz => hPF z hz) hne (conn_of_path G P hP)
          obtain ⟨w1, w2, h1a, h2a, hw12, hw1, hw2⟩ := two_nbrs_ne J hJ b₁ b₂
          obtain ⟨x1, hx1⟩ := head_exists (hRc b₁ w1 h1a).1.1.1
          obtain ⟨x2, hx2⟩ := head_exists (hRc b₁ w2 h2a).1.1.1
          have hne1 : x1 ≠ r₁ := by
            intro e; subst e
            have := app_same_edge hRapp h1a hb (head_mem hx1) (head_mem hr1)
            rcases Sym2.eq_iff.mp this with ⟨-, h⟩ | ⟨h, -⟩
            · exact hw1 h
            · exact hb.ne h
          have hne2 : x2 ≠ r₁ := by
            intro e; subst e
            have := app_same_edge hRapp h2a hb (head_mem hx2) (head_mem hr1)
            rcases Sym2.eq_iff.mp this with ⟨-, h⟩ | ⟨h, -⟩
            · exact hw2 h
            · exact hb.ne h
          have hx1S : x1 ∈ S b₁ w1 := (hRc b₁ w1 h1a).1.2.1 x1 (head_mem hx1)
          have hx2S : x2 ∈ S b₁ w2 := (hRc b₁ w2 h2a).1.2.1 x2 (head_mem hx2)
          have hA1 : x1 ∈ attachments G {z | z ∈ P} (ssVerts J S) :=
            ⟨⟨b₁, w1, h1a, hx1S⟩, p₁, head_mem h₁, hpa x1 ⟨w1, h1a, hx1⟩ hne1⟩
          have hA2 : x2 ∈ attachments G {z | z ∈ P} (ssVerts J S) :=
            ⟨⟨b₁, w2, h2a, hx2S⟩, p₁, head_mem h₁, hpa x2 ⟨w2, h2a, hx2⟩ hne2⟩
          have hyS : y ∈ S b₁ b₂ := hRb.2.1 y hyR
          have hAy : y ∈ attachments G {z | z ∈ P} (ssVerts J S) :=
            ⟨⟨b₁, b₂, hb, hyS⟩, p₂, last_mem h₂, hpy⟩
          rcases hloc' with ⟨t, ht⟩ | ⟨c, d, hcd, hcdS⟩
          · have e1 := ss_N_end hS h1a (ht hA1) hx1S
            have e2 := ss_N_end hS h2a (ht hA2) hx2S
            have htb : t = b₁ := by
              rcases e1 with h | h
              · exact h
              · rcases e2 with h' | h'
                · exact h'
                · exact absurd (h.symm.trans h') hw12
            subst htb
            have := (hRb.2.2.1 y hyR).mp (ht hAy)
            rw [hr1] at this
            exact hyr (Option.some.inj this).symm
          · have e1 := ss_same_edge hS h1a hcd hx1S (hcdS hA1)
            have e2 := ss_same_edge hS h2a hcd hx2S (hcdS hA2)
            have e := e1.trans e2.symm
            rcases Sym2.eq_iff.mp e with ⟨-, h⟩ | ⟨-, h⟩
            · exact hw12 h
            · exact h1a.ne h.symm
        refine ⟨b₁, fun c d hcd hK => ?_⟩
        obtain ⟨x, hxX, hxR⟩ := hmeet c d hcd hK
        obtain ⟨f, hfF, hfx⟩ := hxX.2
        have hfP : f ∈ P := by
          have : f ∈ ({z | z ∈ P} : Set V) := hFP ▸ hfF
          exact this
        by_cases hxr : x = r₁
        · subst hxr
          exact sym2_has (app_same_edge hRapp hcd hb hxR (head_mem hr1))
        · rcases hothers f hfP x ⟨c, d, hcd, hxR⟩ hxr hfx with ⟨-, ⟨u, hb1u, hh⟩⟩ | ⟨-, hxR'⟩
          · exact sym2_has (app_same_edge hRapp hcd hb1u hxR (head_mem hh))
          · exact sym2_has (app_same_edge hRapp hcd hb hxR hxR')
      · exact (twoSides p₁ hp1F p₂ hp2F hpa hpb).elim
      · subst heq
        refine (twoSides p₁ hp1F p₁ hp1F (fun x hx hxr => hp x (Or.inl hx) hxr ?_)
          (fun x hx hxr => hp x (Or.inr hx) ?_ hxr)).elim
        · intro e; subst e
          exact appN_not_on hRapp hb hr1 hx hxr (last_mem hr2)
        · intro e; subst e
          have := appN_not_on hRapp hb.symm hr2' hx hxr
          apply this
          rw [(hRc b₁ b₂ hb).2]
          exact List.mem_reverse.mpr (head_mem hr1)
      · exact (twoSides p₁ hp1F p₂ hp2F hpa hpb).elim

end S58l

theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (S : W → W → Set V) (N : W → Set V) (hmax : IsMaximalSS J G S N)
    (hnoE : ¬ EnlargementAppearsNondeg J G)
    (hK4 : IsK4Graph J → IsNondegenerateSS J G S N)
    (happ : ∀ R, IsChoiceOfRungs J G S N R → IsAppearance J G R ∧ (IsK4Graph J → ¬ IsDegenerateApp J R))
    (F : Set V) (hFc : IsConnectedSet G F) (hFd : ∀ f ∈ F, f ∉ ssVerts J S)
    (hsat : ∀ f ∈ F, ∀ R, IsChoiceOfRungs J G S N R → ¬ Saturates J (appS R) (appN J R) {x | G.Adj f x})
    (hmin : ∀ F' ⊆ F, F' ≠ F → IsConnectedSet G F' → IsLocal J S N (attachments G F' (ssVerts J S)))
    (hX : ¬ IsLocal J S N (attachments G F (ssVerts J S)))
    (h2 : ¬ ∃ v, ∀ x ∈ attachments G F (ssVerts J S), ∃ u, J.Adj u v ∧ x ∈ S u v) :
    ∃ a b c d, J.Adj a b ∧ J.Adj c d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
      (∃ x ∈ attachments G F (ssVerts J S), x ∈ S a b) ∧ (∃ x ∈ attachments G F (ssVerts J S), x ∈ S c d) :=
  S58l.claim3 G hG J hJ S N hmax hnoE hK4 happ F hFc hFd hsat hmin hX h2
