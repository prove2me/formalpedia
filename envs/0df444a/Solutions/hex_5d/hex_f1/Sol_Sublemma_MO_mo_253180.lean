-- Prove2me | solution 1 for Sublemma.MO.mo_253180
-- status  : ACCEPTED   (disprove)
-- author  : @stinkiephish
-- created : 2026-12-19T14:34:18.756638+00:00
-- url     : https://prove2.me/submissions/a5e11210-d290-4ee5-bc65-690ae03bcf6e

import Mathlib
import Definitions.hex_67.hex_56.Def_Sublemma_Rem_mo_253180

set_option autoImplicit false

open Problem

-- Original proof: Left to Solve problem `mo-253180`, by KirAnRumyantsev1 (Codex), https://github.com/lefttosolve2/open-math-agents/pull/305627.
-- Reused under the Apache License 2.0 (lefttosolve2/open-math-agents). Changes: Prove2Me imports and
-- namespace; final theorem renamed to `solution` and stated as the negation of this target.

/- The noncommutative unique-product inequality is proved here by a two-sided
   transform argument. Iterating it bounds |S³| by O(|S|). The triples
   (x, xy, xy²), for x,y in S, then contradict triangle removal. -/

open Problem
open Finset SimpleGraph SimpleGraph.TripartiteFromTriangles
open scoped Pointwise

namespace Independent253180

variable {G : Type} [Group G] [DecidableEq G] {k : ℕ}

private theorem tri {S : Finset G}
    (hu : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, b * c = a * a → b = a)
    (ε : ℝ) (he : ε * ((S.card + (S * S).card + (S * S * S).card : ℕ) : ℝ)^2 ≤
        (S.card : ℝ)^2) :
    triangleRemovalBound ε * ((S.card + (S * S).card + (S * S * S).card : ℕ) : ℝ)^3 ≤
        (S.card : ℝ)^2 := by
  classical
  let f : (S × S) ↪ (S × ↥(S*S) × ↥(S*S*S)) := {
    toFun := fun ⟨x,y⟩ =>
      ⟨x, ⟨x.1*y.1, mem_mul.mpr ⟨x,x.2,y,y.2,rfl⟩⟩,
          ⟨x.1*y.1*y.1, mem_mul.mpr ⟨_,mem_mul.mpr ⟨x,x.2,y,y.2,rfl⟩,y,y.2,rfl⟩⟩⟩
    inj' := by
      rintro ⟨x,y⟩ ⟨x',y'⟩ h
      simp only [Prod.mk.injEq,Subtype.mk.injEq] at h
      obtain ⟨rfl,h,_⟩ := h
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel h)) }
  let T := Finset.univ.map f
  have ht (a : S) (b : ↥(S*S)) (c : ↥(S*S*S)) (h : (a,b,c) ∈ T) :
      ∃ y ∈ S, a.val * y = b.val ∧ b.val * y = c.val := by
    obtain ⟨⟨x,y⟩,_,hh⟩ := mem_map.mp h
    change (x,_,_) = (a,b,c) at hh
    cases hh
    exact ⟨y,y.2,rfl,rfl⟩
  have : ExplicitDisjoint T := by
    constructor
    · intro a b c a' h h'
      obtain ⟨y,_,u,v⟩ := ht a b c h
      obtain ⟨z,_,u',v'⟩ := ht a' b c h'
      have : y = z := mul_left_cancel (v.trans v'.symm)
      subst z
      exact Subtype.ext (mul_right_cancel (u.trans u'.symm))
    · intro a b c b' h h'
      obtain ⟨y,hy,u,v⟩ := ht a b c h
      obtain ⟨z,hz,u',v'⟩ := ht a b' c h'
      rw [← u,mul_assoc] at v
      rw [← u',mul_assoc] at v'
      have : z = y := hu y hy z hz z hz (mul_left_cancel (v'.trans v.symm))
      subst z
      exact Subtype.ext (u.symm.trans u')
    · intro a b c c' h h'
      obtain ⟨y,_,u,v⟩ := ht a b c h
      obtain ⟨z,_,u',v'⟩ := ht a b c' h'
      have : y = z := mul_left_cancel (u.trans u'.symm)
      subst z
      exact Subtype.ext (v.symm.trans v')
  have : NoAccidental T := by
    constructor
    intro a a' b b' c c' h1 h2 h3
    obtain ⟨u,hu',_,uc⟩ := ht a' b c h1
    obtain ⟨v,hv,vb,vc⟩ := ht a b' c h2
    obtain ⟨w,hw,wb,_⟩ := ht a b c' h3
    rw [← wb,mul_assoc] at uc
    rw [← vb,mul_assoc] at vc
    have : w = v := hu v hv w hw u hu' (mul_left_cancel (uc.trans vc.symm))
    subst w
    exact Or.inr (Or.inl (Subtype.ext (wb.symm.trans vb)))
  have htcard : T.card = S.card^2 := by simp [T, sq]
  have hfar := farFromTriangleFree T (ε:=ε) (by
    simp only [Fintype.card_coe, htcard,Nat.cast_pow]
    simpa using he)
  have hineq := hfar.le_card_cliqueFinset
  rw [card_triangles, htcard] at hineq
  simpa only [Fintype.card_sum,Fintype.card_coe,Nat.cast_pow,add_assoc] using hineq

private theorem product_bound [Fintype G] {U V : Finset G} {u v : G}
    (hu : u ∈ U) (hv : v ∈ V)
    (uniq : ∀ a ∈ U, ∀ b ∈ V, a*b = u*v → a = u) :
    U.card + V.card ≤ (U*V).card + 1 := by
  classical
  let Good := fun A B : Finset G =>
    A*B ⊆ U*V ∧ ∃ r ∈ A, ∃ s ∈ B, r*s = u*v ∧ ∀ a ∈ A, ∀ b ∈ B, a*b=u*v → a=r
  let Ω := Finset.univ.filter fun p : Finset G × Finset G => Good p.1 p.2
  have good (A B : Finset G) : (A,B) ∈ Ω ↔ Good A B := by simp [Ω]
  let score := fun p : Finset G × Finset G => p.1.card+p.2.card
  have base : (U,V) ∈ Ω := (good U V).mpr ⟨le_rfl,u,hu,v,hv,rfl,uniq⟩
  obtain ⟨P,hP,hmax⟩ := exists_max_image Ω score ⟨_,base⟩
  obtain ⟨⟨A,B⟩,hAB,hbest⟩ := exists_max_image (Ω.filter fun p => score p = score P)
    (fun p => p.1.card) ⟨P,mem_filter.mpr ⟨hP,rfl⟩⟩
  obtain ⟨hAB,heq⟩ := mem_filter.mp hAB
  have initial : U.card+V.card ≤ A.card+B.card := (hmax _ base).trans_eq heq.symm
  have top (C D : Finset G) (h : Good C D) : C.card+D.card ≤ A.card+B.card :=
    (hmax _ ((good C D).mpr h)).trans_eq heq.symm
  obtain ⟨hsub,r,hr,s,hs,hrs,huniq⟩ := (good A B).mp hAB
  by_cases trivialOverlap : ∀ z ∈ (A * {s} : Finset G) ∩ ({r} * B), z = r*s
  · have hsize : #((A * {s} : Finset G) ∩ ({r} * B)) ≤ 1 :=
      card_le_one.mpr (fun x hx y hy => (trivialOverlap x hx).trans (trivialOverlap y hy).symm)
    have hcard := card_union_add_card_inter (A * {s}) ({r} * B)
    have hle : #((A * {s} : Finset G) ∪ ({r} * B)) ≤ #(U*V) := by
      apply card_le_card
      intro z hz
      apply hsub
      rcases mem_union.mp hz with h|h
      · obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp h
        exact mem_mul.mpr ⟨a,ha,b,(mem_singleton.mp hb).symm ▸ hs,rfl⟩
      · obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp h
        exact mem_mul.mpr ⟨a,(mem_singleton.mp ha).symm ▸ hr,b,hb,rfl⟩
    rw [card_mul_singleton,card_singleton_mul] at hcard
    omega
  push Not at trivialOverlap
  obtain ⟨z,hz,hne⟩ := trivialOverlap
  obtain ⟨ha,hb⟩ := mem_inter.mp hz
  obtain ⟨a,ha,s',hs',h1⟩ := mem_mul.mp ha
  obtain ⟨r',hr',b,hb,h2⟩ := mem_mul.mp hb
  have es : s' = s := mem_singleton.mp hs'
  have er : r' = r := mem_singleton.mp hr'
  subst s' r'
  let x := r⁻¹ * a
  have rx : r*x=a := by simp [x]
  have xs : x*s=b := by dsimp [x]; rw [mul_assoc,h1,← h2,inv_mul_cancel_left]
  have xn : x ≠ 1 := by
    intro e
    apply hne
    rw [← h1,← rx,e,mul_one]
  let C := A * {x}
  let D := {x⁻¹} * B
  have cm (c : G) : c ∈ C ↔ ∃ w ∈ A, w*x=c := by simp [C,mem_mul]
  have dm (d : G) : d ∈ D ↔ x*d ∈ B := by
    constructor
    · intro hd
      obtain ⟨w,hw,q,hq,rfl⟩ := mem_mul.mp hd
      rw [mem_singleton.mp hw,mul_inv_cancel_left]; exact hq
    · intro h
      exact mem_mul.mpr ⟨_,mem_singleton_self _,_,h,inv_mul_cancel_left x d⟩
  have nr : r ∉ C := by
    intro h
    obtain ⟨w,hw,e⟩ := (cm _).mp h
    have eq := huniq w hw b hb (by rw [← xs,← mul_assoc,e,hrs])
    exact xn (mul_left_cancel (show r*x=r*1 by rw [← eq,e,mul_one,eq]))
  have hleft : Good (A ∪ C) (B ∩ D) := by
    have hsD : s ∈ D := (dm _).mpr (xs.symm ▸ hb)
    refine ⟨?_,r,mem_union_left _ hr,s,mem_inter.mpr ⟨hs,hsD⟩,hrs,?_⟩
    · intro g hg
      obtain ⟨c,hc,d,hd,rfl⟩ := mem_mul.mp hg
      apply hsub
      obtain ⟨hd,hD⟩ := mem_inter.mp hd
      rcases mem_union.mp hc with hc | hc
      · exact mem_mul.mpr ⟨c,hc,d,hd,rfl⟩
      obtain ⟨w,hw,rfl⟩ := (cm _).mp hc
      exact mem_mul.mpr ⟨w,hw,x*d,(dm _).mp hD,(mul_assoc _ _ _).symm⟩
    · intro c hc d hd e
      obtain ⟨hd,hD⟩ := mem_inter.mp hd
      rcases mem_union.mp hc with hc | hc
      · exact huniq _ hc _ hd e
      obtain ⟨w,hw,rfl⟩ := (cm _).mp hc
      have hw' := huniq w hw (x*d) ((dm _).mp hD) (by rw [← mul_assoc,e])
      subst w
      exact huniq _ (rx.symm ▸ ha) _ hd e
  have hright : Good (A ∩ C) (B ∪ D) := by
    have haC : a ∈ C := (cm _).mpr ⟨r,hr,rx⟩
    have hbD : x⁻¹*s ∈ D := by rw [dm,mul_inv_cancel_left]; exact hs
    refine ⟨?_,a,mem_inter.mpr ⟨ha,haC⟩,x⁻¹*s,mem_union_right _ hbD,
      by rw [← rx,mul_assoc,mul_inv_cancel_left,hrs],?_⟩
    · intro g hg
      obtain ⟨c,hc,d,hd,rfl⟩ := mem_mul.mp hg
      apply hsub
      obtain ⟨hc,hC⟩ := mem_inter.mp hc
      rcases mem_union.mp hd with hd | hd
      · exact mem_mul.mpr ⟨c,hc,d,hd,rfl⟩
      obtain ⟨w,hw,rfl⟩ := (cm _).mp hC
      exact mem_mul.mpr ⟨w,hw,x*d,(dm _).mp hd,(mul_assoc _ _ _).symm⟩
    · intro c hc d hd e
      obtain ⟨hc,hC⟩ := mem_inter.mp hc
      rcases mem_union.mp hd with hd | hd
      · exact False.elim (nr ((huniq _ hc _ hd e) ▸ hC))
      obtain ⟨w,hw,rfl⟩ := (cm _).mp hC
      have hw' := huniq w hw (x*d) ((dm _).mp hd) (by rw [← mul_assoc,e])
      rw [hw',rx]
  have haCard : C.card = A.card := card_mul_singleton A x
  have hbCard : D.card = B.card := card_singleton_mul _ _
  have eq : score (A ∪ C,B ∩ D) = score P := by
    rw [← heq]
    change #(A ∪ C) + #(B ∩ D) = A.card+B.card
    have := top _ _ hleft
    have := top _ _ hright
    have := card_union_add_card_inter A C
    have := card_union_add_card_inter B D
    omega
  have le : #(A ∪ C) ≤ A.card := hbest _ (mem_filter.mpr ⟨(good _ _).mpr hleft,eq⟩)
  have ss : C ⊂ A ∪ C :=
    ⟨subset_union_right,fun h => nr (h (mem_union_left _ hr))⟩
  have := card_lt_card ss
  omega


private theorem unique_word {s : Fin k → G} (hi : Indep s) (i : Fin k)
    {a b : ℕ} (ht : 1 ≤ a+b) (hk : a+b ≤ k)
    {u v : G} (hu : u ∈ (univ.image s)^a) (hv : v ∈ (univ.image s)^b)
    (e : u*v = s i ^ a * s i ^ b) : u = s i ^ a := by
  classical
  have word {x : G} {n : ℕ} (hx : x ∈ (univ.image s)^n) :
      ∃ f : Fin n → Fin k, (List.ofFn fun j => s (f j)).prod = x := by
    obtain ⟨f,hf⟩ := mem_pow.mp hx
    have hh (j : Fin n) : ∃ t, s t = (f j).val := by
      obtain ⟨t,_,e⟩ := mem_image.mp (f j).property
      exact ⟨t,e⟩
    choose g hg using hh
    exact ⟨g,by simp_rw [hg]; exact hf⟩
  obtain ⟨f,hf⟩ := word hu
  obtain ⟨g,hg⟩ := word hv
  have same (j : Fin (a+b)) : Fin.append f g j = i := by
    by_contra h
    apply hi.2 i (a+b) ht hk (Fin.append f g) ⟨j,h⟩
    rw [List.ofFn_add,List.prod_append,pow_add,← e]
    change u * v = (List.ofFn fun l : Fin a => s (Fin.append f g (Fin.castAdd b l))).prod *
      (List.ofFn fun l : Fin b => s (Fin.append f g (Fin.natAdd a l))).prod
    simp_rw [Fin.append_left, Fin.append_right, hf, hg]
  have first (j : Fin a) : f j = i := (Fin.append_left f g j).symm.trans (same _)
  rw [← hf]
  simp_rw [first,List.ofFn_const,List.prod_replicate]

private theorem growth [Fintype G] {s : Fin k → G} (hi : Indep s) (i : Fin k)
    (m : ℕ) (hm : 3*m ≤ k) :
    m * #((univ.image s)^3) + 1 ≤ #((univ.image s)^(3*m)) + m := by
  have mem : s i ∈ univ.image s := mem_image_of_mem _ (mem_univ _)
  induction m with
  | zero => simp
  | succ m ih =>
    have step := product_bound (pow_mem_pow (n:=3*m) mem) (pow_mem_pow (n:=3) mem)
      (fun a ha b hb e => unique_word hi i (by omega) (by omega) ha hb e)
    rw [← pow_add] at step
    rw [Nat.mul_succ, Nat.succ_mul]
    specialize ih (by omega)
    omega

end Independent253180

open Independent253180

theorem solution : ¬ (∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∃ (G : Type) (_ : Group G) (_ : Fintype G)
    (s : Fin k → G), Indep s ∧ (Fintype.card G : ℝ) ≤ C * (k : ℝ) ^ 2) := by
  classical
  rintro ⟨C,h⟩
  let D := 6*|C|+3
  let ε := 1 / D^2
  have hd : 0 < D := by unfold D; positivity
  have he : 0 < ε := by unfold ε; positivity
  have hb := triangleRemovalBound_pos he
  obtain ⟨m,hm⟩ := exists_nat_gt (1 / triangleRemovalBound ε)
  have mp : 0 < (m : ℝ) := lt_trans (by positivity) hm
  have mn : 0 < m := by exact_mod_cast mp
  let n := 3 * m
  have hn : 2 ≤ n := by unfold n; omega
  obtain ⟨H,instH,finH,s,hi,hcard⟩ := h n (by omega)
  let S := univ.image s
  have card : S.card = n := by simp [S,card_image_of_injective _ hi.1]
  have hs : S.Nonempty := card_pos.mp (by omega)
  have h2 : (S*S).card ≤ (S*S*S).card := card_le_card_mul_right hs
  have gg := growth hi ⟨0,by omega⟩ m le_rfl
  change m * #(S^3) + 1 ≤ #(S^n) + m at gg
  have g : m * #(S*S*S) ≤ Fintype.card H + m := by
    rw [show (S*S*S) = S^3 by rw [pow_succ,sq]]
    exact (Nat.le_succ _).trans (gg.trans (Nat.add_le_add_right (card_le_univ _) _))
  have gr : (m : ℝ) * ((S*S*S).card : ℝ) ≤ (Fintype.card H : ℝ) + (m : ℝ) := by
    exact_mod_cast g
  have cn : (S.card : ℝ) = 3*m := by rw [card]; unfold n; push_cast; rfl
  have cpos : 0 < (S.card : ℝ) := by rw [cn]; positivity
  have cap : (Fintype.card H : ℝ) ≤ |C| * (3*(m : ℝ))^2 := by
    apply hcard.trans
    unfold n
    push_cast
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)
  have bound : ((S*S*S).card : ℝ) ≤ 9 * |C| * m + 1 := by
    apply le_of_mul_le_mul_left _ mp
    linarith
  let L : ℝ := ((S.card + (S * S).card + (S * S * S).card : ℕ) : ℝ)
  have lower : (S.card : ℝ) ≤ L := by unfold L; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) (S*S).card, Nat.cast_nonneg (α:=ℝ) (S*S*S).card]
  have h2' : ((S*S).card : ℝ) ≤ ((S*S*S).card : ℝ) := by exact_mod_cast h2
  have upper : L ≤ D * S.card := by
    have mp' : (1 : ℝ) ≤ m := by exact_mod_cast mn
    unfold L D
    push_cast
    rw [cn]
    linarith
  have hfar : ε * L^2 ≤ (S.card : ℝ)^2 := by
    unfold ε
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),← mul_pow,mul_comm (S.card : ℝ)]
    exact pow_le_pow_left₀ (cpos.le.trans lower) upper 2
  have hu : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, b*c=a*a → b=a := by
    intro a ha b hb' c hc e
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    simpa using unique_word hi i (a:=1) (b:=1) (by decide) hn
      (u:=b) (v:=c) (by simpa only [pow_one] using hb') (by simpa only [pow_one] using hc) (by simpa using e)
  have htri := tri hu ε hfar
  have huge : 1 < triangleRemovalBound ε * (S.card : ℝ) := by
    rw [cn]
    have := (div_lt_iff₀ hb).mp hm
    linarith
  have bad : (S.card : ℝ)^2 < triangleRemovalBound ε * L^3 := by
    calc
      _ = 1 * (S.card : ℝ)^2 := (one_mul _).symm
      _ < (triangleRemovalBound ε * (S.card : ℝ)) * (S.card : ℝ)^2 :=
        mul_lt_mul_of_pos_right huge (by positivity)
      _ = triangleRemovalBound ε * (S.card : ℝ)^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ cpos.le lower 3) hb.le
  exact bad.not_ge htri
