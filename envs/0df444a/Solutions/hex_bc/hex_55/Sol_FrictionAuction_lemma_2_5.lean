-- Prove2me | solution 1 for FrictionAuction.lemma_2_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:08:07.462023+00:00
-- url     : https://prove2.me/submissions/d3806019-63d1-40af-85ef-7d56ae2c5656

import Theorems.hex_85.hex_07.Thm_DiscreteConvex_MConvexSetsB_submodular_base_polyhedron_minkowski_sum
import Theorems.hex_8f.hex_d7.Thm_DiscreteConvex_MConvexSets_mconvex_set_iff_base_polyhedron
import Theorems.hex_df.hex_80.Thm_DiscreteConvex_MConvexFunctions_mnat_convex_iff_exchange_axiom
import Definitions.hex_62.hex_3a.Def_FrictionAuction_Market
open FrictionAuction Finset DiscreteConvex.MConvexFunctions
open DiscreteConvex.EconomicEquilibrium

private noncomputable def costNeg (x : WithBot ℝ) : WithTop ℝ :=
  x.recBotCoe ⊤ (fun r => ((-r : ℝ) : WithTop ℝ))
private lemma costNeg_add (x y : WithBot ℝ) : costNeg (x+y) = costNeg x + costNeg y := by
  induction x using WithBot.recBotCoe <;> induction y using WithBot.recBotCoe <;>
    simp [costNeg, -WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithBot.coe_add, ← WithTop.coe_add,add_comm]
private lemma costNeg_anti {x y : WithBot ℝ} (h : x ≤ y) : costNeg y ≤ costNeg x := by
  induction x using WithBot.recBotCoe <;> induction y using WithBot.recBotCoe <;> simp_all [costNeg,-WithTop.LinearOrderedAddCommGroup.coe_neg]
private lemma costNeg_max (x y : WithBot ℝ) : costNeg (max x y) = min (costNeg x) (costNeg y) := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,min_eq_right (costNeg_anti h)]
  · rw [max_eq_left h,min_eq_left (costNeg_anti h)]
private lemma costNeg_sup {α : Type} (S : Finset α) (f : α → WithBot ℝ) :
    costNeg (S.sup f) = S.inf (fun j => costNeg (f j)) := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a S ha ih => simp [sup_insert,inf_insert,costNeg_max,ih]

private def pad {M : Type} [Fintype M] (x : M → ℤ) : Option M → ℤ :=
  fun j => j.elim (-(∑ k, x k)) x

private lemma liftExchange {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (i : N) (x y : M → ℤ) (hx : x ∈ FrictionAuction.box mk.s) (hy : y ∈ FrictionAuction.box mk.s)
    (j : Option M) (hj : pad y j < pad x j) :
    ∃ k : Option M, pad x k < pad y k ∧
      let x' := fun w => x w - CharVec j (some w) + CharVec k (some w)
      let y' := fun w => y w + CharVec j (some w) - CharVec k (some w)
      x' ∈ FrictionAuction.box mk.s ∧ y' ∈ FrictionAuction.box mk.s ∧
        mk.v i x + mk.v i y ≤ mk.v i x' + mk.v i y' ∧
        pad x' = (fun w => pad x w - CharVec j w + CharVec k w) ∧
        pad y' = (fun w => pad y w + CharVec j w - CharVec k w) := by
  classical
  let U := fun z => if z ∈ FrictionAuction.box mk.s then ((mk.v i z : ℝ) : WithBot ℝ) else ⊥
  let f := fun z => costNeg (U z)
  have hu : MNaturalConcave U := mk.v_mnat i
  have dom : DomZ f = UDom U := by
    ext z
    by_cases h : z ∈ FrictionAuction.box mk.s <;> simp [DomZ,UDom,f,U,h,costNeg]
  have hm : MNaturalConvex f := by
    apply (mnat_convex_iff_exchange_axiom f (dom ▸ hu.1)).mpr
    intro x hx y hy j hj
    rw [dom] at hx hy
    have H := costNeg_anti (hu.2 x hx y hy j hj)
    simp only [costNeg_max,costNeg_sup,costNeg_add] at H
    exact H
  have val (z) (hz : z ∈ FrictionAuction.box mk.s) :
      LiftedFunction f (pad z) = ((-mk.v i z : ℝ) : WithTop ℝ) := by
    simp [LiftedFunction,pad,f,U,hz,costNeg,Option.elim]
  obtain ⟨k,hk,H⟩ := hm (pad x) (by simp [DomZ,val x hx]) (pad y) (by simp [DomZ,val y hy])
    j (by simpa [SuppPos] using hj)
  refine ⟨k,(mem_filter.mp hk).2,?_⟩
  let X := fun w => pad x w - CharVec j w + CharVec k w
  let Y := fun w => pad y w + CharVec j w - CharVec k w
  change LiftedFunction f X + LiftedFunction f Y ≤ _ at H
  rw [val x hx,val y hy,← WithTop.coe_add] at H
  have finX : LiftedFunction f X ≠ ⊤ := fun eq => by simp [eq] at H
  have finY : LiftedFunction f Y ≠ ⊤ := fun eq => by simp [eq] at H
  have unpack (Z : Option M → ℤ) (hz : LiftedFunction f Z ≠ ⊤) :
      (fun w => Z (some w)) ∈ FrictionAuction.box mk.s ∧ pad (fun w => Z (some w)) = Z := by
    unfold LiftedFunction at hz
    split at hz
    · rename_i eq
      constructor
      · by_contra h
        simp [f,U,h,costNeg] at hz
      · ext w
        cases w <;> simp [pad,Option.elim,eq]
    · contradiction
  obtain ⟨hX,hpX⟩ := unpack X finX
  obtain ⟨hY,hpY⟩ := unpack Y finY
  refine ⟨hX,hY,?_,hpX,hpY⟩
  rw [← hpX,← hpY,val _ hX,val _ hY,← WithTop.coe_add,WithTop.coe_le_coe] at H
  change -(mk.v i _) + -(mk.v i _) ≤ -(mk.v i x) + -(mk.v i y) at H
  change mk.v i x + mk.v i y ≤ mk.v i (fun w => X (some w)) + mk.v i (fun w => Y (some w))
  linarith

private lemma sumChar {M : Type} [Fintype M] [DecidableEq M] (q : M → ℝ) (j : Option M) :
    (∑ w, q w * (CharVec j (some w) : ℝ)) = j.elim 0 q := by
  cases j with
  | none => simp [CharVec,Option.elim]
  | some u => simp [CharVec,Option.elim,ite_mul,mul_ite]

private lemma demandExchange {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (i : N) (p r : M → ℝ) (hp : 0 ≤ p) (hle : p ≤ r) (x y : M → ℤ)
    (hx : x ∈ demand mk i p) (hy : y ∈ demand mk i r)
    (j : Option M) (hj : pad y j < pad x j) (heq : j.elim 0 p = j.elim 0 r) :
    ∃ k : Option M, pad x k < pad y k ∧ ∃ x' ∈ demand mk i p, ∃ y' ∈ demand mk i r,
        pad x' = (fun w => pad x w - CharVec j w + CharVec k w) ∧
        pad y' = (fun w => pad y w + CharVec j w - CharVec k w) := by
  obtain ⟨k,hk,hx',hy',hv,hX,hY⟩ := liftExchange mk i x y hx.1 hy.1 j hj
  let x' := fun w => x w - CharVec j (some w) + CharVec k (some w)
  let y' := fun w => y w + CharVec j (some w) - CharVec k (some w)
  have he (v : Option M) : v.elim 0 (fun w => mk.q i w (p w)) ≤ v.elim 0 (fun w => mk.q i w (r w)) := by
    cases v with
    | none => exact le_rfl
    | some k => exact (mk.q_strictMono i k).monotoneOn (hp k) ((hp k).trans (hle k)) (hle k)
  have hjq : j.elim 0 (fun w => mk.q i w (p w)) = j.elim 0 (fun w => mk.q i w (r w)) := by
    cases j with
    | none => rfl
    | some j => exact congrArg (mk.q i j) heq
  have H : utility mk i x p + utility mk i y r ≤ utility mk i x' p + utility mk i y' r := by
    unfold utility
    dsimp only [x',y']
    simp only [Int.cast_add,Int.cast_sub,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,sumChar]
    linarith [he k]
  have h1 := hx.2 x' hx'
  have h2 := hy.2 y' hy'
  refine ⟨k,hk,x',⟨hx',fun z hz => (hx.2 z hz).trans (by linarith)⟩,
    y',⟨hy',fun z hz => (hy.2 z hz).trans (by linarith)⟩,hX,hY⟩

open FrictionAuction Finset
private lemma req_spec {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (i : N) (S : Finset M) :
    (∃ x ∈ demand mk i p, req mk i S p = setSum x S) ∧
      ∀ x ∈ demand mk i p, req mk i S p ≤ setSum x S := by
  classical
  have hb (x : M → ℤ) : x ∈ boxFin mk.s ↔ x ∈ box mk.s := by simp [boxFin,FrictionAuction.box,Fintype.mem_piFinset]
  have h0 : (boxFin mk.s).Nonempty := ⟨0,(hb _).2 fun j => ⟨le_rfl,mk.s_nonneg j⟩⟩
  obtain ⟨x,hx,hm⟩ := (boxFin mk.s).exists_max_image (fun x => utility mk i x p) h0
  have hx' : x ∈ demand mk i p := ⟨(hb _).1 hx, fun y hy => hm y ((hb _).2 hy)⟩
  let F := (boxFin mk.s).filter (fun x => x ∈ demand mk i p)
  have hF (y) : y ∈ F ↔ y ∈ demand mk i p := by
    simp only [F,mem_filter,hb,and_iff_right_iff_imp]
    exact fun h => h.1
  have hn : F.Nonempty := ⟨x,(hF _).2 hx'⟩
  have he : req mk i S p = F.inf' hn (fun y => setSum y S) := dif_pos hn
  rw [he]
  obtain ⟨y,hy,hy'⟩ := F.exists_mem_eq_inf' hn (fun y => setSum y S)
  exact ⟨⟨y,(hF _).1 hy,hy'⟩,fun z hz => F.inf'_le _ ((hF _).2 hz)⟩

private lemma rankSpec {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (i : N) (S : Finset M) :
    (∃ x ∈ demand mk i p, rankMax mk i S p = setSum x S) ∧
      ∀ x ∈ demand mk i p, setSum x S ≤ rankMax mk i S p := by
  classical
  let F := (boxFin mk.s).filter (fun x => x ∈ demand mk i p)
  have hb (x : M → ℤ) : x ∈ boxFin mk.s ↔ x ∈ FrictionAuction.box mk.s := by
    simp [boxFin,FrictionAuction.box,Fintype.mem_piFinset]
  have memF (x) : x ∈ F ↔ x ∈ demand mk i p := by
    simp only [F,mem_filter,hb,and_iff_right_iff_imp]
    exact fun h => h.1
  have extend (x) (hx : x ∈ demand mk i p) : ∃ y ∈ maxDemand mk i p, x ≤ y := by
    obtain ⟨y,hxy,hm⟩ := F.exists_le_maximal ((memF _).2 hx)
    exact ⟨y,⟨(memF _).1 hm.1,fun z hz h => le_antisymm (hm.2 ((memF _).2 hz) h) h⟩,hxy⟩
  let G := (boxFin mk.s).filter (fun x => x ∈ maxDemand mk i p)
  have memG (x) : x ∈ G ↔ x ∈ maxDemand mk i p := by
    simp only [G,mem_filter,hb,and_iff_right_iff_imp]
    exact fun h => h.1.1
  obtain ⟨x,hx,_⟩ := (req_spec mk p i S).1
  obtain ⟨y,hy,_⟩ := extend x hx
  have hn : G.Nonempty := ⟨y,(memG _).2 hy⟩
  have he : rankMax mk i S p = G.sup' hn (fun y => setSum y S) := dif_pos hn
  rw [he]
  obtain ⟨z,hz,hit⟩ := G.exists_mem_eq_sup' hn (fun y => setSum y S)
  refine ⟨⟨z,((memG _).1 hz).1,hit⟩,fun v hv => ?_⟩
  obtain ⟨w,hw,hle⟩ := extend v hv
  exact (sum_le_sum (fun j (_ : j ∈ S) => hle j)).trans (G.le_sup' _ ((memG _).2 hw))

open scoped Pointwise
open DiscreteConvex.MConvexSetsB (ExchangeAxiomB)

private lemma sumExc {V N : Type} [Fintype V] [DecidableEq V] [Fintype N]
    (F : N → Set (V → ℤ)) (he : ∀ i, ExchangeAxiomB (F i)) (hn : ∀ i, (F i).Nonempty) :
    ExchangeAxiomB (∑ i, F i) ∧ (∑ i, F i).Nonempty := by
  classical
  have hz : DiscreteConvex.MConvexSetsB.SubmodularSetFunction (fun _ : Finset V => (0 : WithTop ℝ)) :=
    ⟨rfl,WithTop.zero_ne_top,fun _ _ => le_rfl⟩
  suffices ∀ S : Finset N, ExchangeAxiomB (∑ i ∈ S, F i) ∧ (∑ i ∈ S, F i).Nonempty from this univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    change ExchangeAxiomB ({0} : Set (V → ℤ)) ∧ _
    refine ⟨?_,Set.singleton_nonempty _⟩
    rintro _ rfl _ rfl u hu
    simp [DiscreteConvex.MConvexSetsB.SuppPos] at hu
  | insert i S hi ih =>
    rw [sum_insert hi]
    have h := (DiscreteConvex.MConvexSetsB.submodular_base_polyhedron_minkowski_sum _ _ hz hz
      (F i) _ (he i) ih.1 (hn i) ih.2).2.2
    exact ⟨h.1,h.2.1⟩

private lemma subSum {V N : Type} [Fintype N] (S : Finset V) (x : N → V → ℤ) :
    setSum (∑ i, x i) S = ∑ i, setSum (x i) S := by
  simp only [setSum,Finset.sum_apply]
  rw [Finset.sum_comm]

private lemma padZero {M : Type} [Fintype M] (x : M → ℤ) : setSum (pad x) univ = 0 := by
  simp [setSum,Fintype.sum_option,pad,Option.elim]

private lemma padPart {M : Type} [Fintype M] [DecidableEq M] (x : M → ℤ) (S : Finset (Option M))
    (hn : none ∉ S) : setSum (pad x) S = setSum x S.eraseNone := by
  have he := S.map_some_eraseNone
  rw [erase_eq_of_notMem hn] at he
  unfold setSum
  conv_lhs => rw [← he]
  rw [sum_map]; rfl

theorem solution {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (hp : ∀ j, 0 ≤ p j) :
    IsEquilibriumPrice mk p ↔
      (∀ X : Finset M, overDemand mk X p ≤ 0) ∧ (∀ X : Finset M, 0 ≤ underDemand mk X p) := by
  classical
  constructor
  · rintro ⟨_,x,hx,hclear⟩
    constructor <;> intro S
    · exact sub_nonpos.mpr (by rw [← hclear,subSum]; exact sum_le_sum fun i _ => (req_spec mk p i S).2 _ (hx i))
    · exact sub_nonneg.mpr (by rw [← hclear,subSum]; exact sum_le_sum fun i _ => (rankSpec mk p i S).2 _ (hx i))
  rintro ⟨hover,hunder⟩
  let F := fun i => pad '' demand mk i p
  have he i : ExchangeAxiomB (F i) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ j hj
    obtain ⟨k,hk,x',hx',y',hy',hh,hh'⟩ := demandExchange mk i p p hp le_rfl x y hx hy j
      hj rfl
    exact ⟨k,hk,⟨x',hx',hh⟩,⟨y',hy',hh'⟩⟩
  have hn i : (F i).Nonempty := by
    obtain ⟨x,hx,_⟩ := (req_spec mk p i ∅).1
    exact ⟨_,x,hx,rfl⟩
  obtain ⟨hex,hne⟩ := sumExc F he hn
  obtain ⟨ρ,_,_,hbase⟩ := (DiscreteConvex.MConvexSets.mconvex_set_iff_base_polyhedron _ hne).mp hex
  have witness (S : Finset (Option M)) : ∃ z ∈ ∑ i, F i, setSum (pad mk.s) S ≤ setSum z S := by
    by_cases h : none ∈ S
    · let C := univ \ S
      have hC : none ∉ C := fun hc => (mem_sdiff.mp hc).2 h
      choose x hx hit using fun i => (req_spec mk p i C.eraseNone).1
      refine ⟨∑ i, pad (x i),(Set.mem_fintype_sum ..).2 ⟨_,fun i => ⟨x i,hx i,rfl⟩,rfl⟩,?_⟩
      have comp (v : M → ℤ) : setSum (pad v) S = -setSum v C.eraseNone := by
        have hh : setSum (pad v) C + setSum (pad v) S = setSum (pad v) univ := sum_sdiff (subset_univ _)
        rw [padZero,padPart _ _ hC] at hh
        omega
      rw [subSum,comp]
      simp_rw [comp,← hit,sum_neg_distrib]
      exact neg_le_neg (sub_nonpos.mp (hover _))
    · choose x hx hit using fun i => (rankSpec mk p i S.eraseNone).1
      refine ⟨∑ i, pad (x i),(Set.mem_fintype_sum ..).2 ⟨_,fun i => ⟨x i,hx i,rfl⟩,rfl⟩,?_⟩
      rw [subSum]
      simp_rw [padPart _ _ h,← hit]
      exact sub_nonneg.mp (hunder _)
  have member : pad mk.s ∈ ∑ i, F i := by
    rw [hbase]
    constructor
    · intro S
      obtain ⟨z,hz,hcomp⟩ := witness S
      rw [hbase] at hz
      apply le_trans _ (hz.1 S)
      apply WithTop.coe_le_coe.mpr
      change (∑ v ∈ S, (pad mk.s v : ℝ)) ≤ ∑ v ∈ S, (z v : ℝ)
      unfold setSum at hcomp
      exact_mod_cast hcomp
    · obtain ⟨z,hz⟩ := hne
      obtain ⟨g,hg,rfl⟩ := (Set.mem_fintype_sum ..).1 hz
      rw [hbase] at hz
      have hzero : setSum (∑ i, g i) univ = 0 := by
        rw [subSum]
        apply sum_eq_zero
        intro i _
        obtain ⟨x,_,hh⟩ := hg i
        rw [← hh,padZero]
      have heq : setSum (pad mk.s) univ = setSum (∑ i, g i) univ := by rw [padZero,hzero]
      apply Eq.trans _ hz.2
      apply congrArg (fun a : ℝ => (a : WithTop ℝ))
      change (∑ v, (pad mk.s v : ℝ)) = ∑ v, ((∑ i, g i) v : ℝ)
      unfold setSum at heq
      exact_mod_cast heq
  obtain ⟨g,hg,H⟩ := (Set.mem_fintype_sum ..).1 member
  choose x hx Hx using hg
  refine ⟨hp,x,hx,?_⟩
  ext j
  have hh := congrFun H (some j)
  simpa [Finset.sum_apply,← Hx,pad,Option.elim] using hh
