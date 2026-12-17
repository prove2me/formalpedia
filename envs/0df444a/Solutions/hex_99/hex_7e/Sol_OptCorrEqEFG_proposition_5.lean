-- Prove2me | solution 1 for OptCorrEqEFG.proposition_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:39:00.107623+00:00
-- url     : https://prove2.me/submissions/c682cf78-60d9-4223-86e8-67ad9d69e89e

import Theorems.hex_04.hex_e6.Thm_OptCorrEqEFG_proposition_3
import Definitions.hex_28.hex_45.Def_OptCorrEqEFG_CorrEq
import Definitions.hex_df.hex_fb.Def_OptCorrEqEFG_QBFGame
open OptCorrEqEFG OptCorrEqEFG.EFG OptCorrEqEFG.DNFQBF Classical

noncomputable section
namespace GadgetPlay
variable (Φ : DNFQBF)

private abbrev eta : Φ.Player := ⟨0,by omega⟩
private abbrev form : Φ.Player := ⟨1,by omega⟩
private abbrev obj : Φ.Player := ⟨2,by omega⟩
private theorem eta_eq : (0 : Φ.Player) = eta Φ := by apply Fin.ext; simp [eta]
private theorem form_eq : (1 : Φ.Player) = form Φ := by apply Fin.ext; simp [form,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < Φ.numUniv+3)]

private theorem rank_lt {i j : Fin Φ.n} (hi : Φ.univ i = true) (hlt : i < j) :
    Φ.univRank i < Φ.univRank j := by
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset ?_).2
  · exact ⟨i, by simp [hi,hlt], by simp⟩
  · intro k hk; simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hk ⊢
    exact ⟨hk.1,hk.2.trans hlt⟩
private theorem player_inj {i j : Fin Φ.n} (hi : Φ.univ i = true) (hj : Φ.univ j = true)
    (he : Φ.forallPlayer i hi = Φ.forallPlayer j hj) : i = j := by
  have := congrArg Fin.val he
  simp only [forallPlayer,Nat.add_right_inj] at this
  rcases lt_trichotomy i j with h|h|h
  · exact ((rank_lt Φ hi h).ne this).elim
  · exact h
  · exact ((rank_lt Φ hj h).ne this.symm).elim
private theorem ua (j : Fin Φ.n) (hj : Φ.univ j = true) :
    Φ.gameActs (Φ.forallPlayer j hj) = List.replicate j.val 2 ++ [3] := by
  have h : ∃ t : Fin Φ.n, ∃ ht : Φ.univ t = true, Φ.forallPlayer t ht = Φ.forallPlayer j hj := ⟨j,hj,rfl⟩
  obtain ⟨hh,hp⟩ := Classical.choose_spec h
  have eq := player_inj Φ hh hj hp
  have hn0 : (Φ.forallPlayer j hj).val ≠ 0 := by dsimp [forallPlayer];omega
  have hn1 : (Φ.forallPlayer j hj).val ≠ 1 := by dsimp [forallPlayer];omega
  simp only [gameActs,if_neg hn0,if_neg hn1,dif_pos h,eq]

private abbrev varOf (s : Φ.game.Prof) (i : Fin Φ.n) :=
  s (eta Φ) ⟨i.val, by simp [numInfo,game,gameActs,eta]⟩
private def valOf (s : Φ.game.Prof) (i : Fin Φ.n) : Bool := (varOf Φ s i).val = 1
private abbrev termOf (s : Φ.game.Prof) : Fin Φ.m :=
  (s (form Φ) ⟨0,by simp [numInfo,game,gameActs,form]⟩).cast (by simp [numAct,game,gameActs,form])
private theorem etaAct (s : Φ.game.Prof) (i : Fin Φ.n) :
    Φ.game.stratAct (s (eta Φ)) i.val = some (litAct (valOf Φ s i)) := by
  have hi : i.val < Φ.game.numInfo (eta Φ) := by simp [numInfo,game,gameActs,eta]
  have hb := (varOf Φ s i).isLt
  change (varOf Φ s i).val < Φ.game.numAct (eta Φ) i.val at hb
  have h2 : Φ.game.numAct (eta Φ) i.val = 2 := by simp [numAct,game,gameActs,eta,i.isLt]
  have hb2 : (varOf Φ s i).val < 2 := hb.trans_le h2.le
  change (if h : i.val < _ then some ((s (eta Φ) ⟨i.val,h⟩).val) else none) = _
  rw [dif_pos hi]
  change some (varOf Φ s i).val = _
  simp only [litAct,valOf,decide_eq_true_eq]
  split <;> congr 1 <;> omega
private theorem fAct (s : Φ.game.Prof) : Φ.game.stratAct (s (form Φ)) 0 = some (termOf Φ s).val := by
  simp [stratAct,termOf,numInfo,game,gameActs,form];rfl
private abbrev second (g : Φ.Gad) : Φ.Player := match g with
  | ⟨.compat _,_⟩ => form Φ
  | ⟨.know j _,h⟩ => Φ.forallPlayer j h.1
  | ⟨.doubt j,h⟩ => Φ.forallPlayer j h
private abbrev info (g : Φ.Gad) : ℕ := match g.val with
  | .compat _ => 0 | .know _ i => i.val | .doubt j => j.val
private theorem secSpec (g : Φ.Gad) : Φ.secKind g = NodeKind.player (second Φ g) (info Φ g) := by
  rcases g with ⟨g,h⟩; cases g <;> first | rfl | exact congrArg (fun p => NodeKind.player p 0) (form_eq Φ)
private theorem secIdx (g : Φ.Gad) : info Φ g < Φ.game.numInfo (second Φ g) := by
  rcases g with ⟨g,h⟩
  cases g with
  | compat => simp [info,second,numInfo,game,gameActs,form]
  | know j i => have := h.2; simp [info,second,numInfo,game,ua]; omega
  | doubt j => change Φ.univ j = true at h; simp [info,second,numInfo,game,ua]
private theorem secNum (g : Φ.Gad) : Φ.game.numAct (second Φ g) (info Φ g) = Φ.secActs g.val := by
  rcases g with ⟨g,h⟩
  cases g with
  | compat => simp [numAct,second,info,game,gameActs,form,secActs]
  | know j i =>
    have hj : i.val < j.val := h.2
    simp [numAct,second,info,game,ua,secActs,List.getElem?_append,hj]
  | doubt j => change Φ.univ j = true at h; simp [numAct,second,info,game,ua,secActs,List.getElem?_append]
private abbrev act (s : Φ.game.Prof) (g : Φ.Gad) : Fin (Φ.secActs g.val) :=
  (s (second Φ g) ⟨info Φ g,secIdx Φ g⟩).cast (secNum Φ g)
private theorem secondAct (s : Φ.game.Prof) (g : Φ.Gad) :
    Φ.game.stratAct (s (second Φ g)) (info Φ g) = some (act Φ s g).val := by
  simp [stratAct,act,secIdx]

private abbrev leaf (g : Φ.Gad) (b : Bool) (a : Fin (Φ.secActs g.val)) : Φ.Node :=
  .inr (.inr (.inr ⟨g,b,a⟩))
private abbrev root : Φ.Node := .inl ()
private abbrev first (g : Φ.Gad) : Φ.Node := .inr (.inl g)
private abbrev secondNode (g : Φ.Gad) (b : Bool) : Φ.Node := .inr (.inr (.inl (g,b)))

private theorem leafPath (g : Φ.Gad) (b) (a : Fin (Φ.secActs g.val)) :
    Φ.game.path (leaf Φ g b a) =
      [(root Φ,Sum.inl (1 / (Fintype.card Φ.Gad : ℚ))),
       (first Φ g,Sum.inr (litAct b)),(secondNode Φ g b,Sum.inr a.val)] := by
  classical
  let vs : Finset Φ.Node := {root Φ,first Φ g,secondNode Φ g b}
  have h : vs.card = 3 := by simp [vs]
  have bound : 3 ≤ Fintype.card Φ.Node := h ▸ Finset.card_le_univ vs
  obtain ⟨d,hd⟩ : ∃ d, Fintype.card Φ.Node = d+3 := ⟨_,(Nat.sub_add_cancel bound).symm⟩
  rw [path,hd]; change ((Φ.game.pathAux d (root Φ) ++ _) ++ _) ++ _ = _
  cases d <;> rfl
private def part {V : Type} (G : EFG V) (i : Fin G.n) (e : V × (ℚ ⊕ ℕ)) : Option (ℕ × ℕ) :=
  match G.kind e.1,e.2 with
  | .player j I,Sum.inr a => if j = i then some (I,a) else none
  | _,_ => none
private theorem req {V : Type} [Fintype V] [DecidableEq V] (G : EFG V) (s : G.Prof)
    (p : List (V × (ℚ ⊕ ℕ))) :
    (∀ i, G.StratCons (s i) (p.filterMap (part G i))) ↔
    ∀ e ∈ p, match G.kind e.1,e.2 with
       | .player j I,Sum.inr a => G.stratAct (s j) I = some a | _,_ => True := by
  constructor
  · intro h e he
    cases hk : G.kind e.1 <;> cases hl : e.2 <;> try trivial
    rename_i j I a
    exact h j (I,a) (List.mem_filterMap.mpr ⟨e,he,by simp [part,hk,hl]⟩)
  · intro h i q hq
    obtain ⟨e,he,hm⟩ := List.mem_filterMap.mp hq
    have hE := h e he
    cases hk : G.kind e.1 <;> cases hl : e.2 <;> simp only [part,hk,hl] at hm hE <;> try contradiction
    split at hm <;> try contradiction
    next eq => subst i; cases hm; exact hE

private theorem goodLeaf (s : Φ.game.Prof) (g : Φ.Gad) (b) (a : Fin (Φ.secActs g.val)) :
    Φ.game.ProfCons s (leaf Φ g b a) ↔ valOf Φ s (Φ.gadVar g.val) = b ∧ act Φ s g = a := by
  change (∀ i, Φ.game.StratCons (s i) ((Φ.game.path _).filterMap (part Φ.game i))) ↔ _
  rw [req,leafPath]
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  have k0 : Φ.game.kind (root Φ) = NodeKind.chance := rfl
  have k1 : Φ.game.kind (first Φ g) = NodeKind.player (0:Φ.Player) (Φ.gadVar g.val).val := rfl
  have k2 : Φ.game.kind (secondNode Φ g b) = NodeKind.player (second Φ g) (info Φ g) := secSpec Φ g
  simp only [k0,k1,k2,true_and,eta_eq,etaAct,secondAct,Option.some.injEq,Fin.ext_iff]
  cases valOf Φ s (Φ.gadVar g.val) <;> cases b <;> simp [litAct]

private theorem leaves_sum (F : Φ.Node → ℝ) : ∑ v ∈ Φ.game.leaves, F v =
    ∑ g : Φ.Gad, ∑ b : Bool, ∑ a : Fin (Φ.secActs g.val), F (leaf Φ g b a) := by
  classical
  simp only [leaves,Finset.sum_filter]
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [IsLeaf,game,Fintype.sum_sigma,Fintype.sum_prod_type,leaf,secSpec]
private theorem chance_leaf (g : Φ.Gad) (b) (a : Fin (Φ.secActs g.val)) :
    Φ.game.chanceProb (leaf Φ g b a) = (Fintype.card Φ.Gad : ℝ)⁻¹ := by
  unfold chanceProb; rw [leafPath]; simp [game]
private def entry (s : Φ.game.Prof) (g : Φ.Gad) (i : Φ.Player) : ℝ :=
  Φ.leafPay g (valOf Φ s (Φ.gadVar g.val)) (act Φ s g).val i
private theorem purePay (s : Φ.game.Prof) (i : Φ.Player) :
    Φ.game.expPay (Φ.game.dirac s) i =
    (Fintype.card Φ.Gad : ℝ)⁻¹ * ∑ g, entry Φ s g i := by
  classical
  unfold expPay
  rw [Finset.sum_eq_single s]
  · rw [leaves_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro g _
    rw [Finset.sum_eq_single (valOf Φ s (Φ.gadVar g.val)),Finset.sum_eq_single (act Φ s g)]
    · rw [chance_leaf]
      have con := (goodLeaf Φ s g _ _).2 ⟨rfl,rfl⟩
      rw [ind,if_pos con]
      have ds : Φ.game.dirac s s = 1 := if_pos rfl
      rw [ds,one_mul,mul_one]
      rfl
    · intro a _ ha;simp [ind,goodLeaf,Ne.symm ha]
    · simp
    · intro b _ hb;simp [ind,goodLeaf,Ne.symm hb]
    · simp
  · intro u _ hu;simp [dirac,hu]
  · simp
private abbrev dg (j : Fin Φ.n) (hj : Φ.univ j = true) : Φ.Gad := ⟨.doubt j,hj⟩
private def betGain (s : Φ.game.Prof) (j : Fin Φ.n) (hj : Φ.univ j = true) : ℝ :=
  if (act Φ s (dg Φ j hj)).val = 2 then 0 else
    if (act Φ s (dg Φ j hj)).val = litAct (valOf Φ s j) then 1 else -1

private theorem gain (s : Φ.game.Prof) (j : Fin Φ.n) (hj : Φ.univ j = true) :
    ∑ g, entry Φ s g (Φ.forallPlayer j hj) = betGain Φ s j hj := by
  rw [Finset.sum_eq_single (dg Φ j hj)]
  · have hn : (Φ.forallPlayer j hj).val ≠ 2 := by dsimp [forallPlayer];omega
    unfold entry betGain
    change ((if (act Φ s (dg Φ j hj)).val = 2 then (if (Φ.forallPlayer j hj).val = 2 then 1 else 0)
      else if Φ.forallPlayer j hj = Φ.forallPlayer j hj then
      (if (act Φ s (dg Φ j hj)).val = litAct (valOf Φ s j) then 1 else -1) else 0 : ℚ) : ℝ) = _
    split_ifs <;> norm_num <;> contradiction
  · rintro ⟨g,hg⟩ _ hn
    have hobj : (Φ.forallPlayer j hj).val ≠ 2 := by dsimp [forallPlayer];omega
    cases g with
    | compat => simp only [entry,leafPay,if_neg hobj,Rat.cast_zero]
    | know => simp only [entry,leafPay,if_neg hobj,Rat.cast_zero]
    | doubt k =>
      have hd : Φ.forallPlayer j hj ≠ Φ.forallPlayer k hg := by
        intro h; have := player_inj Φ hj hg h;subst k;exact hn rfl
      simp only [entry,leafPay,if_neg hobj,if_neg hd,ite_self,Rat.cast_zero]
  · simp

private theorem payoff_leaf (s : Φ.game.Prof) (i : Φ.Player) :
    (∑ v ∈ Φ.game.leaves, Φ.game.chanceProb v * Φ.game.util v i * ind (Φ.game.ProfCons s v)) =
      (Fintype.card Φ.Gad : ℝ)⁻¹ * ∑ g, entry Φ s g i := by
  rw [← purePay]
  unfold expPay
  rw [Finset.sum_eq_single s]
  · have hd : Φ.game.dirac s s = 1 := if_pos rfl
    simp only [hd,one_mul]
  · intro t _ ht;simp [dirac,ht]
  · simp

private theorem better (μ : Φ.game.Prof → ℝ) (hCE : Φ.game.IsNFCE μ) (j : Fin Φ.n)
    (hj : Φ.univ j = true) (α β : Φ.game.Strat (Φ.forallPlayer j hj)) :
    ∑ s, μ s * ind (s (Φ.forallPlayer j hj) = α) * betGain Φ (Φ.game.deviate s _ β) j hj ≤
    ∑ s, μ s * ind (s (Φ.forallPlayer j hj) = α) * betGain Φ s j hj := by
  let U := Φ.forallPlayer j hj
  have eqn (T : Φ.game.Prof → Φ.game.Prof) :
      (∑ σ, ∑ v ∈ Φ.game.leaves, μ σ * ind (σ U = α) * Φ.game.chanceProb v *
        Φ.game.util v U * ind (Φ.game.ProfCons (T σ) v)) =
      (Fintype.card Φ.Gad : ℝ)⁻¹ * ∑ s, μ s * ind (s U = α) * betGain Φ (T s) j hj := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro s _
    calc
      _ = μ s * ind (s U = α) * ∑ v ∈ Φ.game.leaves, Φ.game.chanceProb v *
          Φ.game.util v U * ind (Φ.game.ProfCons (T s) v) := by
        rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro v _;ring
      _ = _ := by rw [payoff_leaf,gain];ring
  have h := hCE U α β
  rw [eqn (fun s => Φ.game.deviate s U β),eqn (fun s => s)] at h
  letI : Nonempty Φ.Gad := ⟨dg Φ j hj⟩
  exact (mul_le_mul_iff_right₀ (inv_pos.mpr (by exact_mod_cast Fintype.card_pos))).mp h

private theorem obj_linear (μ : Φ.game.Prof → ℝ) :
    Φ.game.expObj μ Φ.objΦ = ∑ s, μ s * Φ.game.expObj (Φ.game.dirac s) Φ.objΦ := by
  unfold expObj
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  unfold expPay
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro s _
  rw [Finset.sum_eq_single s (s := Finset.univ) (f := fun t => ∑ v ∈ Φ.game.leaves,
       Φ.game.dirac s t * Φ.game.chanceProb v * Φ.game.util v i * ind (Φ.game.ProfCons t v))]
  · have hd : Φ.game.dirac s s = 1 := if_pos rfl
    simp only [hd,one_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro v _;ring
  · intro t _ ht;simp [dirac,ht]
  · simp

private theorem support_good (μ : Φ.game.Prof → ℝ) (hp : Φ.game.IsPlan μ)
    (hn : 1 ≤ Φ.n) (hval : Φ.game.expObj μ Φ.objΦ = 1) (s : Φ.game.Prof) (hs : 0 < μ s) :
    ∃ p, Φ.ValidPair p ∧ Φ.IsGoodProfile p s := by
  classical
  by_contra bad
  have lb (s : Φ.game.Prof) : Φ.game.expObj (Φ.game.dirac s) Φ.objΦ ≤ 1 := by
    by_cases h : ∃ p, Φ.ValidPair p ∧ Φ.IsGoodProfile p s
    · exact ((proposition_3 Φ hn s).1 h).le
    · exact ((proposition_3 Φ hn s).2 h).le
  have lt : ∑ t, μ t * Φ.game.expObj (Φ.game.dirac t) Φ.objΦ < ∑ t, μ t * 1 := by
    apply Finset.sum_lt_sum
    · intro t _; exact mul_le_mul_of_nonneg_left (lb t) (hp.1 t)
    · exact ⟨s,Finset.mem_univ _,mul_lt_mul_of_pos_left ((proposition_3 Φ hn s).2 bad) hs⟩
  simpa only [← obj_linear,hval,mul_one,hp.2,lt_self_iff_false] using lt

private theorem good_values {s : Φ.game.Prof} {p} (hp : Φ.IsGoodProfile p s) :
    (∀ i, valOf Φ s i = p.1 i) ∧ termOf Φ s = p.2 := by
  constructor
  · intro i
    have h := hp.1 i;rw [eta_eq,etaAct] at h
    cases e : valOf Φ s i <;> cases f : p.1 i <;> simp_all [litAct]
  · have h := hp.2.1;rw [form_eq,fAct] at h
    exact Fin.ext (Option.some.inj h)

private theorem gain_zero {s : Φ.game.Prof} {p} (hp : Φ.IsGoodProfile p s) (j) (hj) :
    betGain Φ s j hj = 0 := by
  have ha := secondAct Φ s (dg Φ j hj)
  change Φ.game.stratAct (s (Φ.forallPlayer j hj)) j.val = some (act Φ s (dg Φ j hj)).val at ha
  have h := (hp.2.2 j hj).2
  rw [ha] at h
  exact if_pos (Option.some.inj h)
private theorem pureObj (s : Φ.game.Prof) :
    Φ.game.expObj (Φ.game.dirac s) Φ.objΦ =
      (Fintype.card Φ.Gad : ℝ)⁻¹ * ∑ g, entry Φ s g (obj Φ) := by
  change (∑ i : Φ.Player, (Φ.objΦ i : ℝ) * Φ.game.expPay (Φ.game.dirac s) i) = _
  rw [Finset.sum_eq_single (obj Φ),purePay]
  · simp [objΦ,obj]
  · intro p _ hp
    have hn : p.val ≠ 2 := fun e => hp (Fin.ext e)
    simp [objΦ,hn]
  · simp

private theorem opposite (μ : Φ.game.Prof → ℝ) (hp : Φ.game.IsPlan μ) (hn : 1 ≤ Φ.n)
    (hval : Φ.game.expObj μ Φ.objΦ = 1) (hc : Φ.game.IsNFCE μ)
    (s : Φ.game.Prof) (hs : 0 < μ s) (j : Fin Φ.n) (hj : Φ.univ j = true) :
    ∃ t, 0 < μ t ∧ t (Φ.forallPlayer j hj) = s (Φ.forallPlayer j hj) ∧
      valOf Φ t j = !(valOf Φ s j) := by
  classical
  let U := Φ.forallPlayer j hj
  let I : Fin (Φ.game.numInfo U) := ⟨j.val,secIdx Φ (dg Φ j hj)⟩
  let bit := valOf Φ s j
  let a : Fin (Φ.game.numAct U I.val) := ⟨litAct bit,by
    have eq : Φ.game.numAct U I.val = 3 := secNum Φ (dg Φ j hj)
    rw [eq];cases bit <;> decide⟩
  let β := Function.update (s U) I a
  by_contra no
  have same (t : Φ.game.Prof) (ht : 0 < μ t) (h : t U = s U) : valOf Φ t j = bit := by
    by_contra neq
    apply no;refine ⟨t,ht,h,?_⟩
    change valOf Φ t j = !bit
    revert neq;cases bit <;> cases valOf Φ t j <;> decide
  have bet (t : Φ.game.Prof) (ht : 0 < μ t) (h : t U = s U) :
      betGain Φ (Φ.game.deviate t U β) j hj = 1 := by
    have plays : (act Φ (Φ.game.deviate t U β) (dg Φ j hj)).val = litAct bit := by
      change ((Φ.game.deviate t U β U) I).val = _
      have hu : Φ.game.deviate t U β U = β := Function.update_self ..
      rw [hu];unfold β;rw [Function.update_self]
    have other : eta Φ ≠ U := by intro e;have := congrArg Fin.val e;dsimp [eta,U,forallPlayer] at this;omega
    have hbit : valOf Φ (Φ.game.deviate t U β) j = bit := by
      have hu : Φ.game.deviate t U β (eta Φ) = t (eta Φ) := Function.update_of_ne other ..
      unfold valOf varOf;rw [hu];exact same t ht h
    unfold betGain
    rw [plays,hbit]
    cases bit <;> norm_num [litAct]
  have term (t : Φ.game.Prof) :
      μ t * ind (t U = s U) * betGain Φ (Φ.game.deviate t U β) j hj = μ t * ind (t U = s U) ∧
      μ t * ind (t U = s U) * betGain Φ t j hj = 0 := by
    by_cases ht : μ t = 0
    · simp [ht]
    by_cases h : t U = s U
    · have ht' := (hp.1 t).lt_of_ne (Ne.symm ht)
      obtain ⟨p,_,hg⟩ := support_good Φ μ hp hn hval t ht'
      simp only [bet t ht' h,gain_zero Φ hg j hj,mul_one,mul_zero,and_self]
    · simp [ind,h]
  have incentive := better Φ μ hc j hj (s U) β
  change (∑ t, μ t * ind (t U = s U) * betGain Φ (Φ.game.deviate t U β) j hj) ≤
    ∑ t, μ t * ind (t U = s U) * betGain Φ t j hj at incentive
  simp_rw [fun t => (term t).1,fun t => (term t).2] at incentive
  have lb := Finset.single_le_sum (f := fun t => μ t * ind (t U = s U))
    (fun t _ => mul_nonneg (hp.1 t) (by unfold ind; split <;> norm_num)) (Finset.mem_univ s)
  have hi : ind (s U = s U) = 1 := if_pos rfl
  rw [hi,mul_one] at lb
  simpa using (hs.trans_le (lb.trans incentive))

private abbrev PairOf := (Fin Φ.n → Bool) × Fin Φ.m
private abbrev Assign := Fin Φ.n → Bool

private theorem ascend {P : Finset (PairOf Φ)} (hP : Φ.IsExplicitProof P)
    (k : ℕ) (θ : Assign Φ) (p : PairOf Φ) (hp : p ∈ P)
    (ha : ∀ j : Fin Φ.n, j.val < k → p.1 j = θ j) : Φ.evalFrom k θ := by
  rw [DNFQBF.evalFrom]
  split
  next hk =>
    let i : Fin Φ.n := ⟨k,hk⟩
    have nextStep (b : Bool) (q : PairOf Φ) (hq : q ∈ P) (hb : q.1 i = b)
        (he : Φ.AgreeBelow p.1 q.1 i) : Φ.evalFrom (k+1) (Function.update θ i b) := by
      apply ascend hP _ _ q hq
      intro j hj
      by_cases h : j = i
      · subst j; simpa using hb
      · have hne : j.val ≠ k := fun e => h (Fin.ext e)
        have hj' : j.val < k := by omega
        simpa [h] using (he j hj').symm.trans (ha j hj')
    split
    next hu =>
      intro b
      by_cases h : p.1 i = b
      · exact nextStep b p hp h (fun _ _ => rfl)
      · obtain ⟨q,hq,he,hb⟩ := hP.univ_closed i hu p hp
        exact nextStep b q hq (by rw [hb]; revert h; cases p.1 i <;> cases b <;> decide) he
    next => exact ⟨p.1 i,nextStep _ p hp rfl (fun _ _ => rfl)⟩
  next hk =>
    have e : p.1 = θ := funext fun j => ha j (by have := j.isLt; omega)
    exact ⟨p.2,e ▸ hP.valid p hp⟩
termination_by Φ.n - k

end GadgetPlay
open GadgetPlay

theorem solution (Φ : DNFQBF) (μ : Φ.game.Prof → ℝ) (hμ : Φ.game.IsPlan μ)
    (hc : Φ.game.IsNFCE μ) (hval : Φ.game.expObj μ Φ.objΦ = 1) : Φ.IsTrue := by
  classical
  have hn : 1 ≤ Φ.n := by
    by_contra! h
    have empty (j : Fin Φ.n) : False := by have := j.isLt; omega
    letI : IsEmpty Φ.Gad := ⟨by rintro ⟨g,hg⟩; cases g <;> exact empty (by assumption)⟩
    rw [obj_linear] at hval
    simp [pureObj] at hval
  let pair (s : Φ.game.Prof) := (valOf Φ s,termOf Φ s)
  let P := (Finset.univ.filter (fun s => 0 < μ s)).image pair
  have mem (p) : p ∈ P ↔ ∃ s, 0 < μ s ∧ pair s = p := by simp [P]
  obtain ⟨s0,hs0⟩ : ∃ s, 0 < μ s := by
    by_contra! h
    have ht := Finset.sum_nonpos (s := Finset.univ) (fun s _ => h s)
    rw [hμ.2] at ht; norm_num at ht
  have yes (s) (hs : 0 < μ s) : Φ.ValidPair (pair s) ∧ Φ.IsGoodProfile (pair s) s := by
    obtain ⟨p,hv,hp⟩ := support_good Φ μ hμ hn hval s hs
    obtain ⟨hb,ht⟩ := good_values Φ hp
    have he : pair s = p := Prod.ext (funext hb) ht
    exact he ▸ ⟨hv,hp⟩
  have proofP : Φ.IsExplicitProof P := by
    refine ⟨⟨pair s0,(mem _).2 ⟨s0,hs0,rfl⟩⟩,?_,?_⟩
    · intro p hp
      obtain ⟨s,hs,rfl⟩ := (mem p).1 hp
      exact (yes s hs).1
    · intro j hj p hp
      obtain ⟨s,hs,rfl⟩ := (mem p).1 hp
      obtain ⟨t,ht,he,hb⟩ := opposite Φ μ hμ hn hval hc s hs j hj
      refine ⟨pair t,(mem _).2 ⟨t,ht,rfl⟩,?_,hb⟩
      intro i hi
      have h1 := ((yes s hs).2.2.2 j hj).1 i hi
      have h2 := ((yes t ht).2.2.2 j hj).1 i hi
      rw [he,h1] at h2
      change (pair s).1 i = (pair t).1 i
      cases e : (pair s).1 i <;> cases f : (pair t).1 i <;> simp_all [litAct]
  exact ascend Φ proofP 0 _ _ ((mem _).2 ⟨s0,hs0,rfl⟩) (fun _ h => (Nat.not_lt_zero _ h).elim)
