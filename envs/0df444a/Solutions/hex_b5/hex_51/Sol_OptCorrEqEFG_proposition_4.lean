-- Prove2me | solution 1 for OptCorrEqEFG.proposition_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:42:00.323882+00:00
-- url     : https://prove2.me/submissions/451973e0-f9c6-4d2b-9bcf-4cf75a65e2f3

import Theorems.hex_f1.hex_dc.Thm_OptCorrEqEFG_proposition_2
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

private abbrev Asn := Fin Φ.n → Bool
private abbrev Pair := (Asn Φ) × Fin Φ.m
private theorem fill {P : Finset (Pair Φ)} (hP : Φ.IsExplicitProof P) (x : Asn Φ) (k : ℕ) :
    ∃ p ∈ P, ∀ i : Fin Φ.n, i.val < k → Φ.univ i = true → p.1 i = x i := by
  induction k with
  | zero =>
    obtain ⟨p,hp⟩ := hP.nonempty
    exact ⟨p,hp,fun i hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ k ih =>
    obtain ⟨p,hp,ha⟩ := ih
    by_cases hk : ∃ j : Fin Φ.n, j.val = k ∧ Φ.univ j = true ∧ p.1 j ≠ x j
    · obtain ⟨j,rfl,hj,hb⟩ := hk
      obtain ⟨q,hq,hpq,hop⟩ := hP.univ_closed j hj p hp
      refine ⟨q,hq,?_⟩; intro i hi hu
      by_cases hij : i = j
      · subst i;rw [hop];revert hb;cases p.1 j <;> cases x j <;> decide
      · have hl : i < j := by have : i.val ≠ j.val := fun e => hij (Fin.ext e); change i.val < j.val; omega
        exact (hpq i hl).symm.trans (ha i hl hu)
    · refine ⟨p,hp,?_⟩;intro i hi hu
      by_cases hl : i.val < k
      · exact ha i hl hu
      · by_contra h; exact hk ⟨i,by omega,hu,h⟩

private theorem prefix_eq {P : Finset (Pair Φ)} (hmin : Φ.IsMinimal P) {p q : Pair Φ}
    (hp : p ∈ P) (hq : q ∈ P) (j : Fin Φ.n)
    (he : ∀ i : Fin Φ.n, i < j → Φ.univ i = true → p.1 i = q.1 i) : Φ.AgreeBelow p.1 q.1 j := by
  intro i
  induction i using (measure Fin.val).wf.induction with
  | h i ih =>
    intro hij
    cases hu : Φ.univ i with
    | true => exact he i hij hu
    | false => exact (hmin i hu p hp q hq fun t ht => ih t ht (ht.trans hij)).symm

private def etaStrategy (θ : Asn Φ) : Φ.game.Strat (eta Φ) := fun I =>
  let i : Fin Φ.n := ⟨I.val, I.isLt.trans_eq (by simp [numInfo,game,gameActs,eta])⟩
  ⟨litAct (θ i),by
    have h : I.val < Φ.n := i.isLt
    have eq : Φ.game.numAct (eta Φ) I.val = 2 := by simp [numAct,game,gameActs,eta,h]
    rw [eq];cases θ i <;> decide⟩
private def fStrategy (k : Fin Φ.m) : Φ.game.Strat (form Φ) := fun I =>
  have hI : I.val = 0 := by
    have hI := I.isLt
    have h := show Φ.game.numInfo (form Φ) = 1 by simp [numInfo,game,gameActs,form]
    omega
  ⟨k.val,by rw [hI];simpa [numAct,game,gameActs,form] using k.isLt⟩
private def uStrategy (j : Fin Φ.n) (hj : Φ.univ j = true) (θ : Asn Φ) :
    Φ.game.Strat (Φ.forallPlayer j hj) := fun I =>
  if h : I.val < j.val then
    ⟨litAct (θ ⟨I.val,h.trans j.isLt⟩),by
      have e : Φ.game.numAct (Φ.forallPlayer j hj) I.val = 2 := by
        simp [numAct,game,ua,List.getElem?_append,h]
      rw [e];cases θ ⟨I.val,h.trans j.isLt⟩ <;> decide⟩
  else
    ⟨2,by
      have hi : Φ.game.numInfo (Φ.forallPlayer j hj) = j.val+1 := by simp [numInfo,game,ua]
      have e : I.val = j.val := by have := I.isLt;omega
      rw [e]; change 2 < Φ.game.numAct (second Φ (dg Φ j hj)) (info Φ (dg Φ j hj))
      rw [secNum]; change 2 < 3;decide⟩
private abbrev isU (u : Φ.Player) := ∃ j : Fin Φ.n, ∃ hj : Φ.univ j = true, Φ.forallPlayer j hj = u

private def encode (p : Pair Φ) (u : Φ.Player) : Φ.game.Strat u :=
  if he : u = eta Φ then he.symm ▸ etaStrategy Φ p.1
  else if hf : u = form Φ then hf.symm ▸ fStrategy Φ p.2
  else if hu : isU Φ u then
    (hu.choose_spec.choose_spec) ▸ uStrategy Φ hu.choose hu.choose_spec.choose p.1
  else fun I => False.elim (by
    have h0 : u.val ≠ 0 := fun e => he (Fin.ext e)
    have h1 : u.val ≠ 1 := fun e => hf (Fin.ext e)
    have hn : Φ.game.numInfo u = 0 := by simp only [numInfo,game,gameActs,if_neg h0,if_neg h1,dif_neg hu,List.length_nil]
    have := I.isLt;omega)
private theorem encode_eta (p : Pair Φ) : encode Φ p (eta Φ) = etaStrategy Φ p.1 := by
  unfold encode; rw [dif_pos rfl]
private theorem encode_f (p : Pair Φ) : encode Φ p (form Φ) = fStrategy Φ p.2 := by
  have hn : form Φ ≠ eta Φ := by intro e;have := congrArg Fin.val e;contradiction
  unfold encode; rw [dif_neg hn,dif_pos rfl]
private theorem transportU (p : Pair Φ) {j k : Fin Φ.n} {hj : Φ.univ j = true} {hk : Φ.univ k = true}
    (e : Φ.forallPlayer j hj = Φ.forallPlayer k hk) :
    (e ▸ uStrategy Φ j hj p.1 : Φ.game.Strat (Φ.forallPlayer k hk)) = uStrategy Φ k hk p.1 := by
  have h := player_inj Φ hj hk e
  subst k; rfl
private theorem encode_u (p : Pair Φ) (j : Fin Φ.n) (hj : Φ.univ j = true) :
    encode Φ p (Φ.forallPlayer j hj) = uStrategy Φ j hj p.1 := by
  let U := Φ.forallPlayer j hj
  have h0 : U ≠ eta Φ := by intro e;have := congrArg Fin.val e; dsimp [U,forallPlayer,eta] at this;omega
  have h1 : U ≠ form Φ := by intro e;have := congrArg Fin.val e; change 3 + Φ.univRank j = 1 at this;omega
  have hu : isU Φ U := ⟨j,hj,rfl⟩
  unfold encode; rw [dif_neg h0,dif_neg h1,dif_pos hu]
  exact transportU Φ p hu.choose_spec.choose_spec

private theorem encoded_good (p : Pair Φ) : Φ.IsGoodProfile p (encode Φ p) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [eta_eq,encode_eta]
    have hi : i.val < Φ.game.numInfo (eta Φ) := by simp [numInfo,game,gameActs,eta]
    simp only [stratAct,dif_pos hi,etaStrategy]
  · rw [form_eq,encode_f]
    have hi : 0 < Φ.game.numInfo (form Φ) := by simp [numInfo,game,gameActs,form]
    unfold stratAct;rw [dif_pos hi];rfl
  · intro j hj;rw [encode_u]
    have hi : Φ.game.numInfo (Φ.forallPlayer j hj) = j.val+1 := by simp [numInfo,game,ua]
    constructor
    · intro i hij
      have h : i.val < Φ.game.numInfo (Φ.forallPlayer j hj) := by omega
      simp only [stratAct,dif_pos h,uStrategy,dif_pos (show i.val < j.val from hij)]
    · have h : j.val < Φ.game.numInfo (Φ.forallPlayer j hj) := by omega
      simp [stratAct,h,uStrategy]

private theorem encoded_prefix {p q : Pair Φ} (j : Fin Φ.n) (hj : Φ.univ j = true)
    (he : Φ.AgreeBelow p.1 q.1 j) :
    encode Φ p (Φ.forallPlayer j hj) = encode Φ q (Φ.forallPlayer j hj) := by
  rw [encode_u,encode_u];funext I
  by_cases h : I.val < j.val
  · simp [uStrategy,h,he ⟨I.val,h.trans j.isLt⟩ h]
  · simp [uStrategy,h]

private theorem qbf_profile_values (s : Φ.game.Prof) (p : Pair Φ) (hp : Φ.IsGoodProfile p s) :
    (∀ i, valOf Φ s i = p.1 i) ∧ termOf Φ s = p.2 := by
  constructor
  · intro i
    have h := hp.1 i;rw [eta_eq,etaAct] at h
    cases e : valOf Φ s i <;> cases f : p.1 i <;> simp_all [litAct]
  · have h := hp.2.1;rw [form_eq,fAct] at h
    exact Fin.ext (Option.some.inj h)
private theorem encoded_gain (p : Pair Φ) (j : Fin Φ.n) (hj : Φ.univ j = true) :
    betGain Φ (encode Φ p) j hj = 0 := by
  have hp := encoded_good Φ p
  have ha := secondAct Φ (encode Φ p) (dg Φ j hj)
  change Φ.game.stratAct (encode Φ p (Φ.forallPlayer j hj)) j.val = some (act Φ _ (dg Φ j hj)).val at ha
  have h := (hp.2.2 j hj).2;rw [ha] at h
  exact if_pos (Option.some.inj h)
private def flip (j : Fin Φ.n) (x : Asn Φ) := Function.update x j (!(x j))
private theorem invFlip (j : Fin Φ.n) : Function.Involutive (flip Φ j) := by
  intro x; funext i;by_cases hi : i = j
  · subst i;simp [GadgetPlay.flip]
  · simp [flip,hi]

private theorem gain_cancel (p q : Pair Φ) (j : Fin Φ.n) (hj : Φ.univ j = true)
    (β : Φ.game.Strat (Φ.forallPlayer j hj)) (opp : q.1 j = !(p.1 j)) :
    betGain Φ (Φ.game.deviate (encode Φ q) _ β) j hj =
      -(betGain Φ (Φ.game.deviate (encode Φ p) _ β) j hj) := by
  let U := Φ.forallPlayer j hj
  let I : Fin (Φ.game.numInfo U) := ⟨j.val,secIdx Φ (dg Φ j hj)⟩
  have move (t : Pair Φ) : (act Φ (Φ.game.deviate (encode Φ t) U β) (dg Φ j hj)).val = (β I).val := by
    change ((Φ.game.deviate (encode Φ t) U β U) I).val = _
    rw [show Φ.game.deviate (encode Φ t) U β U = β from Function.update_self ..]
  have unchanged (t : Pair Φ) : valOf Φ (Φ.game.deviate (encode Φ t) U β) j = t.1 j := by
    have hn : eta Φ ≠ U := by intro e;have h := congrArg Fin.val e; change 0 = 3+_ at h;omega
    have he : Φ.game.deviate (encode Φ t) U β (eta Φ) = encode Φ t (eta Φ) := Function.update_of_ne hn ..
    unfold valOf varOf; rw [he];exact (qbf_profile_values Φ _ t (encoded_good Φ t)).1 j
  have hb : (β I).val < 3 := (β I).isLt.trans_le (show Φ.game.numAct U I.val = 3 from secNum Φ (dg Φ j hj)).le
  unfold betGain
  rw [move,move,unchanged,unchanged,opp]
  interval_cases (β I).val <;> cases p.1 j <;> norm_num [litAct]

private theorem other_bound (u : Φ.Player) (hn : ¬ isU Φ u) (s : Φ.game.Prof) (g : Φ.Gad) :
    entry Φ s g u ≤ (if u.val = 2 then 1 else 0) := by
  rcases g with ⟨g,hg⟩
  cases g with
  | compat i => simp only [entry,leafPay];split_ifs <;> norm_num
  | know j i => simp only [entry,leafPay];split_ifs <;> norm_num
  | doubt j =>
    have hne : u ≠ Φ.forallPlayer j hg := fun e => hn ⟨j,hg,e.symm⟩
    simp only [entry,leafPay,if_neg hne];split_ifs <;> norm_num

private theorem all_from (s : Φ.game.Prof) (p : (Fin Φ.n → Bool) × Fin Φ.m)
    (hv : Φ.ValidPair p) (hp : Φ.IsGoodProfile p s) (g : Φ.Gad) :
    entry Φ s g (obj Φ) = 1 := by
  have hvv (i) : valOf Φ s i = p.1 i := by
    have h := hp.1 i
    rw [eta_eq,etaAct] at h
    cases e : valOf Φ s i <;> cases f : p.1 i <;> simp_all [litAct]
  have hff : termOf Φ s = p.2 := by
    have h := hp.2.1;rw [form_eq,fAct] at h
    exact Fin.ext (Option.some.inj h)
  rcases g with ⟨g,hg⟩
  cases g with
  | compat i =>
    have hn : (i,!(p.1 i)) ∉ Φ.term p.2 := by
      intro hm
      have h := hv _ hm
      cases e : p.1 i <;> simp [e] at h
    change ((if (obj Φ).val = 2 then (if h : (termOf Φ s).val < Φ.m then
      (if (i, !(valOf Φ s i)) ∈ Φ.term ⟨(termOf Φ s).val,h⟩ then 0 else 1) else 0) else 0 : ℚ) : ℝ) = 1
    simp only [hff,hvv,dif_pos p.2.isLt,if_neg hn,if_pos (show (obj Φ).val = 2 from rfl),Rat.cast_one] <;> norm_num
  | know j i =>
    let g : Φ.Gad := ⟨.know j i,hg⟩
    have h := (hp.2.2 j hg.1).1 i hg.2
    have ha := secondAct Φ s g
    change Φ.game.stratAct (s (Φ.forallPlayer j hg.1)) i.val = some (act Φ s g).val at ha
    rw [ha] at h
    change ((if (obj Φ).val = 2 then (if (act Φ s g).val = litAct (valOf Φ s i) then 1 else 0) else 0 : ℚ) : ℝ) = 1
    rw [if_pos (show (obj Φ).val = 2 from rfl), hvv,if_pos (Option.some.inj h),Rat.cast_one]
  | doubt j =>
    let g : Φ.Gad := ⟨.doubt j,hg⟩
    have h := (hp.2.2 j hg).2
    have ha := secondAct Φ s g
    change Φ.game.stratAct (s (Φ.forallPlayer j hg)) j.val = some (act Φ s g).val at ha
    rw [ha] at h
    change ((if (act Φ s g).val = 2 then (if (obj Φ).val = 2 then 1 else 0) else _ : ℚ) : ℝ) = 1
    rw [if_pos (Option.some.inj h),if_pos (show (obj Φ).val = 2 from rfl),Rat.cast_one] <;> norm_num
private theorem other_obeys (u : Φ.Player) (hn : ¬ isU Φ u) (p : Pair Φ) (hv : Φ.ValidPair p)
    (g : Φ.Gad) : entry Φ (encode Φ p) g u = (if u.val = 2 then 1 else 0) := by
  by_cases hu : u.val = 2
  · have he : u = obj Φ := Fin.ext hu
    subst u
    have hp := encoded_good Φ p
    rw [if_pos (show (obj Φ).val = 2 from rfl)]
    exact all_from Φ _ p hv hp g
  · rcases g with ⟨g,hg⟩
    cases g with
    | compat i => simp only [entry,leafPay,if_neg hu,Rat.cast_zero]
    | know j i => simp only [entry,leafPay,if_neg hu,Rat.cast_zero]
    | doubt j =>
      have hd : u ≠ Φ.forallPlayer j hg := fun e => hn ⟨j,hg,e.symm⟩
      simp only [entry,leafPay,if_neg hd,if_neg hu,ite_self,Rat.cast_zero]
end GadgetPlay
open GadgetPlay

theorem solution (Φ : DNFQBF) (hn : 1 ≤ Φ.n) (hΦ : Φ.IsTrue) :
    ∃ μ : Φ.game.Prof → ℝ, Φ.game.IsPlan μ ∧ Φ.game.IsNFCE μ ∧
      Φ.game.expObj μ Φ.objΦ = 1 := by
  classical
  obtain ⟨P,hP,hmin⟩ := (proposition_2 Φ).mp hΦ
  choose pick hmem hbits using fun x : Asn Φ => fill Φ hP x Φ.n
  let S (x : Asn Φ) : Φ.game.Prof := encode Φ (pick x)
  let c := (Fintype.card (Asn Φ) : ℝ)⁻¹
  let μ (s : Φ.game.Prof) := ∑ x : Asn Φ, if S x = s then c else 0
  have cn : 0 ≤ c := by dsimp [c];positivity
  have sumμ (f : Φ.game.Prof → ℝ) : ∑ s, μ s * f s = c * ∑ x, f (S x) := by
    unfold μ;simp_rw [Finset.sum_mul];rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro x _
    simp [ite_mul]
  have norm : c * ∑ _ : Asn Φ, (1:ℝ) = 1 := by
    have hpos : (0:ℝ) < Fintype.card (Asn Φ) := by exact_mod_cast Fintype.card_pos
    simp [c,hpos.ne']
  refine ⟨μ,⟨fun s => Finset.sum_nonneg fun x _ => by split_ifs <;> simp_all,?_⟩,?_,?_⟩
  · simpa using (sumμ (fun _ => 1)).trans norm
  · intro i α β
    let V (s : Φ.game.Prof) := ∑ g, entry Φ s g i
    have bound :
        ∑ x, ind (S x i = α) * V (Φ.game.deviate (S x) i β) ≤
          ∑ x, ind (S x i = α) * V (S x) := by
      by_cases hu : isU Φ i
      · obtain ⟨j,hj,hu⟩ := hu
        subst i
        have pair_eq (x : Asn Φ) : S (flip Φ j x) (Φ.forallPlayer j hj) = S x (Φ.forallPlayer j hj) := by
          apply encoded_prefix
          apply prefix_eq Φ hmin (hmem _) (hmem _)
          intro k hkj huk
          rw [hbits _ _ k.isLt huk,hbits _ _ k.isLt huk]
          exact Function.update_of_ne hkj.ne ..
        have opp (x : Asn Φ) : (pick (flip Φ j x)).1 j = !((pick x).1 j) := by
          rw [hbits _ _ j.isLt hj,hbits _ _ j.isLt hj];simp [GadgetPlay.flip]
        let f (x : Asn Φ) := ind (S x (Φ.forallPlayer j hj) = α) * V (Φ.game.deviate (S x) _ β)
        have negf (x) : f (flip Φ j x) = -f x := by
          dsimp only [f,V]
          rw [pair_eq,gain,gain,gain_cancel Φ (pick x) (pick (flip Φ j x)) j hj β (opp x),mul_neg]
        have hz : ∑ x, f x = 0 := by
          have eq := ((show Asn Φ ≃ Asn Φ from ⟨GadgetPlay.flip Φ j,GadgetPlay.flip Φ j,invFlip Φ j,invFlip Φ j⟩)).sum_comp f
          change (∑ x, f (flip Φ j x)) = ∑ x, f x at eq
          simp_rw [negf,Finset.sum_neg_distrib] at eq
          linarith
        change (∑ x, f x) ≤ _
        rw [hz]
        simp [V,gain,S,encoded_gain]
      · apply Finset.sum_le_sum;intro x _
        apply mul_le_mul_of_nonneg_left _ (by unfold ind;split <;> norm_num)
        apply Finset.sum_le_sum;intro g _
        exact (other_bound Φ i hu _ g).trans_eq
          (other_obeys Φ i hu _ (hP.valid _ (hmem x)) g).symm
    have ev (T : Φ.game.Prof → Φ.game.Prof) :
        (∑ σ, ∑ v ∈ Φ.game.leaves, μ σ * ind (σ i = α) * Φ.game.chanceProb v *
          Φ.game.util v i * ind (Φ.game.ProfCons (T σ) v)) =
        (Fintype.card Φ.Gad : ℝ)⁻¹ * (c * ∑ x, ind (S x i = α) * V (T (S x))) := by
      rw [← sumμ (fun s => ind (s i = α) * V (T s)),Finset.mul_sum]
      apply Finset.sum_congr rfl;intro s _
      calc
        _ = μ s * ind (s i = α) * ∑ v ∈ Φ.game.leaves, Φ.game.chanceProb v *
          Φ.game.util v i * ind (Φ.game.ProfCons (T s) v) := by
          rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro v _;ring
        _ = _ := by rw [payoff_leaf Φ (T s) i];unfold V;ring
    rw [ev (fun s => Φ.game.deviate s i β),ev (fun s => s)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound cn) (by positivity)
  · rw [obj_linear,sumμ]
    have e (x) : Φ.game.expObj (Φ.game.dirac (S x)) Φ.objΦ = 1 :=
      (proposition_3 Φ hn _).1 ⟨pick x,hP.valid _ (hmem x),encoded_good Φ _⟩
    simpa only [e] using norm
