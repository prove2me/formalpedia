-- Prove2me | solution 1 for OptCorrEqEFG.corollary_21
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:19:14.835225+00:00
-- url     : https://prove2.me/submissions/888cc200-f454-439c-9e75-a96b11984340

import Theorems.hex_99.hex_bd.Thm_OptCorrEqEFG_theorem_5
open Classical
open OptCorrEqEFG OptCorrEqEFG.EFG
variable {V : Type} [Fintype V] [DecidableEq V] (G : EFG V)

private theorem path_succ (hg : G.WellFormed) {w u : V} {l} (e : G.inEdge w = some (u,l)) :
    G.path w = G.path u ++ [(u,l)] := by
  classical
  obtain ⟨r,hr⟩ := hg.acyclic
  let below (v : V) := Finset.univ.filter (fun z => r z < r v)
  have smaller {x y : V} (h : r x < r y) : (below x).card < (below y).card := by
    apply Finset.card_lt_card
    have sub : below x ⊆ below y := fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hz).2 : r z < r x).trans h⟩
    apply (Finset.ssubset_iff_of_subset sub).2
    exact ⟨x,by simp [below,h],by simp [below]⟩
  have stable (k : ℕ) (v : V) (hk : (below v).card ≤ k) :
      G.pathAux (k+1) v = G.pathAux k v := by
    induction k generalizing v with
    | zero =>
      cases he : G.inEdge v with
      | none => simp [pathAux,he]
      | some pl => obtain ⟨p,b⟩ := pl; have := smaller (hr v p b he); omega
    | succ k ih =>
      cases he : G.inEdge v with
      | none => simp [pathAux,he]
      | some pl =>
        obtain ⟨p,b⟩ := pl
        have h := smaller (hr v p b he)
        simpa only [pathAux,he,List.append_cancel_right_eq] using
          congrArg (fun t => t ++ [(p,b)]) (ih p (by omega))
  unfold path
  rw [← stable (Fintype.card V) w (Finset.card_le_univ _)]
  simp only [pathAux,e]

private theorem root_path {w : V} (e : G.inEdge w = none) : G.path w = [] := by
  unfold path
  cases Fintype.card V <;> simp [pathAux,e]


private def lab (i : Fin G.n) (e : V × (ℚ ⊕ ℕ)) : Option (ℕ × ℕ) :=
  match G.kind e.1, e.2 with
  | .player j I, .inr a => if j = i then some (I,a) else none
  | _, _ => none

private theorem hist_step (hg : G.WellFormed) (i : Fin G.n) {w v : V} {l}
    (he : G.inEdge w = some (v,l)) :
    G.hist i w = G.hist i v ++ (lab G i (v,l)).toList := by
  change (G.path w).filterMap (lab G i) = _;rw [path_succ G hg he]
  rw [List.filterMap_append]; congr 1

private theorem at_info (hp : G.PerfectRecall) (i) (I) (v : V) (h : G.InInfo i I v) :
    G.infoHist i I = G.hist i v := by
  unfold infoHist
  split
  next he => exact hp i I _ _ (Classical.choose_spec he) h
  next he => exact (he ⟨v,h⟩).elim

private theorem hist_entry (hg : G.WellFormed) (hp : G.PerfectRecall) (i) (I a : ℕ) (v : V)
    (hm : (I,a) ∈ G.hist i v) : (G.infoHist i I ++ [(I,a)]) <+: G.hist i v := by
  obtain ⟨r,hr⟩ := hg.acyclic
  induction v using (measure r).wf.induction with
  | h v ih =>
    cases he : G.inEdge v with
    | none => simp [hist,root_path G he] at hm
    | some pl =>
      obtain ⟨u,l⟩ := pl
      rw [hist_step G hg i he] at hm ⊢
      rcases List.mem_append.mp hm with hm|hm
      · exact (ih u (hr _ _ _ he) hm).trans (List.prefix_append ..)
      · cases hk : G.kind u <;> cases l <;> simp [lab,hk] at hm ⊢
        obtain ⟨rfl,rfl,rfl⟩ := hm
        simp [at_info G hp _ _ u hk]
private theorem no_self (hg : G.WellFormed) (hp : G.PerfectRecall) (i) (I a : ℕ) :
    (I,a) ∉ G.infoHist i I := by
  intro hm
  unfold infoHist at hm
  split at hm
  next he =>
    have pref := hist_entry G hg hp i I a _ hm
    rw [at_info G hp _ _ _ (Classical.choose_spec he)] at pref
    have := pref.length_le; simp at this
  next => simp at hm

private noncomputable def mass {i : Fin G.n} (τ : G.BStrat i) (s : G.Strat i) :=
  ∏ I, τ I (s I)
private def agrees {i : Fin G.n} (h : List (ℕ × ℕ)) (I : Fin (G.numInfo i)) (a : Fin (G.numAct i I.val)) : Prop :=
  ∀ b, (I.val,b) ∈ h → a.val = b
private noncomputable def marginal {i : Fin G.n} (τ : G.BStrat i) (h : List (ℕ × ℕ)) :=
  ∏ I, ∑ a, τ I a * ind (agrees G h I a)

private theorem ind_all {α : Type} [Fintype α] (P : α → Prop) :
    ind (∀ j, P j) = ∏ j, ind (P j) := by
  classical
  by_cases h : ∀ j, P j
  · simp [ind,h]
  · obtain ⟨j,hj⟩ := not_forall.mp h
    rw [ind,if_neg h,Finset.prod_eq_zero (Finset.mem_univ j) (by simp [ind,hj])]

private theorem mean (hg : G.WellFormed) (i : Fin G.n) (τ : G.BStrat i) (v : V) :
    (∑ s : G.Strat i, mass G τ s * ind (G.StratCons s (G.hist i v))) = marginal G τ (G.hist i v) := by
  classical
  have valid (I a : ℕ) (hm : (I,a) ∈ G.hist i v) : I < G.numInfo i := by
    obtain ⟨r,hr⟩ := hg.acyclic
    induction v using (measure r).wf.induction with
    | h v ih =>
      cases he : G.inEdge v with
      | none => simp [hist,root_path G he] at hm
      | some e =>
        obtain ⟨u,l⟩ := e
        rw [hist_step G hg i he] at hm
        rcases List.mem_append.mp hm with hm|hm
        · exact ih _ (hr _ _ _ he) hm
        · cases hk : G.kind u <;> cases l <;> simp [lab,hk] at hm
          obtain ⟨rfl,rfl,rfl⟩ := hm
          exact (hg.player_node u _ _ hk).1
  unfold marginal
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl;intro s _
  have he : G.StratCons s (G.hist i v) ↔ ∀ J, agrees G (G.hist i v) J (s J) := by
    constructor
    · intro h J b hb;simpa [stratAct,J.isLt] using h (J.val,b) hb
    · intro h ⟨I,b⟩ hm
      simpa [stratAct,valid I b hm] using h ⟨I,valid I b hm⟩ b hm
  rw [he,ind_all,Finset.prod_mul_distrib];rfl

private theorem empty_marg {i : Fin G.n} (τ : G.BStrat i) (ht : G.IsBStrat τ) :
    marginal G τ [] = 1 := by simp [marginal,agrees,ind,fun J => (ht J).2]

private theorem add_marg {i : Fin G.n} (τ : G.BStrat i) (ht : G.IsBStrat τ)
    (h : List (ℕ × ℕ)) (I : Fin (G.numInfo i)) (a : Fin (G.numAct i I.val))
    (fresh : ∀ b, (I.val,b) ∉ h) :
    marginal G τ (h ++ [(I.val,a.val)]) = marginal G τ h * τ I a := by
  classical
  let m := fun (k : List (ℕ × ℕ)) (J : Fin (G.numInfo i)) =>
    ∑ z, τ J z * ind (agrees G k J z)
  have same (J : Fin (G.numInfo i)) (hj : J ≠ I) : m (h ++ [(I.val,a.val)]) J = m h J := by
    have hn : J.val ≠ I.val := fun e => hj (Fin.ext e)
    simp [m,agrees,hn]
  have old : m h I = 1 := by simp [m,agrees,fresh,ind,(ht I).2]
  have new : m (h ++ [(I.val,a.val)]) I = τ I a := by
    have eqv (z : Fin (G.numAct i I.val)) : agrees G (h ++ [(I.val,a.val)]) I z ↔ a = z := by
      simp [agrees,fresh,Fin.ext_iff,eq_comm]
    simp [m,eqv,ind,mul_ite]
  change (∏ J, m _ J) = (∏ J, m _ J) * _
  rw [← Finset.mul_prod_erase Finset.univ (Finset.mem_univ I) (f := m (h ++ [(I.val,a.val)])),
      ← Finset.mul_prod_erase Finset.univ (Finset.mem_univ I) (f := m h),new,old,one_mul,mul_comm]
  congr 1
  apply Finset.prod_congr rfl;intro J hJ;exact same J (Finset.mem_erase.mp hJ).1

private theorem reach_marg (hg : G.WellFormed) (hp : G.PerfectRecall) (τ : G.BProf)
    (ht : G.IsBehavioral τ) (v : V) :
    G.reach τ v = G.chanceProb v * ∏ i, marginal G (τ i) (G.hist i v) := by
  classical
  obtain ⟨r,hr⟩ := hg.acyclic
  induction v using (measure r).wf.induction with
  | h v ih =>
    cases he : G.inEdge v with
    | none => simp [reach,chanceProb,hist,root_path G he,fun i => empty_marg G (τ i) (ht i)]
    | some e =>
      obtain ⟨u,l⟩ := e
      have old := ih u (hr _ _ _ he)
      have hw : G.reach τ v = G.reach τ u * G.edgeWeight τ (u,l) := by simp [reach,path_succ G hg he]
      rw [hw,old]
      have hc : G.chanceProb v = G.chanceProb u * (match G.kind u,l with
        | .chance,.inl q => (q : ℝ) | _,_ => 1) := by cases hk : G.kind u <;> cases l <;> simp [chanceProb,path_succ G hg he,hk]
      rw [hc]
      cases hk : G.kind u with
      | leaf us => exact (hg.leaf_noChild _ _ _ he ⟨_,hk⟩).elim
      | chance =>
        obtain ⟨q,rfl,_⟩ := hg.chance_label _ _ _ he hk
        simp [edgeWeight,hk,fun j => hist_step G hg j he,lab];ring
      | player i I =>
        obtain ⟨hI,_,hact,_⟩ := hg.player_node u i I hk
        obtain ⟨a,rfl,ha⟩ := hact _ _ he
        let J : Fin (G.numInfo i) := ⟨I,hI⟩
        let b : Fin (G.numAct i J.val) := ⟨a,ha⟩
        have own : marginal G (τ i) (G.hist i v) = marginal G (τ i) (G.hist i u) * τ i J b := by
          rw [hist_step G hg i he];simp only [lab,hk,ite_true,Option.toList_some]
          apply add_marg G _ (ht i) _ J b
          rw [← at_info G hp i I u hk];exact no_self G hg hp i I
        have other (j : Fin G.n) (hj : j ≠ i) : G.hist j v = G.hist j u := by simp [hist_step G hg j he,lab,hk,Ne.symm hj]
        have prod : (∏ j, marginal G (τ j) (G.hist j v)) = (∏ j, marginal G (τ j) (G.hist j u)) * τ i J b := by
          rw [← Finset.mul_prod_erase Finset.univ (Finset.mem_univ i) (f := fun j => marginal G (τ j) (G.hist j v)),
              ← Finset.mul_prod_erase Finset.univ (Finset.mem_univ i) (f := fun j => marginal G (τ j) (G.hist j u)),own]
          have e : (∏ j ∈ Finset.univ.erase i, marginal G (τ j) (G.hist j v)) =
            ∏ j ∈ Finset.univ.erase i, marginal G (τ j) (G.hist j u) := Finset.prod_congr rfl fun j hj => by rw [other j (Finset.mem_erase.mp hj).1]
          rw [e];ring
        rw [prod];simp [hk,edgeWeight,bval,hI,ha,J,b];ring

private theorem behavior_pay (hg : G.WellFormed) (hp : G.PerfectRecall) (τ : G.BProf)
    (ht : G.IsBehavioral τ) (i : Fin G.n) : G.expPay (G.prodPlan τ) i = G.bexpPay τ i := by
  unfold expPay bexpPay
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro v hv
  rw [reach_marg G hg hp τ ht v]
  have hp' : (∑ σ : G.Prof, G.prodPlan τ σ * ind (G.ProfCons σ v)) =
      ∏ j, marginal G (τ j) (G.hist j v) := by
    simp_rw [← mean G hg];rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl;intro σ _
    change (∏ j, mass G (τ j) (σ j)) * ind (∀ j, G.StratCons (σ j) (G.hist j v)) = _
    rw [ind_all,Finset.prod_mul_distrib]
  rw [← hp',Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl;intros;ring

private noncomputable def pureB {i : Fin G.n} (s : G.Strat i) : G.BStrat i :=
  fun I a => if s I = a then 1 else 0
private theorem pure_valid {i : Fin G.n} (s : G.Strat i) : G.IsBStrat (pureB G s) := by
  intro I;constructor
  · intro a;unfold pureB;split <;> norm_num
  · simp [pureB]
private theorem pure_mass {i : Fin G.n} (s z : G.Strat i) : mass G (pureB G s) z = ind (s=z) := by
  unfold mass pureB;rw [show s=z ↔ ∀ J,s J = z J from funext_iff,ind_all];apply Finset.prod_congr rfl;intro J _;by_cases h : s J = z J <;> simp [ind,h]
private noncomputable def restMass (τ : G.BProf) (i : Fin G.n) (σ : G.Prof) :=
  ∏ j ∈ Finset.univ.erase i, mass G (τ j) (σ j)
private theorem mass_split (τ : G.BProf) (i : Fin G.n) (σ : G.Prof) :
    G.prodPlan τ σ = mass G (τ i) (σ i) * restMass G τ i σ :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

private noncomputable def purePay (τ : G.BProf) (i : Fin G.n) (s : G.Strat i) :=
  G.expPay (G.prodPlan (G.bdeviate τ i (pureB G s))) i
private noncomputable def pureU (i : Fin G.n) (σ : G.Prof) :=
  ∑ v ∈ G.leaves, G.chanceProb v * G.util v i * ind (G.ProfCons σ v)
private theorem exp_sum (μ : G.Prof → ℝ) (i : Fin G.n) :
    G.expPay μ i = ∑ σ, μ σ * pureU G i σ := by
  unfold expPay pureU;simp_rw [Finset.mul_sum];apply Finset.sum_congr rfl
  intro σ _;apply Finset.sum_congr rfl;intros;ring
private theorem pure_eq (τ : G.BProf) (i : Fin G.n) (s : G.Strat i) :
    purePay G τ i s = ∑ w : (j : {j : Fin G.n // j ≠ i}) → G.Strat j.val,
      let σ := (Equiv.piSplitAt i G.Strat).symm (s,w)
      restMass G τ i σ * pureU G i σ := by
  classical
  let e := Equiv.piSplitAt i G.Strat
  unfold purePay;rw [exp_sum,← e.symm.sum_comp,Fintype.sum_prod_type]
  have formula (z : G.Strat i) (w) :
      G.prodPlan (G.bdeviate τ i (pureB G s)) (e.symm (z,w)) =
      ind (s=z) * restMass G τ i (e.symm (z,w)) := by
    rw [mass_split G _ i]
    have at_i : e.symm (z,w) i = z := by simp [e,Equiv.piSplitAt]
    simp only [at_i,bdeviate,Function.update_self,pure_mass]
    congr 1
    apply Finset.prod_congr rfl;intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  simp_rw [formula]
  simp [ind,ite_mul,e]

private theorem pinPay (τ : G.BProf) (i : Fin G.n) (s t : G.Strat i) :
    (∑ σ, ∑ v ∈ G.leaves, G.prodPlan τ σ * ind (σ i = s) * G.chanceProb v * G.util v i *
      ind (G.ProfCons (G.deviate σ i t) v)) = mass G (τ i) s * purePay G τ i t := by
  classical
  let e := Equiv.piSplitAt i G.Strat
  have eq1 (σ : G.Prof) : (∑ v ∈ G.leaves, G.prodPlan τ σ * ind (σ i = s) * G.chanceProb v * G.util v i *
      ind (G.ProfCons (G.deviate σ i t) v)) = ind (σ i=s) * (G.prodPlan τ σ * pureU G i (G.deviate σ i t)) := by
    unfold pureU;rw [Finset.mul_sum,Finset.mul_sum];apply Finset.sum_congr rfl;intros;ring
  simp_rw [eq1];rw [← e.symm.sum_comp,Fintype.sum_prod_type]
  have at_i (z : G.Strat i) (w) : e.symm (z,w) i = z := by simp [e,Equiv.piSplitAt]
  simp_rw [at_i];simp [ind,ite_mul]
  rw [pure_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro w _
  have dev : G.deviate (e.symm (s,w)) i t = e.symm (t,w) := by
    funext j;by_cases hj : j=i
    · subst j;simp [deviate,at_i]
    · simp [deviate,e,Equiv.piSplitAt,hj]
  have rest : restMass G τ i (e.symm (s,w)) = restMass G τ i (e.symm (t,w)) := by
    apply Finset.prod_congr rfl;intro j hj;simp [e,Equiv.piSplitAt,(Finset.mem_erase.mp hj).1]
  rw [mass_split G _ i,dev,at_i,rest];ring

private theorem average_pay (τ : G.BProf) (i : Fin G.n) :
    G.expPay (G.prodPlan τ) i = ∑ s, mass G (τ i) s * purePay G τ i s := by
  classical
  let e := Equiv.piSplitAt i G.Strat
  rw [exp_sum,← e.symm.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl;intro s _
  rw [pure_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro w _
  rw [mass_split G _ i]
  have at_i : e.symm (s,w) i = s := by simp [e,Equiv.piSplitAt]
  rw [at_i,mul_assoc]

private theorem prod_nfce (hg : G.WellFormed) (hp : G.PerfectRecall) (τ : G.BProf)
    (ht : G.IsBehavioral τ) (hn : G.IsNash τ) : G.IsNFCE (G.prodPlan τ) := by
  classical
  intro i s t
  have bound (z : G.Strat i) : purePay G τ i z ≤ G.bexpPay τ i := by
    have hv : G.IsBehavioral (G.bdeviate τ i (pureB G z)) := by
      intro j;by_cases hj : j=i
      · subst j;simpa [bdeviate] using pure_valid G z
      · simpa [bdeviate,hj] using ht j
    unfold purePay;rw [behavior_pay G hg hp _ hv];exact hn i _ (pure_valid G z)
  have norm : ∑ z, mass G (τ i) z = 1 := by
    unfold mass;rw [← Fintype.prod_sum];simp [fun J => (ht i J).2]
  have pos (z : G.Strat i) : 0 ≤ mass G (τ i) z := Finset.prod_nonneg fun J _ => (ht i J).1 _
  have avg := (average_pay G τ i).symm.trans (behavior_pay G hg hp τ ht i)
  have total : (∑ z, mass G (τ i) z * (G.bexpPay τ i - purePay G τ i z)) = 0 := by
    simp_rw [mul_sub];rw [Finset.sum_sub_distrib,← Finset.sum_mul,norm,one_mul,avg,sub_self]
  have hs := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => mul_nonneg (pos z) (sub_nonneg.mpr (bound z)))).mp total s (Finset.mem_univ _)
  have self : (∑ σ, ∑ v ∈ G.leaves, G.prodPlan τ σ * ind (σ i = s) * G.chanceProb v * G.util v i *
        ind (G.ProfCons σ v)) = mass G (τ i) s * purePay G τ i s := by
    rw [← pinPay G τ i s s]
    apply Finset.sum_congr rfl;intro σ _;by_cases h : σ i = s
    · have eq : G.deviate σ i s = σ := by rw [← h];exact Function.update_eq_self i σ
      rw [eq]
    · simp [ind,h]
  rw [pinPay,self]
  have h := mul_le_mul_of_nonneg_left (bound t) (pos s)
  linarith [show mass G (τ i) s * G.bexpPay τ i - mass G (τ i) s * purePay G τ i s = 0 by simpa [mul_sub] using hs]

theorem solution : FixpReciprocal.InFIXP anyNFCE := by
  obtain ⟨J,r,hJ,hr,hs⟩ := OptCorrEqEFG.theorem_5.1
  refine ⟨J,r,hJ,hr,?_⟩
  intro I
  obtain ⟨hl,hb,hsol⟩ := hs I
  refine ⟨hl,hb,?_⟩
  intro y hy
  obtain ⟨hτ,hn⟩ := hsol y hy
  exact ⟨hτ,prod_nfce I.1.toEFG I.2.2.2.2.1 I.2.2.2.2.2 _ hτ hn⟩
