-- Prove2me | solution 1 for HiddenCodeSampling.proposition_5_2
-- status  : ACCEPTED   (prove)
-- author  : @Soumik Ghosh
-- created : 2026-12-12T07:52:57.600815+00:00
-- url     : https://prove2.me/submissions/35444721-8fff-4fd9-b4f8-0ee15d88a0db

import Definitions.hex_3b.hex_6c.Def_HiddenCodeSampling_CoherentNoise
import Theorems.hex_91.hex_ff.Thm_HiddenCodeSampling_theorem_4_3


namespace HiddenCodeSampling.PhysicalGeometry
open scoped BigOperators
open Classical
noncomputable section

private def prev {L : ℕ} (a : Fin L) : Fin L := (finRotate L).symm a

private theorem next_eq {L : ℕ} (hL : 3 ≤ L) (a : Fin L) : succMod a = finRotate L a := by
  letI : NeZero L := ⟨by omega⟩
  rw [finRotate_apply]
  apply Fin.ext
  change (a.val+1)%L = (a.val + 1%L)%L
  rw [Nat.mod_eq_of_lt (by omega : 1<L)]

private theorem prev_next {L : ℕ} (hL : 3 ≤ L) (a : Fin L) : prev (succMod a) = a := by
  rw [prev,next_eq hL,Equiv.symm_apply_apply]

private theorem next_ne {L : ℕ} (hL : 3 ≤ L) (a : Fin L) : succMod a ≠ a := by
  intro eq
  have v := congrArg Fin.val eq
  change (a.val+1)%L = a.val at v
  by_cases h : a.val+1 < L
  · rw [Nat.mod_eq_of_lt h] at v; omega
  · rw [show a.val+1=L by omega, Nat.mod_self] at v; omega

private def faceEdges {L : ℕ} (f : TVertex L) : Finset (TEdge L) :=
  {(f.1,f.2,0), (f.1,succMod f.2,0), (f.1,f.2,1), (succMod f.1,f.2,1)}

private def starEdges {L : ℕ} (v : TVertex L) : Finset (TEdge L) :=
  {(v.1,v.2,0), (prev v.1,v.2,0), (v.1,v.2,1), (v.1,prev v.2,1)}

private theorem char_face {L : ℕ} (f : TVertex L) (e : TEdge L) :
    faceVec f e = if e ∈ faceEdges f then 1 else 0 := by
  classical
  simp [faceVec,faceEdges]

private theorem star_mem {L : ℕ} (hL : 3 ≤ L) {v : TVertex L} {e : TEdge L}
    (h : IsEndpoint v e) : e ∈ starEdges v := by
  rcases e with ⟨x,y,d⟩
  fin_cases d <;> rcases h with rfl | rfl <;>
    simp [starEdges, TEdge.src,TEdge.tgt,prev_next hL]

private theorem card_four {A : Type} [DecidableEq A] (a b c d : A) :
    ({a,b,c,d} : Finset A).card ≤ 4 := by
  have h1 := Finset.card_insert_le a ({b,c,d} : Finset A)
  have h2 := Finset.card_insert_le b ({c,d} : Finset A)
  have h3 := Finset.card_insert_le c ({d} : Finset A)
  simp only [Finset.card_singleton] at h3
  omega

theorem face_weight {L : ℕ} (hL : 3 ≤ L) (f : TVertex L) : wt (faceVec f) = 4 := by
  classical
  have mem : (Finset.univ.filter fun e => faceVec f e ≠ 0) = faceEdges f := by
    ext e; simp [char_face]
  unfold wt
  rw [mem]
  have x := next_ne hL f.1
  have y := next_ne hL f.2
  simp [faceEdges,x,y,Ne.symm x,Ne.symm y]

private theorem gate_cover {L : ℕ} (hL : 3 ≤ L) : gatePairs L ⊆
    (Finset.univ : Finset (TVertex L)).biUnion (fun v => (starEdges v).sym2 ∪ (faceEdges v).sym2) := by
  classical
  intro p hp
  have rule := (Finset.mem_filter.mp hp).2
  induction p using Sym2.inductionOn with
  | _ x y =>
    rcases rule.2 with ⟨v,hv⟩ | ⟨v,hv⟩
    · exact Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,Finset.mem_union_left _ <|
        Finset.mk_mem_sym2_iff.mpr ⟨star_mem hL (hv _ (Sym2.mem_mk_left _ _)),
          star_mem hL (hv _ (Sym2.mem_mk_right _ _))⟩⟩
    · have h (e) (he : e ∈ s(x,y)) : e ∈ faceEdges v := by
        have h1 := hv e he
        by_contra hn
        simp [char_face,hn] at h1
      exact Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,Finset.mem_union_right _ <|
        Finset.mk_mem_sym2_iff.mpr ⟨h _ (Sym2.mem_mk_left _ _),h _ (Sym2.mem_mk_right _ _)⟩⟩

theorem number_of_pairs {L : ℕ} (hL : 3 ≤ L) : (gatePairs L).card ≤ 20 * L^2 := by
  classical
  have bound (s : Finset (TEdge L)) (h : s.card ≤ 4) : s.sym2.card ≤ 10 := by
    rw [Finset.card_sym2]
    exact (Nat.choose_le_choose 2 (show s.card+1≤5 by omega)).trans (by decide)
  calc
    _ ≤ _ := Finset.card_le_card (gate_cover hL)
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _v : TVertex L, 20 := by
      apply Finset.sum_le_sum
      intro v _
      refine (Finset.card_union_le ..).trans ?_
      exact Nat.add_le_add (bound _ (card_four ..)) (bound _ (card_four ..))
    _ = _ := by simp [TVertex,Fintype.card_prod,pow_two]; omega


private theorem incidence_split {L : ℕ} (hL : 3 ≤ L) (v : TVertex L) (e : TEdge L) :
    incidence L v e = (if v = e.src then 1 else 0) + (if v = e.tgt then 1 else 0) := by
  classical
  have ne : e.src ≠ e.tgt := by
    intro h
    unfold TEdge.tgt at h
    split at h
    · exact next_ne hL e.1 (congrArg Prod.fst h).symm
    · exact next_ne hL e.2.1 (congrArg Prod.snd h).symm
  by_cases a : v = e.src <;> by_cases b : v = e.tgt <;> simp_all [incidence,IsEndpoint]

theorem face_cycle {L : ℕ} (hL : 3 ≤ L) (f : TVertex L) : faceVec f ∈ cycleCode L := by
  classical
  change (incidence L).mulVec (faceVec f) = 0
  funext v
  unfold Matrix.mulVec dotProduct
  simp only [char_face, mul_ite, mul_one, mul_zero,Pi.zero_apply]
  rw [←Finset.sum_filter]
  have filt : Finset.univ.filter (fun e => e ∈ faceEdges f) = faceEdges f := by ext; simp
  rw [filt]
  have x := next_ne hL f.1
  have y := next_ne hL f.2
  simp [faceEdges,Ne.symm x,Ne.symm y,incidence_split hL,TEdge.src,TEdge.tgt]
  ring_nf
  simp [show (2 : ZMod 2) = 0 by decide]
  by_cases a : v = (succMod f.1,f.2) <;> by_cases b : v = (f.1,succMod f.2) <;>
    simp [a,b,x,y,Ne.symm x,Ne.symm y,show (1 : ZMod 2) + 1 = 0 by decide]

theorem face_support {L : ℕ} (hL : 3 ≤ L) (e : TEdge L) :
    (Finset.univ.filter fun f => faceVec f e ≠ 0).card ≤ 3 := by
  classical
  let B : Finset (TVertex L) := {(e.1,e.2.1), (prev e.1,e.2.1), (e.1,prev e.2.1)}
  have sub : (Finset.univ.filter fun f => faceVec f e ≠ 0) ⊆ B := by
    intro f hf
    have hm : e ∈ faceEdges f := by
      by_contra h
      simpa [char_face,h] using (Finset.mem_filter.mp hf).2
    simp only [faceEdges,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> simp [B,prev_next hL]
  exact (Finset.card_le_card sub).trans Finset.card_le_three


/-- The negative sum of all face parities. -/
def faceScore {L : ℕ} (x : TEdge L → ZMod 2) : ℝ :=
  -∑ f : TVertex L, chi (dot (faceVec f) x)

theorem score_cut {L : ℕ} (hL : 3 ≤ L) (c x : TEdge L → ZMod 2) (hc : c ∈ cutSpace L) :
    faceScore (c+x) = faceScore x := by
  obtain ⟨a,ha⟩ := hc
  change (incidence L).transpose.mulVec a = c at ha
  unfold faceScore
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  have ker : (incidence L).mulVec (faceVec f) = 0 := face_cycle hL f
  change chi (faceVec f ⬝ᵥ (c+x)) = _
  rw [dotProduct_add, dotProduct_comm (faceVec f) c, ←ha,Matrix.mulVec_transpose,
    ←Matrix.dotProduct_mulVec,ker]
  simp [dot,dotProduct]

theorem score_single {L : ℕ} (hL : 3 ≤ L) (e : TEdge L) (x : TEdge L → ZMod 2) :
    |faceScore (Pi.single e 1+x) - faceScore x| ≤ 6 := by
  classical
  have row (f : TVertex L) :
      |chi (dot (faceVec f) (Pi.single e 1+x)) - chi (dot (faceVec f) x)| ≤
        if faceVec f e ≠ 0 then 2 else 0 := by
    change |chi (faceVec f ⬝ᵥ (Pi.single e 1+x)) - chi (faceVec f ⬝ᵥ x)| ≤ _
    rw [dotProduct_add,dotProduct_single,mul_one]
    by_cases h : faceVec f e = 0
    · simp [h]
    · simp only [h,ne_eq,not_false_eq_true,if_true]
      unfold chi
      split <;> split <;> norm_num
  have sumBound := Finset.sum_le_sum (s:=Finset.univ) (fun f _ => row f)
  have size := face_support hL e
  unfold faceScore
  rw [show ∀ a b : ℝ, -a - -b = -(a-b) by intros;ring, abs_neg,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans (sumBound.trans ?_)
  rw [←Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul]
  exact_mod_cast (show (Finset.univ.filter fun f => faceVec f e ≠ 0).card * 2 ≤ 6 by omega)

theorem score_pair {L : ℕ} (hL : 3 ≤ L) (s : Sym2 (TEdge L)) (hs : s ∈ gatePairs L)
    (x : TEdge L → ZMod 2) : |faceScore (pairVec s+x) - faceScore x| ≤ 12 := by
  classical
  induction s using Sym2.inductionOn with
  | _ p q =>
    have ne : p ≠ q := by
      have hh := (Finset.mem_filter.mp hs).2.1
      simpa using hh
    have pair : pairVec s(p,q) = Pi.single p 1 + Pi.single q 1 := by
      funext i
      by_cases hp : i=p <;> by_cases hq : i=q <;> simp_all [pairVec,Sym2.mem_iff,Pi.single_apply]
    rw [pair,add_assoc]
    have H := abs_sub_le (faceScore (Pi.single p 1+(Pi.single q 1+x)))
      (faceScore (Pi.single q 1+x)) (faceScore x)
    exact H.trans (by linarith [score_single hL p (Pi.single q 1+x),score_single hL q x])

end
end HiddenCodeSampling.PhysicalGeometry


namespace HiddenCodeSampling.PhysicalProposals
open scoped BigOperators
open Classical
noncomputable section

/-- Summing over all subsets of independent fault locations gives total mass one. -/
private theorem independent_choices {A : Type} [DecidableEq A] (s : Finset A) (a : A → ℝ) :
    (∑ t ∈ s.powerset, ∏ i ∈ s, if i ∈ t then Real.sin (a i)^2 else Real.cos (a i)^2) = 1 := by
  classical
  calc
    _ = ∑ t ∈ s.powerset, (∏ i ∈ t, Real.sin (a i)^2) *
        ∏ i ∈ s \ t, Real.cos (a i)^2 := by
      apply Finset.sum_congr rfl
      intro t ht
      have sub := Finset.mem_powerset.mp ht
      rw [← Finset.prod_sdiff sub, mul_comm]
      congr 1
      · apply Finset.prod_congr rfl; intro i hi; simp [hi]
      · apply Finset.prod_congr rfl; intro i hi; simp [(Finset.mem_sdiff.mp hi).2]
    _ = ∏ i ∈ s, (Real.sin (a i)^2 + Real.cos (a i)^2) := (Finset.prod_add _ _ _).symm
    _ = _ := by simp

theorem raw_nonnegative {L : ℕ} (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ) (x : TEdge L → ZMod 2) :
    0 ≤ pauliLaw α θ x := by
  unfold pauliLaw
  apply Finset.sum_nonneg
  intro F₁ _
  apply Finset.sum_nonneg
  intro F₂ _
  apply div_nonneg
  · apply mul_nonneg
    · unfold faultWeight
      apply mul_nonneg <;> apply Finset.prod_nonneg <;> intro i hi <;> split <;> positivity
    · unfold ind; split <;> norm_num
  · positivity

theorem raw_total {L : ℕ} (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ) :
    ∑ x, pauliLaw α θ x = 1 := by
  classical
  have hc : (0 : TEdge L → ZMod 2) ∈ cutWords L := by simp [cutWords]
  have pos : ((cutWords L).card : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,hc⟩)).ne'
  have translated (F₁ F₂) : (∑ x : TEdge L → ZMod 2, ind (x - faultVec F₁ F₂ ∈ cutSpace L)) =
      ((cutWords L).card : ℝ) := by
    let d := faultVec F₁ F₂
    have H := Equiv.sum_comp (Equiv.addRight (-d)) (fun x : TEdge L → ZMod 2 => ind (x ∈ cutSpace L))
    change (∑ x, ind (x + -d ∈ cutSpace L)) = _ at H
    simpa [sub_eq_add_neg, d,ind,Finset.sum_boole,cutWords] using H
  unfold pauliLaw
  rw [Finset.sum_comm]
  calc
    _ = ∑ F₁ ∈ (Finset.univ : Finset (TEdge L)).powerset, ∑ F₂ ∈ (gatePairs L).powerset,
        faultWeight α θ F₁ F₂ := by
      apply Finset.sum_congr rfl
      intro F₁ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro F₂ _
      rw [←Finset.sum_div,←Finset.mul_sum,translated]
      field_simp
    _ = _ := by
      simp only [faultWeight,← Finset.mul_sum,independent_choices,mul_one]

private theorem iid_marginal {X J : Type} [Fintype X] [Fintype J] [DecidableEq J]
    (p : X → ℝ) (norm : ∑ x, p x = 1) (f : X → ℝ) (i : J) :
    (∑ u : J → X, (∏ j, p (u j)) * f (u i)) = ∑ x, p x * f x := by
  classical
  let row (j : J) (x : X) := p x * (if j = i then f x else 1)
  have ex (u : J → X) : (∏ j, row j (u j)) = (∏ j, p (u j)) * f (u i) := by
    unfold row
    rw [Finset.prod_mul_distrib]
    simp
  simp_rw [←ex]
  rw [← Fintype.prod_sum]
  have rowSum (j : J) : (∑ x, row j x) = if j=i then ∑ x, p x * f x else 1 := by
    by_cases h : j=i <;> simp [h,row,norm]
  simp_rw [rowSum]
  simp

/-- A batch chosen with arbitrary repetitions from a pool cannot pass when every
pool point fails a common necessary test. -/
theorem pool_union_bound {L : ℕ} (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ) (W T : ℕ)
    (τ : ℝ) (bad : (TEdge L → ZMod 2) → Prop)
    (witness : ∀ (pool : Fin T → TEdge L → ZMod 2) (l : List (Fin T)),
      l ≠ [] → MeanTestSW α θ W τ (l.map pool) → ∃ j, bad (pool j)) :
    poolPassProb α θ W τ T ≤ (T : ℝ) * ∑ x, pauliLaw α θ x * ind (bad x) := by
  classical
  have hind (x : TEdge L → ZMod 2) : 0 ≤ ind (bad x) := by unfold ind; split <;> norm_num
  have point (pool : Fin T → TEdge L → ZMod 2) :
      ind (∃ l : List (Fin T), l ≠ [] ∧ MeanTestSW α θ W τ (l.map pool)) ≤
        ∑ j : Fin T, ind (bad (pool j)) := by
    by_cases h : ∃ l : List (Fin T), l ≠ [] ∧ MeanTestSW α θ W τ (l.map pool)
    · obtain ⟨l,hl,hr⟩ := h
      obtain ⟨j,hj⟩ := witness pool l hl hr
      have le := Finset.single_le_sum (s:=Finset.univ) (f:=fun i => ind (bad (pool i)))
        (fun i _ => hind (pool i)) (Finset.mem_univ j)
      simpa [ind,hj,show ∃ l : List (Fin T), l ≠ [] ∧ MeanTestSW α θ W τ (l.map pool) from ⟨l,hl,hr⟩] using le
    · rw [show ind (∃ l : List (Fin T), l ≠ [] ∧ MeanTestSW α θ W τ (l.map pool))=0 by simp [ind,h]]
      exact Finset.sum_nonneg fun j _ => hind _
  unfold poolPassProb
  calc
    _ ≤ ∑ pool : Fin T → TEdge L → ZMod 2, (∏ i, pauliLaw α θ (pool i)) *
        ∑ j : Fin T, ind (bad (pool j)) := by
      apply Finset.sum_le_sum
      intro pool _
      exact mul_le_mul_of_nonneg_left (point pool) (Finset.prod_nonneg fun _ _ => raw_nonnegative α θ _)
    _ = _ := by
      conv_lhs => simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      calc
        _ = ∑ _j : Fin T, ∑ x, pauliLaw α θ x * ind (bad x) :=
          Finset.sum_congr rfl fun j _ => iid_marginal _ (raw_total α θ) (fun x => ind (bad x)) j
        _ = _ := by simp
end
end HiddenCodeSampling.PhysicalProposals

namespace HiddenCodeSampling.PhysicalProposals
open scoped BigOperators
open Classical
noncomputable section

/-- Cut-invariant observables have the same expectation when the uniform
initial cut is removed. -/
theorem remove_cut {L : ℕ} (f : (TEdge L → ZMod 2) → ℝ)
    (inv : ∀ c ∈ cutSpace L, ∀ x, f (c+x) = f x)
    (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ) :
    (∑ x, pauliLaw α θ x * f x) =
      ∑ F₁ ∈ (Finset.univ : Finset (TEdge L)).powerset, ∑ F₂ ∈ (gatePairs L).powerset,
        faultWeight α θ F₁ F₂ * f (faultVec F₁ F₂) := by
  classical
  have hc : (0 : TEdge L → ZMod 2) ∈ cutWords L := by simp [cutWords]
  have pos : ((cutWords L).card : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,hc⟩)).ne'
  unfold pauliLaw
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro F₁ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro F₂ _
  let a := faultWeight α θ F₁ F₂
  let d := faultVec F₁ F₂
  let K : ℝ := (cutWords L).card
  change (∑ x, a * ind (x-d ∈ cutSpace L)/K * f x) = a * f d
  rw [← Equiv.sum_comp (Equiv.addRight d)]
  have row (c : TEdge L → ZMod 2) :
      a * ind ((Equiv.addRight d c)-d ∈ cutSpace L)/K * f (Equiv.addRight d c) =
        if c ∈ cutWords L then a/K * f d else 0 := by
    change a * ind (c+d-d ∈ cutSpace L)/K * f (c+d) = _
    by_cases h : c ∈ cutSpace L <;> simp [h,cutWords,ind,inv]
  simp_rw [row]
  rw [←Finset.sum_filter]
  simp [K,pos]
  field_simp [pos]

end
end HiddenCodeSampling.PhysicalProposals


namespace HiddenCodeSampling.PhysicalCoins
open scoped BigOperators
noncomputable section
structure Coin (G : Type) where
  mask : G
  angle : ℝ
variable {G : Type} [AddCommGroup G]

/-- Expectation over the Pauli coins, starting at the raw X-readout word `x`. -/
def coinMean (f : G → ℝ) : List (Coin G) → G → ℝ
  | [], x => f x
  | g :: gs, x => Real.cos g.angle ^ 2 * coinMean f gs x +
      Real.sin g.angle ^ 2 * coinMean f gs (HAdd.hAdd g.mask x)

private theorem cos_sin (x : ℝ) : Real.cos x ^ 2 + Real.sin x ^ 2 = 1 := by
  linarith [Real.sin_sq_add_cos_sq x]

private theorem commute (a b x : G) :
    HAdd.hAdd a (HAdd.hAdd b x) = HAdd.hAdd b (HAdd.hAdd a x) := by
  exact add_left_comm _ _ _

private theorem coinMean_lip (f : G → ℝ) (a : G) (d : ℝ)
    (h : ∀ x, |f (HAdd.hAdd a x) - f x| ≤ d) (gs : List (Coin G)) (x : G) :
    |coinMean f gs (HAdd.hAdd a x) - coinMean f gs x| ≤ d := by
  induction gs generalizing x with
  | nil => exact h x
  | cons g gs ih =>
    simp only [coinMean, commute g.mask a x]
    rw [show ∀ c s u v y z : ℝ, c*u+s*v-(c*y+s*z)=c*(u-y)+s*(v-z) by intros;ring]
    refine (abs_add_le ..).trans ?_
    simp only [abs_mul,abs_of_nonneg (sq_nonneg (Real.cos g.angle)),abs_of_nonneg (sq_nonneg (Real.sin g.angle))]
    calc _ ≤ Real.cos g.angle ^ 2 * d + Real.sin g.angle ^ 2 * d := by gcongr <;> apply ih
         _ = d := by rw [←add_mul,cos_sin,one_mul]

private theorem shifted_exp (x h : ℝ) (hx : |x|≤h) (hh : h≤1) :
    Real.exp x ≤ 1+x+h^2 := by
  have e := Real.abs_exp_sub_one_sub_id_le (x:=x) (hx.trans hh)
  have u : x^2≤h^2 := by simpa using (sq_le_sq₀ (abs_nonneg x) ((abs_nonneg x).trans hx)).mpr hx
  linarith [le_abs_self (Real.exp x-1-x)]

/-- Moment-generating function bound for independent Pauli coins. Gates may overlap arbitrarily. -/
theorem coin_mgf (f : G → ℝ) (gs : List (Coin G)) (t d : ℝ)
    (ht : 0≤t) (_hd : 0≤d) (htd : t*d≤1)
    (hlip : ∀ g∈gs, ∀ x, |f (HAdd.hAdd g.mask x)-f x|≤d) (x : G) :
    coinMean (fun y => Real.exp (t*f y)) gs x ≤
      Real.exp (t*coinMean f gs x + gs.length*(t*d)^2) := by
  induction gs generalizing x with
  | nil => simp [coinMean]
  | cons g gs ih =>
    let a := coinMean f gs x
    let b := coinMean f gs (HAdd.hAdd g.mask x)
    let c := Real.cos g.angle ^ 2
    let s := Real.sin g.angle ^ 2
    let m := c*a+s*b
    let K : ℝ := gs.length*(t*d)^2
    have hc : 0≤c := sq_nonneg _
    have hs : 0 ≤ s := sq_nonneg _
    have hcs : c+s=1 := cos_sin _
    have differ : |b-a|≤d := coinMean_lip f _ d (hlip g (by simp)) gs x
    have ca : |t*(a-m)|≤t*d := by
      have eq : a-m = -(s*(b-a)) := by dsimp [m];nlinarith only [congrArg (· * a) hcs]
      rw [eq,abs_mul,abs_neg,abs_mul,abs_of_nonneg ht,abs_of_nonneg hs]
      gcongr; exact (mul_le_mul_of_nonneg_right (show s ≤ 1 by linarith) (abs_nonneg _)).trans (by simpa using differ)
    have cb : |t*(b-m)|≤t*d := by
      have eq : b-m = c*(b-a) := by dsimp [m];nlinarith only [congrArg (· * b) hcs]
      rw [eq,abs_mul,abs_mul,abs_of_nonneg ht,abs_of_nonneg hc]
      gcongr; exact (mul_le_mul_of_nonneg_right (show c≤1 by linarith) (abs_nonneg _)).trans (by simpa using differ)
    have sum_bound : c*Real.exp (t*(a-m))+s*Real.exp (t*(b-m)) ≤ Real.exp ((t*d)^2) := by
      calc _ ≤ c*(1+t*(a-m)+(t*d)^2)+s*(1+t*(b-m)+(t*d)^2) := by
                  gcongr <;> apply shifted_exp <;> assumption
           _ = 1+(t*d)^2 := by
                calc _ = (c+s)*(1+(t*d)^2) + t*(c*a+s*b-(c+s)*m) := by ring
                     _ = _ := by rw [hcs]; simp [m]
           _ ≤ _ := Real.add_one_le_exp _ |> (by simpa [add_comm] using ·)
    have sub := fun x' => ih (fun j hj => hlip j (by simp [hj])) x'
    change c * _ + s * _ ≤ Real.exp (t*m + ((g::gs).length:ℝ)*(t*d)^2)
    calc _ ≤ c*Real.exp (t*a+K)+s*Real.exp (t*b+K) := by gcongr <;> apply sub
         _ = Real.exp (t*m+K)*(c*Real.exp (t*(a-m))+s*Real.exp (t*(b-m))) := by
              rw [mul_add]; simp only [←mul_left_comm c,←mul_left_comm s]
              have E y : Real.exp (t*y+K)=Real.exp (t*m+K)*Real.exp (t*(y-m)) := by rw [←Real.exp_add]; congr 1; ring
              rw [E a,E b]
         _ ≤ Real.exp (t*m+K)*Real.exp ((t*d)^2) := mul_le_mul_of_nonneg_left sum_bound (Real.exp_pos _).le
         _ = _ := by rw [←Real.exp_add];simp only [List.length_cons,Nat.cast_add,Nat.cast_one];dsimp [K];congr 1;ring

private theorem coinMean_mono {f h : G → ℝ} (fh : ∀ x, f x ≤ h x)
    (gs : List (Coin G)) (x : G) : coinMean f gs x ≤ coinMean h gs x := by
  induction gs generalizing x with
  | nil => exact fh x
  | cons g gs ih => simp only [coinMean];gcongr <;> apply ih

private theorem coinMean_mul (a : ℝ) (f : G → ℝ) (gs : List (Coin G)) (x : G) :
    coinMean (fun x => a*f x) gs x = a*coinMean f gs x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih => simp only [coinMean,ih];ring


private theorem mean_append (f : G → ℝ) (gs hs : List (Coin G)) (x : G) :
    coinMean f (gs ++ hs) x = coinMean (coinMean f hs) gs x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append, coinMean, ih]

private def weight {I : Type} [DecidableEq I] (s t : Finset I) (a : I → ℝ) : ℝ :=
  ∏ i ∈ s, if i ∈ t then Real.sin (a i)^2 else Real.cos (a i)^2

private theorem mean_sum {I : Type} [DecidableEq I] (mask : I → G) (a : I → ℝ)
    (f : G → ℝ) (l : List I) (nd : l.Nodup) (x : G) :
    coinMean f (l.map fun i => ⟨mask i,a i⟩) x =
      ∑ t ∈ l.toFinset.powerset, weight l.toFinset t a * f ((∑ i ∈ t, mask i) + x) := by
  classical
  induction l generalizing x with
  | nil => simp [coinMean,weight]
  | cons i l ih =>
    have ne : i ∉ l.toFinset := by simpa using (List.nodup_cons.mp nd).1
    have nd' := (List.nodup_cons.mp nd).2
    rw [List.map_cons,coinMean,List.toFinset_cons,Finset.sum_powerset_insert ne,
      ih nd',ih nd',Finset.mul_sum,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro t ht
      have h : i ∉ t := fun mem => ne ((Finset.mem_powerset.mp ht) mem)
      simp [weight,ne,h,mul_assoc]
    · apply Finset.sum_congr rfl
      intro t ht
      have h : i ∉ t := fun mem => ne ((Finset.mem_powerset.mp ht) mem)
      have rest : (∏ j ∈ l.toFinset,
            if j ∈ insert i t then Real.sin (a j)^2 else Real.cos (a j)^2) = weight l.toFinset t a := by
        apply Finset.prod_congr rfl
        intro j hj
        have d : j ≠ i := fun e => ne (e ▸ hj)
        simp [d]
      simp only [weight,Finset.prod_insert ne,Finset.mem_insert_self,if_true,
        Finset.sum_insert h,rest,mul_assoc]
      congr 2
      abel

theorem expectation_over_faults {L : ℕ} (f : (TEdge L → ZMod 2) → ℝ)
    (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ) :
    let a := (Finset.univ : Finset (TEdge L)).toList.map
      (fun p => (⟨Pi.single p 1,betaAngle α θ p⟩ : Coin (TEdge L → ZMod 2)))
    let b := (gatePairs L).toList.map
      (fun s => (⟨pairVec s,gammaAngle θ s⟩ : Coin (TEdge L → ZMod 2)))
    coinMean f (a ++ b) 0 =
      ∑ F₁ ∈ (Finset.univ : Finset (TEdge L)).powerset, ∑ F₂ ∈ (gatePairs L).powerset,
        faultWeight α θ F₁ F₂ * f (faultVec F₁ F₂) := by
  classical
  dsimp only
  rw [mean_append,mean_sum _ _ _ _ (Finset.nodup_toList _),Finset.toList_toFinset]
  apply Finset.sum_congr rfl
  intro F₁ _
  rw [mean_sum _ _ _ _ (Finset.nodup_toList _),Finset.toList_toFinset,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro F₂ _
  simp [weight,faultWeight,faultVec,add_comm,mul_assoc]

end
end HiddenCodeSampling.PhysicalCoins


namespace HiddenCodeSampling.PhysicalProof
open scoped BigOperators
open PhysicalProposals PhysicalCoins PhysicalGeometry
open Classical
noncomputable section

private def schedule {L : ℕ} (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ) :=
  (Finset.univ : Finset (TEdge L)).toList.map
    (fun p => (⟨Pi.single p 1,betaAngle α θ p⟩ : Coin (TEdge L → ZMod 2))) ++
  (gatePairs L).toList.map
    (fun s => (⟨pairVec s,gammaAngle θ s⟩ : Coin (TEdge L → ZMod 2)))

private theorem mean_raw {L : ℕ} (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ)
    (f : (TEdge L → ZMod 2) → ℝ) (inv : ∀ c ∈ cutSpace L, ∀ x, f (c+x) = f x) :
    (∑ x, pauliLaw α θ x * f x) = coinMean f (schedule α θ) 0 :=
  (remove_cut f inv α θ).trans (expectation_over_faults f α θ).symm

private theorem score_tail {L : ℕ} (hL : 3 ≤ L) (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ)
    (ε : ℝ) (pos : 0 < ε) (small : ε ≤ 1) :
    let m := ∑ x, pauliLaw α θ x * faceScore x
    (∑ x, pauliLaw α θ x * ind (m+(L:ℝ)^2*ε^2/8 ≤ faceScore x)) ≤
      Real.exp (-(1/4000000 * (2*(L:ℝ)^2)*ε^4)) := by
  classical
  let gs := schedule α θ
  let m := coinMean faceScore gs 0
  let u := (L:ℝ)^2*ε^2/8
  let t := ε^2/65536
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ts : t*12 ≤ 1 := by dsimp [t]; nlinarith [mul_self_le_mul_self pos.le small]
  have lip (g : Coin (TEdge L → ZMod 2)) (hg : g ∈ gs) (x : TEdge L → ZMod 2) :
      |faceScore (g.mask + x) - faceScore x| ≤ 12 := by
    rcases List.mem_append.mp hg with h | h
    · obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
      exact (score_single hL p x).trans (by norm_num)
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
      exact score_pair hL s (Finset.mem_toList.mp hs) x
  have hlen : (gs.length:ℝ) ≤ 22*(L:ℝ)^2 := by
    have H := number_of_pairs hL
    dsimp [gs,schedule]; simp only [List.length_append,List.length_map,Finset.length_toList,
      Finset.card_univ,TEdge,Fintype.card_prod,Fintype.card_fin]
    exact_mod_cast (show L*(L*2) + (gatePairs L).card ≤ 22*L^2 by nlinarith)
  have ex (x : TEdge L → ZMod 2) :
      ind (m+u ≤ faceScore x) ≤ Real.exp (-(t*(m+u))) * Real.exp (t*faceScore x) := by
    rw [←Real.exp_add]
    by_cases h : m+u ≤ faceScore x
    · simp only [ind,h,if_true,Real.one_le_exp_iff]
      nlinarith [mul_nonneg ht (sub_nonneg.mpr h)]
    · simp [ind,h,(Real.exp_pos _).le]
  simp only [mean_raw α θ _ (fun c hc x => score_cut hL c x hc)]
  change (∑ x, pauliLaw α θ x * ind (m+u ≤ faceScore x)) ≤ _
  rw [mean_raw α θ (fun x => ind (m+u≤faceScore x)) (by intro c hc x; rw [score_cut hL c x hc])]
  calc
    _ ≤ _ := coinMean_mono ex gs 0
    _ = _ := coinMean_mul _ _ gs 0
    _ ≤ Real.exp (-(t*(m+u))) * Real.exp (t*m + gs.length*(t*12)^2) :=
      mul_le_mul_of_nonneg_left (coin_mgf _ _ t 12 ht (by norm_num) ts lip _) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      have H := mul_le_mul_of_nonneg_right hlen (sq_nonneg (t*12))
      dsimp [u,t] at *
      nlinarith only [H, mul_nonneg (sq_nonneg (L:ℝ)) (by positivity : 0 ≤ ε^4)]

private theorem face_expectation {L : ℕ} (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ) :
    (∑ x, pauliLaw α θ x * faceScore x) = - ∑ f : TVertex L, pauliMean α θ (faceVec f) := by
  classical
  simp only [faceScore,mul_neg,Finset.sum_neg_distrib,Finset.mul_sum,pauliMean]
  rw [Finset.sum_comm]

private theorem proposal_witness {L W T : ℕ} (hL : 3 ≤ L) (hW : 4 ≤ W)
    (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ) (ε τ : ℝ) (tol : τ ≤ ε^2/8)
    (gap : ∀ f : TVertex L, ε^2/4 ≤ pauliMean α θ (faceVec f) - cohMean α θ (faceVec f))
    (pool : Fin T → TEdge L → ZMod 2) (l : List (Fin T)) (hl : l ≠ [])
    (passed : MeanTestSW α θ W τ (l.map pool)) :
    ∃ j, (∑ x, pauliLaw α θ x * faceScore x) + (L:ℝ)^2 * ε^2/8 ≤ faceScore (pool j) := by
  classical
  let M := (l.length : ℝ)
  have pos : 0 < M := by dsimp [M]; exact_mod_cast List.length_pos_iff.mpr hl
  have single (f : TVertex L) :
      (∑ i : Fin l.length, chi (dot (faceVec f) (pool (l.get i)))) ≤
        M*(pauliMean α θ (faceVec f)-ε^2/8) := by
    have w := face_weight hL f
    have P := (abs_le.mp (passed _ ⟨face_cycle hL f,by omega,by omega⟩)).2
    have sum_id : listMean (l.map pool) (faceVec f) =
        (∑ i : Fin l.length, chi (dot (faceVec f) (pool (l.get i))))/M := by
      unfold listMean
      simp only [List.length_map,List.map_map]
      congr 1
      let g := fun j : Fin T => chi (dot (faceVec f) (pool j))
      change (l.map g).sum = _
      have H : l.map g = List.ofFn (fun i : Fin l.length => g (l.get i)) := by
        apply List.ext_getElem <;> simp
      rw [H,List.sum_ofFn]
    rw [sum_id] at P
    apply (div_le_iff₀' pos).mp
    linarith only [P,gap f,tol]
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun f _ => single f)
  rw [Finset.sum_comm,←Finset.mul_sum, Finset.sum_sub_distrib] at total
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,TVertex,Fintype.card_prod,
    Fintype.card_fin,Nat.cast_mul] at total
  by_contra! no
  have strict : (∑ i : Fin l.length, faceScore (pool (l.get i))) <
      ∑ _i : Fin l.length, ((∑ x, pauliLaw α θ x * faceScore x)+(L:ℝ)^2*ε^2/8) := by
    haveI : Nonempty (Fin l.length) := ⟨⟨0,List.length_pos_iff.mpr hl⟩⟩
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => no (l.get i))
  rw [face_expectation] at strict
  simp only [faceScore,Finset.sum_neg_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at strict
  change _ < M * _ at strict
  nlinarith only [strict,total]

end
end HiddenCodeSampling.PhysicalProof

open HiddenCodeSampling HiddenCodeSampling.PhysicalGeometry HiddenCodeSampling.PhysicalProof HiddenCodeSampling.PhysicalProposals

theorem solution :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ W : ℕ, 4 ≤ W → ∀ τ : ℝ, τ ≤ ε ^ 2 / 8 →
        ∀ L : ℕ, 3 ≤ L → ∀ (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ), AngleConditions ε α θ →
          ∀ T : ℕ,
            poolPassProb α θ W τ T ≤ (T : ℝ) * Real.exp (-(c * (2 * (L : ℝ) ^ 2) * ε ^ 4)) ∧
            ∀ p₀ : ℝ, 0 < p₀ → p₀ ≤ poolPassProb α θ W τ T →
              p₀ * Real.exp (c * (2 * (L : ℝ) ^ 2) * ε ^ 4) ≤ (T : ℝ) := by
  classical
  obtain ⟨e₀,he₀,hgap⟩ := theorem_4_3 4
  refine ⟨min e₀ 1,lt_min he₀ (by norm_num),1/4000000,by norm_num,?_⟩
  intro ε he hsmall W hW τ hτ L hL α θ hθ T
  have E := le_min_iff.mp hsmall
  have gap (f : TVertex L) : ε^2/4 ≤ pauliMean α θ (faceVec f)-cohMean α θ (faceVec f) := by
    have wt := face_weight hL f
    apply hgap ε he E.1 L hL α θ hθ (faceVec f) ⟨face_cycle hL f,by omega,by omega⟩
    rw [wt]
    nlinarith
  let m := (∑ x, pauliLaw α θ x * faceScore x)
  let rare := fun x : TEdge L → ZMod 2 => m+(L:ℝ)^2*ε^2/8 ≤ faceScore x
  have W := pool_union_bound α θ W T τ rare (fun pool l ne P => proposal_witness hL hW α θ ε τ hτ gap pool l ne P)
  have tail := score_tail hL α θ ε he E.2
  have upper := W.trans (mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg T))
  refine ⟨upper,?_⟩
  intro p hp hpass
  rw [Real.exp_neg,←div_eq_mul_inv] at upper
  exact (le_div_iff₀ (Real.exp_pos _)).mp (hpass.trans upper)
