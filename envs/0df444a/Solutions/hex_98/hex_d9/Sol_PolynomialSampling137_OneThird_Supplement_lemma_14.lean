-- Prove2me | solution 1 for PolynomialSampling137.OneThird.Supplement.lemma_14
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-19T08:27:59.463702+00:00
-- url     : https://prove2.me/submissions/8913d905-ccc8-466b-803a-dc80ca7d588f

import Definitions.hex_69.hex_56.Def_PolynomialSampling137_OneThird_AffineCubes
import Definitions.hex_14.hex_a2.Def_PolynomialSampling137_OneThird_Supplement_FlatSources

noncomputable section
open PolynomialSampling137.OneThird Finset Real
namespace Amplify89
open scoped ENNReal
abbrev B := ZMod 2
lemma bits (x : B) : x = 0 ∨ x = 1 := by revert x; decide
variable {s n t : ℕ} {p : ℝ}
variable {A D : Type} [Fintype A] [Fintype D]
lemma swap (g : A → D → ℝ) :
    uniformAverage (fun a => uniformAverage (g a)) =
      uniformAverage (fun d => uniformAverage (fun a => g a d)) := by
  unfold uniformAverage
  rw [← sum_div,← sum_div,sum_comm,div_right_comm]
lemma avmono {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : uniformAverage f ≤ uniformAverage g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun a _ => h a)) (by positivity)
lemma avconst [Nonempty A] (r : ℝ) : uniformAverage (fun _ : A => r) = r := by
  simp [uniformAverage,mul_div_cancel_left₀, Fintype.card_ne_zero]
lemma avsum (g : A → D → ℝ) :
    uniformAverage (fun x => ∑ i, g x i) = ∑ i, uniformAverage (fun x => g x i) := by
  unfold uniformAverage
  rw [sum_comm,sum_div]
lemma avmul (g : A → ℝ) (k : ℝ) : uniformAverage (fun x => k * g x) = k * uniformAverage g := by
  unfold uniformAverage
  rw [← mul_sum,mul_div_assoc]
lemma avpair (g : A × D → ℝ) :
    uniformAverage g = uniformAverage (fun x => uniformAverage (fun y => g (x,y))) := by
  unfold uniformAverage
  rw [Fintype.sum_prod_type, Fintype.card_prod,Nat.cast_mul,← sum_div]
  ring
lemma uniform [AddCommGroup A] [AddCommGroup D] (L : A → D)
    (hL : ∀ a b, L (a+b) = L a + L b) (hs : Function.Surjective L) (g : D → ℝ) :
    uniformAverage (fun a => g (L a)) = uniformAverage g := by
  have h (d : D) : uniformAverage (fun a => g (L a + d)) = uniformAverage (fun a => g (L a)) := by
    obtain ⟨c,rfl⟩ := hs d
    unfold uniformAverage
    congr 1
    exact Fintype.sum_equiv (Equiv.addRight c) _ _ (fun a => by simp [hL])
  have e (a : A) : uniformAverage (fun d => g (L a + d)) = uniformAverage g := by
    unfold uniformAverage
    congr 1
    exact Fintype.sum_equiv (Equiv.addLeft (L a)) _ _ (fun _ => rfl)
  have H := swap (fun d a => g (L a + d))
  simpa only [h,e,avconst] using H

abbrev Params (s t : ℕ) := Word s × (Fin t → Word s)
def V (v : Word t) (a : Params s t) := cubeVertex a.1 a.2 v
lemma linearV (v : Word t) (a b : Params s t) : V v (a+b) = V v a + V v b := by
  funext i
  simp [V,cubeVertex,mul_add,sum_add_distrib]
  abel
lemma singleV (v : Word t) (g : Word s → ℝ) :
    uniformAverage (fun a : Params s t => g (V v a)) = uniformAverage g := by
  apply uniform _ (linearV v)
  intro x
  exact ⟨(x,0),by funext k; simp [V,cubeVertex]⟩

lemma doubleV (v w : Word t) (h : v ≠ w) (g : Word s → Word s → ℝ) :
    uniformAverage (fun a : Params s t => g (V v a) (V w a)) =
      uniformAverage (fun x => uniformAverage (g x)) := by
  let L := fun a : Params s t => (V v a,V w a)
  have hs : Function.Surjective L := by
    rintro ⟨x,y⟩
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    let dir := fun i : Fin t => if i = j then y-x else (0:Word s)
    have e (b : Word s) (u : Word t) (k : Fin s) :
        V u (b,dir) k = b k + u j * (y k - x k) := by
      unfold V cubeVertex
      rw [sum_eq_single j]
      · simp [dir]
      · intro i _ hi; simp [dir,hi]
      · simp
    have neg (a b : B) : a + (b-a) = b := by abel
    have neg' (a b : B) : b + (b-a) = a := by
      revert a b; decide
    rcases bits (v j) with hv|hv <;> rcases bits (w j) with hw|hw
    · exact (hj (hv.trans hw.symm)).elim
    · exact ⟨(x,dir),Prod.ext (by funext k; simp [L,e,hv]) (by funext k; simp [L,e,hw,neg])⟩
    · exact ⟨(y,dir),Prod.ext (by funext k; simp [L,e,hv,neg']) (by funext k; simp [L,e,hw])⟩
    · exact (hj (hv.trans hw.symm)).elim
  exact (uniform L (fun a b => Prod.ext (linearV _ _ _) (linearV _ _ _)) hs
    (fun z => g z.1 z.2)).trans (avpair _)

lemma squareAv [Nonempty A] (g : A → ℝ) :
    (uniformAverage g)^2 ≤ uniformAverage (fun a => g a ^ 2) := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset A) (fun _ => (1:ℝ)) g
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  unfold uniformAverage
  field_simp
  nlinarith

end Amplify89
open PolynomialSampling137.OneThird Finset
namespace Restrict91
open MvPolynomial
abbrev F := ZMod 2
variable {s n t d r : ℕ}

lemma reduce (P : MvPolynomial (Fin t) F) (hP : P.totalDegree ≤ d) :
    DegreeLE d (fun x => eval x P) := by
  classical
  let cut := fun m : Fin t →₀ ℕ => Finsupp.mapRange (fun e => min e 1) (by simp) m
  let G := fun m => monomial (cut m) (coeff m P)
  refine ⟨∑ m ∈ P.support, G m, ?_, ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro m hm
    unfold G
    rw [totalDegree_monomial _ (mem_support_iff.mp hm)]
    have h : cut m ≤ m := fun i => by simp [cut]
    exact (Finsupp.degree_mono h).trans ((Finset.le_sup (f:=fun m : Fin t →₀ ℕ => m.sum fun _ e => e) hm).trans hP)
  · intro m hm i
    obtain ⟨l,hl,he⟩ := mem_biUnion.mp (support_sum hm)
    simp only [G,support_monomial,if_neg (mem_support_iff.mp hl),mem_singleton] at he
    simp [he,cut]
  · intro x
    dsimp only
    conv_rhs => rw [P.as_sum]
    rw [map_sum,map_sum]
    apply sum_congr rfl
    intro m _
    unfold G
    rw [eval_monomial,eval_monomial]
    congr 1
    rw [Finsupp.prod_of_support_subset _ (subset_univ _) _ (by simp),
      Finsupp.prod_of_support_subset m (subset_univ _) _ (by simp)]
    apply prod_congr rfl
    intro i _
    rcases Amplify89.bits (x i) with h|h
    · by_cases he : m i = 0
      · simp [cut,h,he]
      · simp [cut,h,zero_pow he,min_eq_right (show 1 ≤ m i by omega)]
    · simp [h]

lemma restrictDegree (f : Word s → F) (hf : DegreeLE d f)
    (x : Word s) (h : Fin t → Word s) : DegreeLE d (fun v => f (cubeVertex x h v)) := by
  classical
  obtain ⟨P,hP,_,he⟩ := hf
  let L := fun i : Fin s => C (x i) + ∑ j : Fin t, X j * C (h j i)
  have hL (i) : (L i).totalDegree ≤ 1 := by
    apply (totalDegree_add _ _).trans
    refine max_le (by simp) (totalDegree_finsetSum_le ?_)
    intro j _
    exact (totalDegree_mul _ _).trans (by simp)
  let G := fun m : Fin s →₀ ℕ => C (coeff m P) * ∏ i ∈ m.support, L i ^ m i
  have hd : (∑ m ∈ P.support, G m).totalDegree ≤ d := by
    apply totalDegree_finsetSum_le
    intro m hm
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    apply (totalDegree_finsetProd _ _).trans
    apply le_trans _ ((Finset.le_sup (f:=fun m : Fin s →₀ ℕ => m.sum fun _ e => e) hm).trans hP)
    apply sum_le_sum
    intro i _
    exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hL i))
  have e : (fun v => f (cubeVertex x h v)) = fun v => eval v (∑ m ∈ P.support, G m) := by
    funext v
    rw [← he]
    conv_lhs => rw [P.as_sum]
    rw [map_sum,map_sum]
    apply sum_congr rfl
    intro m _
    simp [G,eval_monomial,Finsupp.prod,L,cubeVertex]
  rw [e]
  exact reduce _ hd

end Restrict91
open PolynomialSampling137.OneThird.Supplement Amplify89
namespace Occupancy92
variable {k d a s n : ℕ}
def ball (k d : ℕ) : Finset (Finset (Fin k)) :=
  (range (min k d + 1)).biUnion (fun j => powersetCard j (univ : Finset (Fin k)))

lemma size : (ball k d).card = MonomialCount k d := by
  unfold ball MonomialCount
  rw [card_biUnion]
  · simp [card_powersetCard]
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro S hi hj
  exact hij ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)

lemma memBall (u : Finset (Fin a)) (h : u.card ≤ d) : u ∈ ball a d := by
  refine mem_biUnion.mpr ⟨u.card, mem_range.mpr (Nat.lt_succ_of_le (le_min ?_ h)),
    mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩
  simpa using card_le_univ u

def features (d : ℕ) (v : Word a) : (ball a d) → B := fun U => ∏ i ∈ U.val, v i

open MvPolynomial in
lemma coord {ι : Type} [Fintype ι] (x : ι → Word a) (c : ι → B)
    (hc : ∑ i, c i • features d (x i) = 0)
    (g : Word a → B) (hg : DegreeLE d g) : ∑ i, c i * g (x i) = 0 := by
  obtain ⟨P,hP,hml,he⟩ := hg
  have he' (i) : g (x i) = ∑ m ∈ P.support, coeff m P * (∏ j ∈ m.support, x i j) := by
    rw [← he]
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    apply sum_congr rfl
    intro m hm
    rw [eval_monomial]
    congr 1
    apply prod_congr rfl
    intro j hj
    have hp := Finsupp.mem_support_iff.mp hj
    have hle := hml m hm j
    rw [show m j = 1 by omega]; exact pow_one _
  simp_rw [he',mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro m hm
  have hs : m.support.card ≤ d := by
    apply le_trans _ ((Finset.le_sup (f:=fun m : Fin a →₀ ℕ => m.sum fun _ e => e) hm).trans hP)
    simpa [Finsupp.sum] using (sum_le_sum (s:=m.support) (f:=fun _ => 1) (g:=fun j => m j)
      (fun j hj => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)))
  have hh := congrFun hc ⟨m.support,memBall _ hs⟩
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,features,Pi.zero_apply] at hh
  simp_rw [mul_left_comm (c _) (coeff m P),← mul_sum,hh,mul_zero]

lemma imageBound (F : Word a → Word n) (hF : MapDegreeLE d F)
    (T : Set (Word n)) (hT : NoShortEvenRelation T (MonomialCount a d + 1))
    (S : Finset (Word n)) (hs : (↑S : Set (Word n)) ⊆ T)
    (hr : ∀ y ∈ S, ∃ v, F v = y) : S.card ≤ MonomialCount a d := by
  classical
  by_contra! h
  obtain ⟨A,hA,hc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt h)
  choose x hx using fun y : A => hr y.val (hA y.property)
  have hi : LinearIndependent B (fun y : A => features d (x y)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c he i
    by_contra hn
    let U := univ.filter fun y : A => c y = 1
    let Y := U.image (fun y : A => y.val)
    have heq : Y.card = U.card := card_image_of_injective _ Subtype.val_injective
    have hsum : ∑ y : A, c y = 0 := by
      have e := congrFun he ⟨∅,memBall _ (by simp)⟩
      simpa [Finset.sum_apply,features] using e
    have sumY : ∑ y ∈ Y, y = 0 := by
      unfold Y
      rw [sum_image (Subtype.val_injective.injOn)]
      funext j
      rw [Finset.sum_apply]
      have hcoord := coord x c he (fun v => F v j) (hF j)
      simp_rw [hx] at hcoord
      rw [Pi.zero_apply,← show ∑ y : A, c y * y.val j = (0 : B) from hcoord]
      unfold U
      rw [sum_filter]
      apply sum_congr rfl
      intro y _
      rcases bits (c y) with e|e <;> simp [e]
    apply hT Y _ _ _ _ sumY
    · intro y hy
      obtain ⟨z,_,rfl⟩ := mem_image.mp hy
      exact hs (hA z.property)
    · exact ⟨i.val,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ i,(bits _).resolve_left hn⟩)⟩
    · rw [heq,even_iff_two_dvd,← ZMod.natCast_eq_zero_iff]
      rw [← hsum]
      calc
        _ = ∑ _y ∈ U, (1:B) := by simp
        _ = _ := by
          unfold U
          rw [sum_filter]
          apply sum_congr rfl
          intro y _
          rcases bits (c y) with e|e <;> simp [e]
    · rw [heq,← Nat.succ_eq_add_one,← hc]
      exact (card_le_univ U).trans_eq (Fintype.card_coe _)
  have hd := hi.fintype_card_le_finrank
  rw [Module.finrank_pi,Fintype.card_coe,Fintype.card_coe,size,hc] at hd
  omega

lemma noRelation {T : Set (Word n)} (hT : AffinelyIndependent T) (b : ℕ) :
    NoShortEvenRelation T b := by
  classical
  intro A hs ha he _ hz
  let e : A → T := fun y => ⟨y.val,hs y.property⟩
  have hi := LinearIndependent.comp hT e (by intro i j h; exact Subtype.ext (congrArg (fun z : T => z.val) h))
  have hh : ∑ i : A, (1:B) • Augment i.val = 0 := by
    simp only [one_smul]
    convert_to ∑ i ∈ A, Augment i = 0 using 1
    · exact sum_finset_coe Augment A
    funext j
    rw [Finset.sum_apply]
    cases j with
    | none =>
      simpa [Augment] using (ZMod.natCast_eq_zero_iff A.card 2).mpr (even_iff_two_dvd.mp he)
    | some j => simpa [Finset.sum_apply,Augment] using congrFun hz j
  obtain ⟨i,hi'⟩ := ha
  exact one_ne_zero ((Fintype.linearIndependent_iff.mp hi) (fun _ => 1) hh ⟨i,hi'⟩)

def hit (a : ℕ) (g : Word s → ℝ) (c : Params s a) := ∑ v : Word a, g (V v c)

lemma cardW (a : ℕ) : (Fintype.card (Word a) : ℝ) = 2^a := by
  simp [Word,ZMod.card]

lemma first (a : ℕ) (g : Word s → ℝ) :
    uniformAverage (hit a g) = 2^a * uniformAverage g := by
  unfold hit
  rw [avsum]
  simp_rw [singleV]
  rw [sum_const,card_univ,nsmul_eq_mul,cardW]

lemma second (a : ℕ) (g : Word s → ℝ) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (θ : ℝ) (ht : uniformAverage g ≤ θ) :
    uniformAverage (fun c => hit a g c ^ 2) ≤
      2^a * ((1 + (2^a - 1) * θ) * uniformAverage g) := by
  let μ := uniformAverage g
  have hp (v w : Word a) : uniformAverage (fun c : Params s a => g (V v c) * g (V w c))
      ≤ μ*θ + (if v=w then μ-μ*θ else 0) := by
    by_cases e : v = w
    · subst w
      rw [if_pos rfl,add_sub_cancel]
      exact (avmono (g:=fun c : Params s a => g (V v c))
        fun c => mul_le_of_le_one_right (hg _).1 (hg _).2).trans_eq (singleV v g)
    · rw [if_neg e,add_zero,doubleV v w e (fun x y => g x * g y)]
      simp_rw [avmul]
      simp_rw [mul_comm (g _) (uniformAverage g)]
      rw [avmul]
      exact mul_le_mul_of_nonneg_left ht ((avconst 0).symm.le.trans (avmono fun x => (hg x).1))
  unfold hit
  simp_rw [sq,sum_mul,mul_sum,avsum]
  refine (sum_le_sum (fun v _ => sum_le_sum (fun w _ => hp v w))).trans_eq ?_
  simp [sum_add_distrib,nsmul_eq_mul,μ]
  ring

lemma sparse (u : Word n → ℝ) (m : ℕ)
    (hb : (univ.filter (fun y => u y ≠ 0)).card ≤ m) :
    (∑ y, u y)^2 ≤ m * ∑ y, u y ^ 2 := by
  let S := univ.filter (fun y => u y ≠ 0)
  have h := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) u
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  have e (i : ℕ) (hi : i ≠ 0) : ∑ y ∈ S, u y ^ i = ∑ y, u y ^ i := by
    apply sum_subset (filter_subset _ _)
    intro y hy hn
    have h0 : u y = 0 := by simpa [S] using hn
    simp [h0,hi]
  have e1 := e 1 (by decide)
  simp only [pow_one] at e1
  rw [e1,e 2 (by decide)] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (by positivity))

lemma cancel (m N θ η : ℝ) (hm : 0 ≤ m) (hn : 1 ≤ N) (ht : 0 ≤ θ) (he : 0 ≤ η)
    (h : (N*η)^2 ≤ m * (N * ((1 + (N - 1)*θ)*η))) :
    η ≤ m * (N⁻¹ + (1-N⁻¹)*θ) := by
  have hn' : 0 < N := by linarith
  apply le_of_mul_le_mul_left _ hn'
  have hu : N*η ≤ m*(1+(N-1)*θ) := by
    rcases he.eq_or_lt with e | e
    · rw [← e,mul_zero]
      have : 0 ≤ N - 1 := by linarith
      positivity
    · apply le_of_mul_le_mul_left _ (mul_pos hn' e)
      rw [← sq]
      exact h.trans_eq (by ring)
  exact hu.trans_eq (by field_simp)

lemma occupancy (d : ℕ) (Q : Word s → Word n)
    (hQ : MapDegreeLE d Q) (T : Set (Word n)) (ν : Word n → ℝ) (θ : ℝ)
    (hν : IsSubprobability ν) (hdom : ∀ y, ν y ≤ samplerMass Q y)
    (hsupp : SupportedOn ν T) (hθ : ∀ y, ν y ≤ θ) (a : ℕ)
    (hT : NoShortEvenRelation T (MonomialCount a d + 1)) :
    (∑ y, ν y) ≤ (MonomialCount a d : ℝ) *
      ((2 : ℝ) ^ (-(a : ℤ)) + (1 - (2 : ℝ) ^ (-(a : ℤ))) * θ) := by
  classical
  let g := fun y x => ν y / samplerMass Q y * (if Q x = y then (1:ℝ) else 0)
  have hg (y x) : 0 ≤ g y x ∧ g y x ≤ 1 := by
    have hl := hν.1 y
    have hm := hl.trans (hdom y)
    by_cases hx : Q x = y
    · simp only [g, if_pos hx, mul_one]
      refine ⟨by positivity,?_⟩
      rcases hm.eq_or_lt with e | e
      · simp [← e]
      · exact (div_le_one e).mpr (hdom y)
    · simp [g,hx]
  have hav (y) : uniformAverage (g y) = ν y := by
    unfold g
    rw [avmul]
    change ν y / samplerMass Q y * samplerMass Q y = ν y
    by_cases h : samplerMass Q y = 0
    · have e := le_antisymm ((hdom y).trans_eq h) (hν.1 y)
      simp [e]
    · exact div_mul_cancel₀ _ h
  let u := fun (c : Params s a) y => hit a (g y) c
  have point (c : Params s a) : (∑ y, u c y)^2 ≤
      (MonomialCount a d : ℝ) * ∑ y, u c y ^ 2 := by
    apply sparse
    apply imageBound (fun v => Q (V v c))
      (fun i => Restrict91.restrictDegree _ (hQ i) c.1 c.2) T hT
    · intro y hy
      by_contra hn
      have hz := (mem_filter.mp hy).2
      exact hz (by simp [u,hit,g,hsupp y hn])
    · intro y hy
      obtain ⟨v,_,hv⟩ := exists_ne_zero_of_sum_ne_zero (s:=univ)
        (f:=fun v => g y (V v c)) (mem_filter.mp hy).2
      refine ⟨v,?_⟩
      by_contra hn
      exact hv (by simp [g,hn])
  have hfirst (y) : uniformAverage (fun c => u c y) = 2^a * ν y := by
    unfold u
    rw [first,hav]
  have hsecond (y) : uniformAverage (fun c => u c y ^ 2) ≤
      2^a * ((1+(2^a-1)*θ)*ν y) := by
    exact (second a (g y) (hg y) θ ((hav y).le.trans (hθ y))).trans_eq (by rw [hav])
  rw [zpow_neg,zpow_natCast]
  apply cancel _ _ _ _ (by positivity) (one_le_pow₀ (by norm_num))
    ((hν.1 0).trans (hθ 0)) (sum_nonneg fun y _ => hν.1 y)
  have h := (squareAv (fun c => ∑ y, u c y)).trans (avmono point)
  rw [avsum,avmul,avsum] at h
  simp_rw [hfirst,← mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    ((sum_le_sum (fun y _ => hsecond y)).trans_eq (by rw [← mul_sum,← mul_sum])) (by positivity))

end Occupancy92
open Occupancy92 PolynomialSampling137.OneThird PolynomialSampling137.OneThird.Supplement Finset

theorem solution {s n : ℕ} (d : ℕ) (Q : Word s → Word n)
    (hQ : MapDegreeLE d Q) (T : Set (Word n)) (ν : Word n → ℝ) (θ : ℝ)
    (hν : IsSubprobability ν) (hdom : ∀ y, ν y ≤ samplerMass Q y)
    (hsupp : SupportedOn ν T) (hθ : ∀ y, ν y ≤ θ) :
    (∀ a : ℕ, NoShortEvenRelation T (MonomialCount a d + 1) →
      (∑ y, ν y) ≤ (MonomialCount a d : ℝ) *
        ((2 : ℝ) ^ (-(a : ℤ)) + (1 - (2 : ℝ) ^ (-(a : ℤ))) * θ)) ∧
    (AffinelyIndependent T → ∀ a : ℕ,
      (∑ y, ν y) ≤ (MonomialCount a d : ℝ) *
        ((2 : ℝ) ^ (-(a : ℤ)) + (1 - (2 : ℝ) ^ (-(a : ℤ))) * θ)) := by
  have h := occupancy d Q hQ T ν θ hν hdom hsupp hθ
  exact ⟨h,fun ha a => h a (noRelation ha _)⟩

end
