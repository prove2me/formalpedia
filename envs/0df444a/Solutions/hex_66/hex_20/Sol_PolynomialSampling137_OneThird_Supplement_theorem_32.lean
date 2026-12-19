-- Prove2me | solution 1 for PolynomialSampling137.OneThird.Supplement.theorem_32
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-19T10:39:24.127741+00:00
-- url     : https://prove2.me/submissions/33b1a90d-aa91-4342-9a88-5dfc9c052bb4

import Definitions.hex_69.hex_56.Def_PolynomialSampling137_OneThird_AffineCubes
import Definitions.hex_da.hex_ea.Def_PolynomialSampling137_OneThird_Supplement_BinaryFields

noncomputable section
open PolynomialSampling137.OneThird Finset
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
def W (f : Word s → ℝ) (a : Params s t) := ∏ v, f (V v a)
lemma squareAv [Nonempty A] (g : A → ℝ) :
    (uniformAverage g)^2 ≤ uniformAverage (fun a => g a ^ 2) := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset A) (fun _ => (1:ℝ)) g
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  unfold uniformAverage
  field_simp
  nlinarith

def splitDir (X : Type) (u : ℕ) : X × (Fin u → X) ≃ (Fin (u+1) → X) :=
  Fin.consEquiv (fun _ => X)

lemma prodSplit (f : Word s → ℝ) (x y : Word s) (h : Fin t → Word s) :
    W f (x,splitDir _ t (y,h)) = W f (x,h) * W f (x+y,h) := by
  let G := fun v : Word (t+1) => f (cubeVertex x (splitDir _ t (y,h)) v)
  have he (b : B) (v : Word t) :
      G (splitDir B t (b,v)) = f (cubeVertex (x + b • y) h v) := by
    unfold G
    congr 1
    funext i
    change x i + ∑ j, (Fin.cons b v : Word (t+1)) j * (Fin.cons y h : Fin (t+1) → Word s) j i = _
    rw [Fin.sum_univ_succ]
    simp [cubeVertex,add_assoc]
  change (∏ v, G v) = _
  rw [← Equiv.prod_comp (splitDir B t) G, Fintype.prod_prod_type,
    show (univ : Finset B) = {0,1} by decide]
  simp [he,W,V]

lemma avDir (g : (Fin (t+1) → Word s) → ℝ) :
    uniformAverage g = uniformAverage (fun h : Fin t → Word s =>
      uniformAverage (fun y : Word s => g (splitDir _ t (y,h)))) := by
  have e : uniformAverage g = uniformAverage (fun z => g (splitDir _ t z)) := by
    unfold uniformAverage
    rw [Equiv.sum_comp,Fintype.card_congr (splitDir (Word s) t)]
  rw [e,avpair,swap]

lemma recur (f : Word s → ℝ) (t : ℕ) :
    (cubeAverage t f)^2 ≤ cubeAverage (t+1) f := by
  have e (h : Fin t → Word s) (x : Word s) :
      uniformAverage (fun y => W f (x,h) * W f (x+y,h)) =
        uniformAverage (fun y => W f (y,h)) * W f (x,h) := by
    rw [avmul,mul_comm]
    congr 1
    unfold uniformAverage
    congr 1
    exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
  change (uniformAverage (fun x : Word s => uniformAverage (fun h : Fin t → Word s => W f (x,h))))^2 ≤
    uniformAverage (fun x : Word s => uniformAverage (fun h : Fin (t+1) → Word s => W f (x,h)))
  simp_rw [avDir (t:=t) (s:=s),prodSplit,e]
  rw [swap, swap (fun x h => uniformAverage (fun y => W f (y,h)) * W f (x,h))]
  simp_rw [avmul,← sq]
  exact squareAv _

lemma cubeLower (t : ℕ) (f : Word s → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    (uniformAverage f) ^ (2 ^ t) ≤ cubeAverage t f := by
  induction t with
  | zero =>
    have h (x : Word s) (d : Fin 0 → Word s) (v : Word 0) : cubeVertex x d v = x := by
      funext i; simp [cubeVertex]
    simp [cubeAverage,h,Word,avconst]
  | succ t ih =>
    rw [pow_succ,pow_mul]
    have hn : 0 ≤ uniformAverage f :=
      div_nonneg (sum_nonneg fun x _ => (hf x).1) (by positivity)
    exact (pow_le_pow_left₀ (pow_nonneg hn _) ih 2).trans (recur f t)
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


lemma vanish : ∑ v : Word (d+1), (1:B) • features d v = 0 := by
  funext u
  obtain ⟨k,hk⟩ := mem_biUnion.mp u.property
  have hcard := (mem_powersetCard.mp hk.2).2
  have hk' := mem_range.mp hk.1
  have hp : ∃ i, i ∉ u.val := by
    by_contra! h
    have hfull := eq_univ_iff_forall.mpr h
    rw [hfull,card_univ,Fintype.card_fin] at hcard
    omega
  obtain ⟨j,hj⟩ := hp
  let w := fun (i : Fin (d+1)) (b : B) => if i ∈ u.val then b else 1
  have hw (v : Word (d+1)) : features d v u = ∏ i, w i (v i) := by
    simp [w,features]
  simp only [Finset.sum_apply,one_smul,hw,Pi.zero_apply]
  rw [← Fintype.prod_sum w]
  apply prod_eq_zero (mem_univ j)
  simp [w,hj,B,ZMod.card]; decide

lemma repeatZero (F : Word (d+1) → Word n) (hF : MapDegreeLE d F)
    (T : Set (Word n)) (hT : NoShortEvenRelation T (2^(d+1))) (hs : ∀ v, F v ∈ T) :
    ∃ v, v ≠ 0 ∧ F v = F 0 := by
  classical
  let c := fun y => ∑ v : Word (d+1), if F v = y then (1:B) else 0
  let U := univ.filter (fun y => c y = 1)
  have ev (g : Word n → B) : ∑ y ∈ U, g y = ∑ v, g (F v) := by
    calc
      _ = ∑ y, c y * g y := by
        unfold U
        rw [sum_filter]
        apply sum_congr rfl
        intro y _
        rcases bits (c y) with e|e <;> simp [e]
      _ = _ := by
        unfold c
        simp_rw [sum_mul]
        rw [sum_comm]
        simp
  have hi : U ⊆ univ.image F := by
    intro y hy
    by_contra hn
    have he : ∀ v, F v ≠ y := by simpa using hn
    have h := (mem_filter.mp hy).2
    simp [c,he] at h
  by_contra! h
  apply hT U
  · intro y hy
    obtain ⟨v,_,rfl⟩ := mem_image.mp (hi hy)
    exact hs v
  · refine ⟨F 0,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    unfold c
    rw [sum_eq_single 0]
    · simp
    · intro v _ hv
      simp [h v hv]
    · simp
  · rw [even_iff_two_dvd,← ZMod.natCast_eq_zero_iff]
    have h1 := ev (fun _ => 1)
    simpa [Word,B,ZMod.card,show (2 : ZMod 2) = 0 by decide] using h1
  · apply (card_le_card hi).trans
    exact card_image_le.trans (by simp [Word,ZMod.card])
  · funext i
    rw [Finset.sum_apply,Pi.zero_apply,ev (fun y => y i)]
    simpa using coord (fun x : Word (d+1) => x) (fun _ => 1) vanish (fun v => F v i) (hF i)

variable {t : ℕ}

def axis (i : Fin t) : Word t := fun k => if k = i then 1 else 0
def basis (v : Word t) (j i : Fin t) := if i = j then v else axis i

lemma base (a : Params s t) : V 0 a = a.1 := by funext k; simp [V,cubeVertex]
lemma stepV (i : Fin t) (a : Params s t) : V (axis i) a = a.1 + a.2 i := by
  funext k
  simp [V,cubeVertex,axis]

lemma frame (v : Word t) (j : Fin t) (hj : v j = 1) (g : Params s t → ℝ) :
    uniformAverage (fun a : Params s t => g (a.1, fun i => V (basis v j i) a)) =
      uniformAverage g := by
  let L := fun a : Params s t => (a.1, fun i => V (basis v j i) a)
  have hi : Function.Injective L := by
    rintro ⟨x,h⟩ ⟨y,k⟩ he
    have e : x = y := congrArg Prod.fst he
    subst y
    have hh (i) : V (basis v j i) (x,h) = V (basis v j i) (x,k) :=
      congrFun (congrArg Prod.snd he) i
    have heq (i) (hi : i ≠ j) : h i = k i := by
      simpa [basis,hi,stepV] using hh i
    congr 1
    funext i
    by_cases h' : i = j
    · subst i
      funext b
      have hb := congrFun (hh j) b
      simp only [basis,ite_true,V,cubeVertex,add_right_inj] at hb
      rw [← add_sum_erase _ _ (mem_univ j),← add_sum_erase _ (fun i => v i * k i b) (mem_univ j),
        hj,one_mul,one_mul] at hb
      have et : ∑ i ∈ univ.erase j, v i * h i b = ∑ i ∈ univ.erase j, v i * k i b := by
        apply sum_congr rfl
        intro i hi'
        rw [heq i (mem_erase.mp hi').1]
      rw [et] at hb
      exact add_right_cancel hb
    · exact heq i h'
  exact uniform L (fun a b => Prod.ext rfl (funext fun i => linearV _ a b))
    (Finite.surjective_of_injective hi) g

lemma cut (v : Word t) (j : Fin t) (hj : v j = 1) (f : Word s → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (a : Params s t) :
    W f a ≤ f a.1 * ∏ i, f (V (basis v j i) a) := by
  have coordj (i) : basis v j i j = if i = j then 1 else 0 := by
    by_cases hi : i=j <;> simp [basis,hi,axis,hj,Ne.symm]
  have same (i) : basis v j i i = 1 := by
    by_cases hi : i=j <;> simp [basis,hi,axis,hj]
  have hi : Function.Injective (basis v j) := by
    intro i l h
    by_cases e : i=j
    · subst i
      have hx := congrFun h j
      by_contra hn
      simp [coordj,Ne.symm hn] at hx
    by_cases e' : l=j
    · subst l
      have hx := congrFun h j
      simp [coordj,e] at hx
    have hx := congrFun h i
    simpa [basis,axis,e,e'] using hx
  have hn : (0:Word t) ∉ univ.image (basis v j) := by
    intro hm
    obtain ⟨i,_,h⟩ := mem_image.mp hm
    have he := same i
    simp [h] at he
  have hsub : W f a ≤ ∏ u ∈ insert 0 (univ.image (basis v j)), f (V u a) :=
    prod_le_prod_of_subset_of_le_one (subset_univ _) (fun i _ => (hf _).1) (fun i _ _ => (hf _).2)
  rwa [prod_insert hn,prod_image hi.injOn,base] at hsub

lemma avprod (w : Fin t → Word s → ℝ) :
    uniformAverage (fun h : Fin t → Word s => ∏ i, w i (h i)) =
      ∏ i, uniformAverage (w i) := by
  unfold uniformAverage
  rw [← Fintype.prod_sum w,prod_div_distrib,prod_const,card_univ,Fintype.card_fun,Nat.cast_pow]

lemma thinning (Q : Word s → Word n) (ν : Word n → ℝ)
    (hν : IsSubprobability ν) (hdom : ∀ y, ν y ≤ samplerMass Q y) :
    ∃ f : Word s → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      uniformAverage f = ∑ y, ν y ∧ (∀ x, ν (Q x) = 0 → f x = 0) ∧
      ∀ y, uniformAverage (fun x => if Q x = y then f x else 0) = ν y := by
  let f := fun x => ν (Q x) / samplerMass Q (Q x)
  have h (y) : uniformAverage (fun x => if Q x = y then f x else 0) = ν y := by
    have he (x) : (if Q x = y then f x else 0) =
        ν y / samplerMass Q y * (if Q x = y then 1 else 0) := by
      by_cases e : Q x = y <;> simp [f,e]
    simp_rw [he]
    rw [avmul]
    change ν y / samplerMass Q y * samplerMass Q y = _
    by_cases e : samplerMass Q y = 0
    · simp [le_antisymm ((hdom y).trans_eq e) (hν.1 y)]
    exact div_mul_cancel₀ _ e
  refine ⟨f,?_,?_,fun x e => by simp [f,e],h⟩
  · intro x
    have hl := hν.1 (Q x)
    have hm := hl.trans (hdom _)
    refine ⟨div_nonneg hl hm,?_⟩
    unfold f
    rcases hm.eq_or_lt with e|e
    · simp [← e]
    exact (div_le_one e).mpr (hdom _)
  · simp_rw [← h]
    rw [← avsum]
    simp

def event (Q : Word s → Word n) (f : Word s → ℝ) (v : Word t) (a : Params s t) :=
  if Q (V v a) = Q a.1 then W f a else 0

lemma eventBound (Q : Word s → Word n) (f : Word s → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (θ : ℝ) (ht : ∀ y, uniformAverage (fun x => if Q x = y then f x else 0) ≤ θ)
    (v : Word t) (hv : v ≠ 0) :
    uniformAverage (event Q f v) ≤ θ * uniformAverage f ^ t := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  have hj' : v j = 1 := (bits _).resolve_left hj
  have hp : 0 ≤ uniformAverage f :=
    div_nonneg (sum_nonneg fun x _ => (hf x).1) (by positivity)
  let w := fun (x : Word s) (i : Fin t) (y : Word s) =>
    if i = j then (if Q y = Q x then f y else 0) else f y
  let g := fun a : Params s t => f a.1 * ∏ i, w a.1 i (a.2 i)
  have bound (a : Params s t) : event Q f v a ≤ g (a.1,fun i => V (basis v j i) a) := by
    by_cases he : Q (V v a) = Q a.1
    · have h (i) : w a.1 i (V (basis v j i) a) = f (V (basis v j i) a) := by
        by_cases e : i=j <;> simp [w,e,basis,he]
      simp only [event,if_pos he,g,h]
      exact cut _ _ hj' _ hf _
    · have h : w a.1 j (V (basis v j j) a) = 0 := by simp [w,basis,he]
      simp only [event,if_neg he,g,prod_eq_zero (f:=fun i => w a.1 i (V (basis v j i) a)) (mem_univ j) h,mul_zero,le_refl]
  refine (avmono bound).trans ((frame v j hj' g).le.trans ?_)
  rw [avpair]
  have hw (x : Word s) : uniformAverage (fun h : Fin t → Word s => g (x,h)) ≤
      (θ * uniformAverage f ^ (t-1)) * f x := by
    simp only [g]
    rw [avmul,avprod,mul_comm (f x),← mul_prod_erase _ _ (mem_univ j)]
    apply mul_le_mul_of_nonneg_right _ (hf x).1
    have he : ∏ i ∈ univ.erase j, uniformAverage (w x i) = uniformAverage f ^ (t-1) := by
      rw [prod_congr (g:=fun _ => uniformAverage f) rfl
        (fun i hi => by simp [w,(mem_erase.mp hi).1])]
      rw [prod_const,card_erase_of_mem (mem_univ j),card_univ,Fintype.card_fin]
    rw [he]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa [w] using ht (Q x)
  refine (avmono hw).trans_eq ?_
  rw [avmul,mul_assoc,← pow_succ,Nat.sub_add_cancel (by have := j.isLt; omega : 1 ≤ t)]

lemma collision (Q : Word s → Word n) (hQ : MapDegreeLE d Q)
    (T : Set (Word n)) (hT : NoShortEvenRelation T (2^(d+1)))
    (ν : Word n → ℝ) (θ : ℝ) (hν : IsSubprobability ν)
    (hdom : ∀ y, ν y ≤ samplerMass Q y) (hs : SupportedOn ν T) (hθ : ∀ y, ν y ≤ θ) :
    (∑ y, ν y) ^ CollisionExponent d ≤ ((2 : ℝ) ^ (d + 1) - 1) * θ := by
  classical
  obtain ⟨f,hf,he,hz,hav⟩ := thinning Q ν hν hdom
  let S := (univ : Finset (Word (d+1))).erase 0
  have point (a : Params s (d+1)) : W f a ≤ ∑ v ∈ S, event Q f v a := by
    have hnn : 0 ≤ W f a := prod_nonneg fun i _ => (hf _).1
    have hn (v) (_ : v ∈ S) : 0 ≤ event Q f v a := by unfold event; split <;> simp [hnn]
    by_cases e : W f a = 0
    · rw [e]
      exact sum_nonneg hn
    have hs' (v) : Q (V v a) ∈ T := by
      by_contra h
      exact e (prod_eq_zero (mem_univ v) (hz _ (hs _ h)))
    obtain ⟨v,hv,hvv⟩ := repeatZero (fun v => Q (V v a))
      (fun i => Restrict91.restrictDegree _ (hQ i) a.1 a.2) T hT hs'
    rw [base] at hvv
    simpa only [event,if_pos hvv] using
      single_le_sum hn (show v ∈ S from mem_erase.mpr ⟨hv,mem_univ _⟩)
  let η := uniformAverage f
  have hcard : (S.card : ℝ) = 2^(d+1) - 1 := by
    unfold S
    rw [card_erase_of_mem (mem_univ _),Nat.cast_sub (card_pos.mpr univ_nonempty)]
    simp [Word,ZMod.card]
  have ha : η^(2^(d+1)) ≤ ((2:ℝ)^(d+1)-1)*θ * η^(d+1) := by
    have hl : η^(2^(d+1)) ≤ uniformAverage (fun a : Params s (d+1) => W f a) := by
      rw [avpair]
      exact cubeLower _ f hf
    refine (hl.trans (avmono point)).trans ?_
    have swapS : uniformAverage (fun a => ∑ v ∈ S, event Q f v a) =
        ∑ v ∈ S, uniformAverage (event Q f v) := by
      unfold uniformAverage
      rw [sum_comm,sum_div]
    rw [swapS]
    refine (sum_le_sum fun v hv => eventBound Q f hf θ
      (fun y => (hav y).le.trans (hθ y)) v (mem_erase.mp hv).1).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,hcard,mul_assoc]
  rw [← he]
  have hp : d+1 < 2^(d+1) := Nat.lt_two_pow_self
  have ht := (hν.1 0).trans (hθ 0)
  have hn : 0 ≤ η := (sum_nonneg (s:=univ) fun y _ => hν.1 y).trans_eq he.symm
  rcases hn.eq_or_lt with h|h
  · change η ^ CollisionExponent d ≤ _
    rw [← h,zero_pow (by unfold CollisionExponent; omega)]
    exact mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) ht
  · apply le_of_mul_le_mul_right _ (pow_pos h (d+1))
    change η ^ CollisionExponent d * η ^ (d+1) ≤ _
    rw [← pow_add,show CollisionExponent d + (d+1) = 2^(d+1) by unfold CollisionExponent; omega]
    exact ha

variable {r m : ℕ} {L I : Type} [Field L] [CharP L 2]

def den (a : I → L) (U : Finset (I × Bool)) (x : L) := ∏ i ∈ U, (x + a i.1)⁻¹

omit [CharP L 2] in
lemma dropFactor (a : I → L) (U : Finset (I × Bool)) (i : I × Bool) (hi : i ∈ U)
    (x : L) (hx : ∀ j, x + a j ≠ 0) [DecidableEq I] :
    den a U x * (x + a i.1) = den a (U.erase i) x := by
  unfold den
  rw [← prod_erase_mul _ _ hi,mul_assoc,inv_mul_cancel₀ (hx _),mul_one]

lemma partialFraction (a : I → L) (ha : Function.Injective a) (f : Fin m → L)
    (hn : ∀ j i, f j + a i ≠ 0) (hz : ∀ i, ∑ j, (f j + a i)⁻¹ = 0)
    (U : Finset (I × Bool)) (hu : U.Nonempty) :
    ∑ j, den a U (f j) = 0 := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    obtain ⟨i,hi⟩ := hu
    by_cases h : ∃ k ∈ U, k.1 ≠ i.1
    · obtain ⟨k,hk,hne⟩ := h
      have e : k ≠ i := fun he => hne (congrArg Prod.fst he)
      have z (l : I × Bool) (hl : l ∈ U) (h : (U.erase l).Nonempty) :
          ∑ j, den a U (f j) * (f j + a l.1) = 0 := by
        simp_rw [fun j => dropFactor a U l hl (f j) (hn j)]
        exact ih _ (erase_ssubset hl) h
      have z1 := z i hi ⟨k,mem_erase.mpr ⟨e,hk⟩⟩
      have z2 := z k hk ⟨i,mem_erase.mpr ⟨e.symm,hi⟩⟩
      apply (mul_eq_zero.mp (show (∑ j, den a U (f j)) * (a k.1 - a i.1) = 0 from ?_)).resolve_right
        (sub_ne_zero.mpr (ha.ne hne))
      rw [sum_mul]
      convert congrArg₂ (· - ·) z2 z1 using 1
      · rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro j _
        ring
      · simp
    push Not at h
    have hb : U ⊆ {(i.1,false),(i.1,true)} := by
      rintro ⟨b,t⟩ ht
      have he : b = i.1 := h _ ht
      cases t <;> simp [he]
    by_cases hs : U = {i}
    · simpa [hs,den] using hz i.1
    have he : U = {(i.1,false),(i.1,true)} := by
      apply eq_of_subset_of_card_le hb
      have hm : ({i} : Finset (I × Bool)) ⊂ U := ⟨singleton_subset_iff.mpr hi,fun h => hs (Subset.antisymm h (singleton_subset_iff.mpr hi))⟩
      have := card_lt_card hm
      simp at this ⊢
      omega
    have z := congrArg (frobenius L 2) (hz i.1)
    rw [map_sum,map_zero] at z
    change ∑ j, ((f j + a i.1)⁻¹)^2 = 0 at z
    simpa [he,den,sq] using z

lemma moments (a : I → L) (ha : Function.Injective a) (f : Fin m → L)
    (hn : ∀ j i, f j + a i ≠ 0) (hz : ∀ i, ∑ j, (f j + a i)⁻¹ = 0)
    (U : Finset (I × Bool)) (k : ℕ) (hk : k < U.card) :
    ∑ j, den a U (f j) * f j ^ k = 0 := by
  classical
  induction k generalizing U with
  | zero => simpa using partialFraction a ha f hn hz U (card_pos.mp hk)
  | succ k ih =>
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < U.card by omega)
    have h1 := ih (U.erase i) (by rw [card_erase_of_mem hi]; omega)
    have h2 := ih U (by omega)
    calc
      _ = ∑ j, (den a (U.erase i) (f j) * f j ^ k - den a U (f j) * f j ^ k * a i.1) := by
        apply sum_congr rfl
        intro j _
        rw [← dropFactor a U i hi (f j) (hn j),pow_succ]
        ring
      _ = 0 := by rw [sum_sub_distrib,← sum_mul,h1,h2,zero_mul,sub_zero]

lemma forbid [Fintype I] (a : I → L) (ha : Function.Injective a) (f : Fin m → L)
    (hf : Function.Injective f) (hm : 0 < m) (hc : m ≤ 2 * Fintype.card I)
    (hn : ∀ j i, f j + a i ≠ 0) (hz : ∀ i, ∑ j, (f j + a i)⁻¹ = 0) : False := by
  let w := fun j => den a univ (f j)
  have h := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (v:=w) hf
    (fun i => moments a ha f hn hz univ i.val (by
      rw [card_univ,Fintype.card_prod,Fintype.card_bool]
      omega))
  let j : Fin m := ⟨0,hm⟩
  have hw : w j ≠ 0 := prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hn j _)
  exact hw (congrFun h j)

variable (K : BinaryField r) [DecidableEq K.Carrier] (S : Finset K.Carrier)

def idx : Fin (S.card*r) ≃ S × Fin r :=
  Fintype.equivOfCardEq (by simp)

def pack (y : S → K.Carrier) : Word (S.card*r) :=
  fun i => K.coords (y (idx K S i).1) (idx K S i).2

omit [DecidableEq K.Carrier] in
lemma packInj : Function.Injective (pack K S) := by
  intro x y he
  funext i
  apply K.coords.injective
  funext j
  simpa [pack] using congrFun he ((idx K S).symm (i,j))

omit [DecidableEq K.Carrier] in
lemma shiftInj (hS : 1 ≤ S.card) : Function.Injective (ShiftedInverse K S) := by
  obtain ⟨a,ha⟩ := card_pos.mp hS
  intro x y he
  simpa [ShiftedInverse] using congrFun he ⟨a,ha⟩

def good : Set (Word (S.card*r)) :=
  {y | ∃ x, x ∉ S ∧ pack K S (ShiftedInverse K S x) = y}

omit [DecidableEq K.Carrier] in
lemma independent (hl : 2^d ≤ S.card) :
    NoShortEvenRelation (good K S) (2^(d+1)) := by
  classical
  let _ : CharP K.Carrier 2 := CharP.of_ringHom_of_ne_zero (algebraMap B K.Carrier) 2 (by decide)
  intro A hs ha _ hc hz
  choose x hx he using fun y : A => (show ∃ z, z ∉ S ∧ pack K S (ShiftedInverse K S z) = y.val from hs y.property)
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let f := fun i => x (e i)
  have hi : Function.Injective f := by
    intro i j h
    apply e.injective
    apply Subtype.ext
    rw [← he,← he (e j)]
    exact congrArg (fun z => pack K S (ShiftedInverse K S z)) h
  have ht : ∑ j, pack K S (ShiftedInverse K S (f j)) = 0 := by
    simp only [f,he]
    exact (Equiv.sum_comp e (fun y : A => y.val)).trans
      ((sum_finset_coe (fun y => y) A).trans hz)
  apply forbid (fun i : S => i.val) Subtype.val_injective f hi (card_pos.mpr ha)
  · rw [Fintype.card_coe]
    rw [pow_succ] at hc
    omega
  · intro j i h
    have heq := CharTwo.add_eq_zero.mp h
    apply hx (e j)
    change f j ∈ S
    rw [heq]
    exact i.property
  · intro i
    apply K.coords.injective
    rw [map_sum,map_zero]
    funext j
    simpa [Finset.sum_apply,pack,ShiftedInverse] using congrFun ht ((idx K S).symm (i,j))

variable {Y : Type} [Fintype Y] [DecidableEq Y]

lemma total {X : Type} [Fintype X] [Nonempty X] (g : X → Y) :
    ∑ y, UniformImage g y = 1 := by
  unfold UniformImage
  rw [← avsum]
  simp [avconst]

lemma estimate (hS : 1 ≤ S.card) (hl : 2^d ≤ S.card)
    (P : Word s → Y) (F : K.Carrier → Y) (E : Y → Word (S.card*r))
    (hE : ∀ x, E (F x) = pack K S (ShiftedInverse K S x))
    (hP : MapDegreeLE d (fun x => E (P x))) :
    overlap (UniformImage P) (UniformImage F) ≤
      min 1 ((S.card : ℝ) / (2 : ℝ) ^ r +
        ((((2 : ℝ) ^ (d + 1) - 1) / (2 : ℝ) ^ r) ^
          (1 / (CollisionExponent d : ℝ)))) := by
  classical
  have hi : Function.Injective (fun x => E (F x)) := by
    simp_rw [hE]
    exact (packInj K S).comp (shiftInj K S hS)
  have hf : Function.Injective F := fun _ _ e => hi (congrArg E e)
  have hk : Fintype.card K.Carrier = 2^r := by
    rw [Fintype.card_congr K.coords.toEquiv]
    simp [Word,ZMod.card]
  let θ := ((2:ℝ)^r)⁻¹
  have ht : 0 ≤ θ := by unfold θ; positivity
  let Q := fun x => E (P x)
  let ν := fun y => if y ∈ good K S then min (samplerMass Q y) θ else 0
  have hp (y) : 0 ≤ samplerMass Q y := by unfold samplerMass uniformAverage; positivity
  have hn (y) : 0 ≤ ν y := by unfold ν; split; exact le_min (hp y) ht; exact le_rfl
  have hd (y) : ν y ≤ samplerMass Q y := by unfold ν; split; exact min_le_left _ _; exact hp y
  have hu (y) : ν y ≤ θ := by unfold ν; split; exact min_le_right _ _; exact ht
  have hs : SupportedOn ν (good K S) := fun y hy => by simp [ν,hy]
  have hm : IsSubprobability ν := ⟨hn,(sum_le_sum fun y _ => hd y).trans_eq (total Q)⟩
  have hb : (∑ y, ν y) ≤ (((2:ℝ)^(d+1)-1)/2^r)^(1/(CollisionExponent d:ℝ)) := by
    have hh := collision Q hP _ (independent K S hl) ν θ hm hd hs hu
    have hc : 0 < CollisionExponent d := by
      have : d+1 < 2^(d+1) := Nat.lt_two_pow_self
      unfold CollisionExponent
      omega
    rw [one_div,div_eq_mul_inv]
    apply (Real.le_rpow_inv_iff_of_pos (x:=∑ y, ν y) (y:=((2:ℝ)^(d+1)-1)*θ)
      (z:=(CollisionExponent d : ℝ)) (sum_nonneg (fun y _ => hn y))
      (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) ht) (by positivity)).mpr
    rw [Real.rpow_natCast]
    exact hh
  have hc (x) : UniformImage F (F x) = θ := by
    simp [UniformImage,uniformAverage,hf.eq_iff,hk,θ]
  have hb' (x) : UniformImage P (F x) ≤ samplerMass Q (E (F x)) := by
    apply avmono
    intro w
    by_cases e : P w = F x
    · simp [Q,e]
    · simp [e]
      split <;> norm_num
  let u := fun y => min (UniformImage P y) (UniformImage F y)
  have hz (x) : u (F x) ≤ (if x ∈ S then θ else 0) + ν (E (F x)) := by
    unfold u
    rw [hc]
    by_cases hx : x ∈ S
    · rw [if_pos hx]
      exact (min_le_right _ _).trans (le_add_of_nonneg_right (hn _))
    have he : E (F x) ∈ good K S := ⟨x,hx,(hE x).symm⟩
    rw [if_neg hx,zero_add,show ν (E (F x)) = _ from if_pos he]
    exact min_le_min_right θ (hb' x)
  apply le_min
  · exact (sum_le_sum fun y _ => min_le_right (UniformImage P y) (UniformImage F y)).trans_eq (total F)
  calc
    _ = ∑ y ∈ univ.image F, u y := by
      symm
      apply sum_subset (subset_univ _)
      intro y _ hy
      have h : ∀ x, F x ≠ y := by simpa using hy
      have hp' : 0 ≤ UniformImage P y := by unfold UniformImage uniformAverage; positivity
      have h0 : UniformImage F y = 0 := by simp [UniformImage,uniformAverage,h]
      unfold u; rw [h0,min_eq_right hp']
    _ = ∑ x, u (F x) := sum_image hf.injOn
    _ ≤ _ := by
      refine (sum_le_sum fun x _ => hz x).trans ?_
      rw [sum_add_distrib]
      apply add_le_add
      · simp [θ,div_eq_mul_inv]
      · rw [← sum_image (f:=ν) hi.injOn]
        exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => hn y).trans hb

lemma sameLaw {X Z : Type} [Fintype X] (f : X → Z) (a b : DecidableEq Z) :
    @UniformImage X Z _ a f = @UniformImage X Z _ b f := by
  rw [Subsingleton.elim a b]

end Occupancy92
open Occupancy92 PolynomialSampling137.OneThird PolynomialSampling137.OneThird.Supplement Finset

theorem solution (r : ℕ) (K : BinaryField r)
    [DecidableEq K.Carrier] (S : Finset K.Carrier) (hS : 1 ≤ S.card)
    (hSq : S.card < 2 ^ r) (d : ℕ) (hL : 2 ^ d ≤ S.card)
    (s : ℕ) (Q : Word s → S → K.Carrier)
    (hQ : ∀ a i, DegreeLE d (fun x => K.coords (Q x a) i)) :
    overlap (UniformImage Q) (ShiftedInverseLaw K S) ≤
      min 1 ((S.card : ℝ) / (2 : ℝ) ^ r +
        ((((2 : ℝ) ^ (d + 1) - 1) / (2 : ℝ) ^ r) ^
          (1 / (CollisionExponent d : ℝ)))) ∧
    (∀ R : Word s → K.Carrier,
      overlap (UniformImage (fun x => (Q x, R x))) (AppendedInverseLaw K S) ≤
        min 1 ((S.card : ℝ) / (2 : ℝ) ^ r +
          ((((2 : ℝ) ^ (d + 1) - 1) / (2 : ℝ) ^ r) ^
            (1 / (CollisionExponent d : ℝ))))) := by
  have hp : MapDegreeLE d (fun x => pack K S (Q x)) := by
    intro i
    exact hQ (idx K S i).1 (idx K S i).2
  constructor
  · unfold ShiftedInverseLaw
    conv_lhs => rhs; rw [sameLaw _ _ (inferInstance : DecidableEq (S → K.Carrier))]
    exact estimate K S hS hL Q (ShiftedInverse K S) (pack K S) (fun _ => rfl) hp
  · intro R
    unfold AppendedInverseLaw
    conv_lhs => rhs; rw [sameLaw _ _ (inferInstance : DecidableEq ((S → K.Carrier) × K.Carrier))]
    exact estimate K S hS hL (fun x => (Q x,R x)) (fun x => (ShiftedInverse K S x,x))
      (fun y => pack K S y.1) (fun _ => rfl) hp

end
