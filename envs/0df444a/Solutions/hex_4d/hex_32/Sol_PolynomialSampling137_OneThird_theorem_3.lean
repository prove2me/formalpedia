-- Prove2me | solution 1 for PolynomialSampling137.OneThird.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-19T07:32:51.757992+00:00
-- url     : https://prove2.me/submissions/25dd5a23-aa0f-45c3-b3ed-b7afb3840013

import Definitions.hex_b0.hex_b0.Def_PolynomialSampling137_OneThird_FiniteProbability
import Definitions.hex_69.hex_56.Def_PolynomialSampling137_OneThird_AffineCubes
noncomputable section
open PolynomialSampling137.OneThird Finset Real
namespace Amplify89
open scoped ENNReal
abbrev B := ZMod 2
lemma bits (x : B) : x = 0 ∨ x = 1 := by revert x; decide
lemma sumBits (f : B → ℝ) : ∑ x, f x = f 0 + f 1 := by
  rw [show (univ : Finset B) = {0,1} by decide]
  simp

def coin (p : ℝ) (b : B) := if b = 1 then p else 1-p
def dev (p : ℝ) (b : B) := bitReal b - p
def width (p : ℝ) := max p (1-p)
variable {s n t : ℕ} {p : ℝ}

lemma law (hp : 0 < p) (hq : p < 1) : ∃ P : PMF B, mass P = coin p := by
  have hn (x : B) : 0 ≤ coin p x := by unfold coin; split <;> linarith
  have h : ∑ x, ENNReal.ofReal (coin p x) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hn x),sumBits]
    simp [coin]
  refine ⟨PMF.ofFintype _ h,?_⟩
  funext x
  rw [mass, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hn x)]
open MeasureTheory ProbabilityTheory
lemma centered {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ)
    {a : ℝ} (ha : 0 ≤ a) (h : ∀ x y, |f x - f y| ≤ a) (t : ℝ) :
    ∑ x, mass p x * Real.exp (t * (f x - expectation p f)) ≤ Real.exp (a^2 * t^2 / 8) := by
  classical
  let : MeasurableSpace α := ⊤
  let : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  obtain ⟨x, _⟩ := p.support_nonempty
  obtain ⟨b, _, hb⟩ := univ.exists_min_image f ⟨x, mem_univ _⟩
  have hi : ∀ᵐ y ∂p.toMeasure, f y ∈ Set.Icc (f b) (f b + a) :=
    Filter.Eventually.of_forall fun y => ⟨hb y (mem_univ _), by linarith [(abs_le.mp (h y b)).2]⟩
  have he := (hasSubgaussianMGF_of_mem_Icc (measurable_of_finite f).aemeasurable hi).mgf_le t
  unfold mgf at he
  simp only [PMF.integral_eq_sum, smul_eq_mul, add_sub_cancel_left, NNReal.coe_pow,
    NNReal.coe_div, NNReal.coe_ofNat, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg ha] at he
  unfold expectation mass
  convert he using 2
  ring

lemma product (hp : 0 < p) (hq : p < 1) (g : Fin n → B → ℝ)
    (hg : ∀ i x y, |g i x - g i y| ≤ width p)
    (hz : ∀ i, ∑ x, coin p x * g i x = 0) (r : ℝ) :
    ∑ y : Word n, bernoulliProductMass p n y * exp (r * ∑ i, g i (y i)) ≤
      exp (n * (width p ^ 2 * r ^ 2 / 8)) := by
  classical
  obtain ⟨P,hP⟩ := law hp hq
  let w := fun (i : Fin n) (x : B) => coin p x * exp (r * g i x)
  calc
    _ = ∏ i, ∑ x, w i x := by
      rw [Fintype.prod_sum w]
      apply sum_congr rfl
      intro y _
      simp only [w,coin,bernoulliProductMass,mul_sum,Real.exp_sum,prod_mul_distrib]
    _ ≤ ∏ _i : Fin n, exp (width p ^ 2 * r ^ 2 / 8) := by
      apply prod_le_prod
      · intro i _
        exact sum_nonneg fun x _ => mul_nonneg (by rw [← hP]; exact ENNReal.toReal_nonneg) (exp_pos _).le
      · intro i _
        have hc := centered P (g i) (hp.le.trans (le_max_left p (1-p))) (hg i) r
        simpa only [expectation,hP,hz i,sub_zero,w,width] using hc
    _ = _ := by rw [← Real.exp_sum, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

lemma lawSum (p : ℝ) :
    ∑ y : Word n, bernoulliProductMass p n y = 1 := by
  classical
  have h : ∑ x, coin p x = 1 := by rw [sumBits]; simp [coin]
  change ∑ y : Word n, (∏ i, coin p (y i)) = 1
  simpa only [h,prod_const_one] using
    (Fintype.prod_sum (fun (_ : Fin n) (x : B) => coin p x)).symm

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

lemma bernPos (hp : 0 < p) (hq : p < 1) (y : Word n) :
    0 ≤ bernoulliProductMass p n y := prod_nonneg fun i _ => by split <;> linarith

lemma clip (hp : 0 < p) (hq : p < 1) (Q : Word s → Word n) :
    ∃ f : Word s → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      uniformAverage f = overlap (samplerMass Q) (bernoulliProductMass p n) ∧
      ∀ g : Word n → ℝ, (∀ y, 0 ≤ g y) →
        uniformAverage (fun x => f x * g (Q x)) ≤ ∑ y, bernoulliProductMass p n y * g y := by
  classical
  let M := bernoulliProductMass p n
  let P := samplerMass Q
  let w := fun y => min (P y) (M y) / P y
  have pos (y) : 0 ≤ P y := by unfold P samplerMass uniformAverage; positivity
  have hw (y) : 0 ≤ w y ∧ w y ≤ 1 := by
    have hm : 0 ≤ M y := bernPos hp hq _
    refine ⟨div_nonneg (le_min (pos y) hm) (pos y),?_⟩
    rcases (pos y).eq_or_lt with h|h
    · simp [w,← h]
    exact (div_le_one h).mpr (min_le_left _ _)
  have ev (g : Word n → ℝ) : uniformAverage (fun x => w (Q x) * g (Q x)) =
      ∑ y, min (P y) (M y) * g y := by
    have e (y) : min (P y) (M y) * g y = P y * (w y * g y) := by
      rw [← mul_assoc]
      rcases (pos y).eq_or_lt with h|h
      · rw [← h,min_eq_left (show 0 ≤ M y from bernPos hp hq _),zero_mul, zero_mul, zero_mul]
      · rw [show P y * w y = _ from mul_div_cancel₀ _ h.ne']
    simp_rw [e]
    unfold P samplerMass uniformAverage
    simp_rw [div_mul_eq_mul_div,sum_mul]
    rw [← sum_div,sum_comm]
    simp
  refine ⟨fun x => w (Q x), fun x => hw _,?_,fun g hg => (ev g).trans_le ?_⟩
  · simpa only [mul_one,overlap,P,M] using ev (fun _ => 1)
  · exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (min_le_right _ _) (hg y)

def score (p : ℝ) (y z : Word n) (i : Fin n) := dev p (y i) * dev p (z i)
def test (p : ℝ) (v w : Word t) (y z : Word n) :=
  ∑ i, (score p y z i - (if v = w then p*(1-p) else 0))

lemma diag (hp : 0 < p) (hq : p < 1) (v : Word t) (r : ℝ) :
    ∑ y : Word n, bernoulliProductMass p n y * exp (r * test p v v y y) ≤
      exp (n * (width p ^ 2 * r ^ 2 / 8)) := by
  simp only [test,score,if_true]
  apply product hp hq (fun (_ : Fin n) b => dev p b * dev p b - p*(1-p))
  · intro i x y
    have a : p ≤ width p := le_max_left _ _
    have b : 1-p ≤ width p := le_max_right _ _
    rcases bits x with rfl|rfl <;> rcases bits y with rfl|rfl <;>
      rw [abs_le] <;> constructor <;> simp only [dev,bitReal,zero_ne_one,if_false,if_true] <;> nlinarith
  · intro i
    rw [sumBits]
    simp [coin,dev,bitReal]
    ring

lemma off (hp : 0 < p) (hq : p < 1) {v w : Word t} (h : v ≠ w) (y : Word n) (r : ℝ) :
    ∑ z : Word n, bernoulliProductMass p n z * exp (r * test p v w y z) ≤
      exp (n * (width p ^ 2 * r ^ 2 / 8)) := by
  simp only [test,score,if_neg h,sub_zero]
  apply product hp hq (fun i b => dev p (y i) * dev p b)
  · intro i x z
    have a : p ≤ width p := le_max_left _ _
    have b : 1-p ≤ width p := le_max_right _ _
    rcases bits x with rfl|rfl <;> rcases bits z with rfl|rfl <;>
      rcases bits (y i) with e|e <;> rw [e] <;>
      rw [abs_le] <;> constructor <;> simp only [dev,bitReal,zero_ne_one,if_false,if_true] <;> nlinarith
  · intro i
    rw [sumBits]
    simp [coin,dev,bitReal]
    ring

def W (f : Word s → ℝ) (a : Params s t) := ∏ v, f (V v a)
def S (Q : Word s → Word n) (p : ℝ) (a : Params s t) (z : Word t × Word t) :=
  test p z.1 z.2 (Q (V z.1 a)) (Q (V z.2 a))

lemma weighted (hp : 0 < p) (hq : p < 1) (Q : Word s → Word n) (f : Word s → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hc : ∀ g : Word n → ℝ, (∀ y, 0 ≤ g y) →
        uniformAverage (fun x => f x * g (Q x)) ≤ ∑ y, bernoulliProductMass p n y * g y)
    (r : ℝ) (z : Word t × Word t) :
    uniformAverage (fun a : Params s t => W f a * exp (r*S Q p a z)) ≤
      exp (n * (width p ^ 2 * r ^ 2 / 8)) := by
  obtain ⟨v,w⟩ := z
  have sub (a : Params s t) (T : Finset (Word t)) :
      W f a ≤ ∏ i ∈ T, f (V i a) :=
    prod_le_prod_of_subset_of_le_one (subset_univ T) (fun i _ => (hf _).1) (fun i _ _ => (hf _).2)
  by_cases he : v = w
  · subst w
    let g := fun y : Word n => exp (r * test p v v y y)
    refine le_trans ?_ ((hc g (fun _ => (exp_pos _).le)).trans (diag hp hq v r))
    rw [← singleV v (fun x => f x * g (Q x))]
    exact avmono fun a => mul_le_mul_of_nonneg_right (by simpa using sub a {v}) (exp_pos _).le
  let g := fun x y : Word s => f x * (f y * exp (r * test p v w (Q x) (Q y)))
  let C := exp (n * (width p ^ 2 * r ^ 2 / 8))
  calc
    _ ≤ uniformAverage (fun a : Params s t => g (V v a) (V w a)) := by
      apply avmono
      intro a
      unfold g
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by simpa [he] using sub a {v,w}) (exp_pos _).le
    _ = _ := doubleV v w he g
    _ ≤ uniformAverage (fun x => f x * C) := by
      apply avmono
      intro x
      unfold g
      rw [avmul]
      exact mul_le_mul_of_nonneg_left ((hc (fun y => exp (r * test p v w (Q x) y))
        (fun _ => (exp_pos _).le)).trans (off hp hq he (Q x) r)) (hf x).1
    _ ≤ _ := by
      have b := hc (fun _ => C) (fun _ => (exp_pos _).le)
      rwa [← sum_mul,lawSum,one_mul] at b

lemma lowerMean {δ : ℝ} (hd : 0 < δ) (Q : Word s → Word n)
    (hg : CubeGap t p δ Q) (a : Params s t) :
    n * (δ^2 - p*(1-p)/(2:ℝ)^t) ≤ uniformAverage (S Q p a) := by
  unfold S test
  rw [avsum]
  conv_lhs => rw [← Fintype.card_fin n, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro i _
  let b := fun v : Word t => bitReal (Q (V v a) i)
  have h : δ^2 ≤ (uniformAverage b - p)^2 := by
    rw [← sq_abs (uniformAverage b - p)]
    exact pow_le_pow_left₀ hd.le (hg a.1 a.2 i) 2
  apply le_trans (sub_le_sub h (le_refl _))
  let d := fun v => b v - p
  change _ ≤ uniformAverage (fun z : Word t × Word t =>
    d z.1 * d z.2 - if z.1 = z.2 then p*(1-p) else 0)
  have hK : (Fintype.card (Word t) : ℝ) = (2:ℝ)^t := by
    rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]; norm_cast
  unfold uniformAverage
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  simp_rw [sum_sub_distrib,← mul_sum, sum_ite_eq, if_pos (mem_univ _)]
  rw [← sum_mul, sum_const,card_univ,nsmul_eq_mul,hK]
  unfold d
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,hK]
  apply le_of_eq
  field_simp

lemma exponential [Nonempty A] (g : A → ℝ) (b : ℝ) (h : b ≤ uniformAverage g) :
    exp b ≤ uniformAverage (fun i => exp (g i)) := by
  have hl := avmono (f:=fun i => g i - b + 1) (g:=fun i => exp (g i) / exp b)
    (fun i => by rw [← Real.exp_sub]; exact Real.add_one_le_exp _)
  have hv : uniformAverage (fun i => g i - b + 1) = uniformAverage g - b + 1 := by
    unfold uniformAverage
    rw [sum_add_distrib,sum_sub_distrib,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul]
    field_simp
  have he : uniformAverage (fun i => exp (g i) / exp b) =
      uniformAverage (fun i => exp (g i)) / exp b := by
    unfold uniformAverage
    rw [← sum_div,div_right_comm]
  rw [hv,he,le_div_iff₀ (exp_pos _)] at hl
  exact (le_mul_of_one_le_left (exp_pos b).le (by linarith : 1 ≤ uniformAverage g - b + 1)).trans hl

lemma amplify (hp : 0 < p) (hq : p < 1) (Q : Word s → Word n) (f : Word s → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hc : ∀ g : Word n → ℝ, (∀ y, 0 ≤ g y) →
        uniformAverage (fun x => f x * g (Q x)) ≤ ∑ y, bernoulliProductMass p n y * g y)
    {δ : ℝ} (hd : 0 < δ) (hg : CubeGap t p δ Q) (r : ℝ) (hr : 0 ≤ r) :
    cubeAverage t f ≤ exp (n * (width p ^ 2 * r ^ 2 / 8) -
      r * (n * (δ^2 - p*(1-p)/(2:ℝ)^t))) := by
  let b := r * (n * (δ^2 - p*(1-p)/(2:ℝ)^t))
  let c := exp (n * (width p ^ 2 * r ^ 2 / 8))
  let G := fun (a : Params s t) z => W f a * exp (r*S Q p a z)
  have hm (a : Params s t) : exp b * W f a ≤ uniformAverage (G a) := by
    have he := exponential (fun z => r*S Q p a z) b
      (by rw [avmul]; exact mul_le_mul_of_nonneg_left (lowerMean hd Q hg a) hr)
    unfold G
    rw [avmul,mul_comm]
    exact mul_le_mul_of_nonneg_left he (prod_nonneg fun i _ => (hf _).1)
  have hb := avmono hm
  rw [avmul,swap G] at hb
  have hc' : uniformAverage (fun z => uniformAverage (fun a => G a z)) ≤ c :=
    (avmono (g:=fun _ => c) (fun z => weighted hp hq Q f hf hc r z)).trans_eq (avconst c)
  rw [Real.exp_sub,le_div_iff₀ (exp_pos _),mul_comm]
  have hcub : uniformAverage (W (s:=s) (t:=t) f) = cubeAverage t f := avpair _
  rw [← hcub]
  exact hb.trans hc'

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
open Amplify89 PolynomialSampling137.OneThird Finset

theorem solution (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (t : ℕ) (ht : 1 ≤ t) (δ : ℝ) (hδ : 0 < δ)
    (s n : ℕ) (Q : Word s → Word n) (hgap : CubeGap t p δ Q)
    (hthreshold : p * (1 - p) / (2 : ℝ) ^ t < δ ^ 2) :
    overlap (samplerMass Q) (bernoulliProductMass p n) ≤
      Real.exp (-(2 / ((max p (1 - p)) ^ 2 * (2 : ℝ) ^ t)) *
        (δ ^ 2 - p * (1 - p) / (2 : ℝ) ^ t) ^ 2 * (n : ℝ)) := by
  obtain ⟨f,hf,he,hc⟩ := clip hp0 hp1 Q
  let D := δ^2 - p*(1-p)/(2:ℝ)^t
  have hD : 0 < D := sub_pos.mpr hthreshold
  have hm : 0 < width p := hp0.trans_le (le_max_left _ _)
  let r := 4 * D / (width p)^2
  have hr : 0 ≤ r := by unfold r; positivity
  rw [← he]
  apply (pow_le_pow_iff_left₀ (div_nonneg (sum_nonneg fun x _ => (hf x).1) (by positivity))
    (Real.exp_pos _).le (show (2:ℕ)^t ≠ 0 by positivity)).mp
  refine (cubeLower t f hf).trans ((amplify hp0 hp1 Q f hf hc hδ hgap r hr).trans_eq ?_)
  rw [← Real.exp_nat_mul]
  push_cast
  congr 1
  change _ = (2:ℝ)^t * (-(2 / (width p ^ 2 * (2:ℝ)^t)) * D^2 * n)
  unfold r D
  field_simp
  <;> ring

end
