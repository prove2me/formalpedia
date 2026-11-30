-- Prove2me | solution 1 for PriceCapacities.LowerBound.proposition_B_3
-- status  : ACCEPTED   (prove)
-- author  : @sudarshan.shy
-- created : 2026-11-27T17:01:02.863049+00:00
-- url     : https://prove2.me/submissions/23c8fcb0-8b0e-40b4-90cf-70882c0ba1c4

import Theorems.hex_07.hex_59.Thm_PriceCapacities_LowerBound_proposition_B_1
import Theorems.hex_0e.hex_35.Thm_PriceCapacities_LowerBound_proposition_B_2
open PriceCapacities.LowerBound
open scoped BigOperators
noncomputable section
namespace EvenWalshProof

variable {d : ℕ}
private abbrev N (d : ℕ) := 2 ^ (d-1)
private abbrev Index (d : ℕ) := {S : Finset (Fin d) // Even S.card}
private abbrev Reps (d : ℕ) := Fin (N d) → Cube d

private theorem nofix (hd : 1 ≤ d) (v : Cube d) : v ≠ -v := by
  intro h
  let i : Fin d := ⟨0,hd⟩
  have hi := congrFun h i
  change v i = -(v i) at hi
  rcases Int.units_eq_one_or (v i) with h | h <;> simp [h] at hi

private def repPt (y : Reps d) (p : Fin (N d) × Bool) : Cube d :=
  if p.2 then y p.1 else -(y p.1)

private theorem repPt_mem (y : Reps d) (p : Fin (N d) × Bool) :
    y p.1 = repPt y p ∨ y p.1 = -(repPt y p) := by
  rcases p with ⟨a,b⟩
  cases b <;> simp [repPt]

private def pairEq (hd : 1 ≤ d) (y : Reps d)
    (hy : ∀ v : Cube d, ∃! a, y a = v ∨ y a = -v) :
    (Fin (N d) × Bool) ≃ Cube d := Equiv.ofBijective (repPt y) (by
  constructor
  · rintro ⟨a,b⟩ ⟨c,e⟩ h
    obtain ⟨i,_,hi⟩ := hy (repPt y (a,b))
    have h1 := hi a (repPt_mem y (a,b))
    have h2 := hi c (h ▸ repPt_mem y (c,e))
    have hac : a = c := h1.trans h2.symm
    subst c
    cases b <;> cases e <;> simp_all [repPt,nofix hd,Ne.symm (nofix hd (y a))] <;> first | exact nofix hd _ h.symm | exact nofix hd _ h
  · intro v
    obtain ⟨a,h,_⟩ := hy v
    rcases h with h | h
    · exact ⟨(a,true),h⟩
    · exact ⟨(a,false),by simp [repPt,h]⟩)

private theorem foldEven (hd : 1 ≤ d) (y : Reps d)
    (hy : ∀ v : Cube d, ∃! a, y a = v ∨ y a = -v)
    (h : Cube d → ℝ) (he : ∀ v, h (-v) = h v) :
    (∑ v, h v) = 2 * ∑ a, h (y a) := by
  rw [← (pairEq hd y hy).sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_bool]
  change h (y a) + h (-(y a)) = _
  rw [he,two_mul]

private theorem sgn_mul (u v : ℤˣ) : sgn (u*v) = sgn u * sgn v := by simp [sgn]
private theorem sgn_neg (u : ℤˣ) : sgn (-u) = -sgn u := by simp [sgn]
private theorem sgn_sq (u : ℤˣ) : sgn u ^ 2 = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [sgn,h]

private theorem parity_mul' (S : Finset (Fin d)) (x y : Cube d) :
    parity S (x*y) = parity S x * parity S y := by
  simp [parity,sgn_mul,Finset.prod_mul_distrib]

private theorem parity_sq (S : Finset (Fin d)) (v : Cube d) : parity S v ^ 2 = 1 := by
  simp only [parity,← Finset.prod_pow,sgn_sq,Finset.prod_const_one]

private theorem parity_neg' (S : Finset (Fin d)) (hS : Even S.card) (v : Cube d) :
    parity S (-v) = parity S v := by
  simp [parity, sgn_neg,Finset.prod_neg,hS.neg_one_pow]

private theorem card2 (hd : 1 ≤ d) : (2:ℝ)^d = 2 * (N d : ℝ) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  simp [N,pow_succ,mul_comm]

private theorem halforth (hd : 1 ≤ d) (y : Reps d)
    (hy : ∀ v : Cube d, ∃! a, y a = v ∨ y a = -v)
    (S T : Index d) :
    (∑ a, parity S.1 (y a) * parity T.1 (y a)) = if S = T then (N d : ℝ) else 0 := by
  have h := (proposition_B_1 d).1 S.1 T.1
  unfold cubeInner at h
  rw [foldEven hd y hy _ (fun v => by simp only [parity_neg' _ S.2,parity_neg' _ T.2]),
    card2 hd] at h
  have hn : (0:ℝ) < (N d : ℕ) := by positivity
  by_cases he : S = T
  · subst T; simp [parity_sq,← pow_two] at *
  · have hv : S.1 ≠ T.1 := fun e => he (Subtype.ext e)
    simp only [if_neg he,if_neg hv] at h ⊢
    field_simp at h; linarith

private def extend (hd : 1 ≤ d) (y : Reps d)
    (hy : ∀ v : Cube d, ∃! a, y a = v ∨ y a = -v) (v : Fin (N d) → ℝ) (x : Cube d) :=
  v (((pairEq hd y hy).symm x).1)

private theorem extend_pair (hd : 1 ≤ d) (y : Reps d) (hy : ∀ v : Cube d, ∃! a, y a = v ∨ y a = -v) (v : Fin (N d) → ℝ) (a b) :
    extend hd y hy v (repPt y (a,b)) = v a := by
  change v (((pairEq hd y hy).symm (pairEq hd y hy (a,b))).1) = _
  rw [Equiv.symm_apply_apply]

private def synthesis (y : Reps d) (c : Index d → ℝ) : Fin (N d) → ℝ :=
  fun a => ∑ S, c S * parity S.1 (y a)

private theorem onto (hd : 1 ≤ d) (y : Reps d) (hy : ∀ v : Cube d, ∃! a, y a = v ∨ y a = -v) (v : Fin (N d) → ℝ) :
    ∃ c, synthesis y c = v := by
  classical
  let h := extend hd y hy v
  have hrep (a : Fin (N d)) : h (y a) = v a := extend_pair hd y hy v a true
  have hneg (a : Fin (N d)) : h (-(y a)) = v a := extend_pair hd y hy v a false
  have he (s : Cube d) : h (-s) = h s := by
    obtain ⟨a,ha,_⟩ := hy s
    rcases ha with ha | ha
    · rw [← ha,hrep,hneg]
    · have hb : s = -(y a) := by simp [ha]
      rw [hb,neg_neg,hrep,hneg]
  refine ⟨fun S => PriceCapacities.LowerBound.fourierCoeff h S.1, ?_⟩
  funext a
  rw [← hrep a,(proposition_B_1 d).2 h |>.1 (y a)]
  unfold synthesis
  rw [← Finset.sum_subtype (Finset.univ.filter (fun S : Finset (Fin d) => Even S.card)) (p := fun S : Finset (Fin d) => Even S.card) (by simp) (fun S => PriceCapacities.LowerBound.fourierCoeff h S * parity S (y a))]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro S _ hS
  have hodd : Odd S.card := Nat.not_even_iff_odd.mp (by simpa using hS)
  rw [(proposition_B_2 d h).1 he S hodd,zero_mul]

private theorem norm_synth (hd : 1 ≤ d) (y : Reps d) (hy : ∀ v : Cube d, ∃! a, y a = v ∨ y a = -v) (c : Index d → ℝ) :
    (∑ a, (synthesis y c a)^2) = (N d : ℝ)*∑ S, c S ^ 2 := by
  classical
  unfold synthesis
  simp_rw [pow_two, Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (γ := Fin (N d))]
  apply Finset.sum_congr rfl
  intro S _
  calc
    _ = ∑ T, c S * c T * ∑ a, parity S.1 (y a) * parity T.1 (y a) := by
      apply Finset.sum_congr rfl
      intro T _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by simp [halforth hd y hy]; ring

private def translate (s : Cube d) : Cube d ≃ Cube d where
  toFun v := s*v
  invFun v := s*v
  left_inv v := by
    funext i
    rcases Int.units_eq_one_or (s i) with h | h <;> simp [Pi.mul_apply,h]
  right_inv v := by
    funext i
    rcases Int.units_eq_one_or (s i) with h | h <;> simp [Pi.mul_apply,h]

private theorem eigenvector (hd : 1 ≤ d) (y : Reps d) (hy : ∀ v : Cube d, ∃! a, y a = v ∨ y a = -v) (g : Cube d → ℝ)
    (hg : ∀ v, g (-v) = g v) (S : Index d) :
    (Matrix.of fun a b => g (y a*y b)).mulVec (fun a => parity S.1 (y a)) =
      ((N d : ℝ) * PriceCapacities.LowerBound.fourierCoeff g S.1) • fun a => parity S.1 (y a) := by
  classical
  funext a
  let s := y a
  change (∑ b, g (s*y b)*parity S.1 (y b)) = (N d : ℝ)*PriceCapacities.LowerBound.fourierCoeff g S.1 * parity S.1 s
  have hfold := foldEven hd y hy (fun v => g (s*v)*parity S.1 v)
    (fun v => by rw [mul_neg,hg,parity_neg' _ S.2])
  have hcube : (∑ v, g (s*v)*parity S.1 v) = parity S.1 s * ∑ v, g v * parity S.1 v := by
    rw [← (translate s).sum_comp (fun v => g (s*v)*parity S.1 v),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    change g (translate s (translate s v))*parity S.1 (s*v) = _
    have hi : translate s (translate s v) = v := (translate s).left_inv v
    rw [hi,parity_mul'];ring
  rw [hcube] at hfold
  unfold PriceCapacities.LowerBound.fourierCoeff cubeInner
  rw [card2 hd]
  have hn : (0:ℝ) < (N d : ℕ) := by positivity
  field_simp
  nlinarith [hfold,hcube]


private theorem singular (hd : 1 ≤ d) (y : Reps d)
    (hy : ∀ v : Cube d, ∃! a, y a = v ∨ y a = -v) (g : Cube d → ℝ)
    (hg : ∀ v, g (-v) = g v) :
    leastSingularValue (Matrix.of fun a b => g (y a * y b))
      = (N d : ℝ) * ⨅ S : Index d, |PriceCapacities.LowerBound.fourierCoeff g S.1| := by
  classical
  let A := Matrix.of fun a b => g (y a*y b)
  let n : ℝ := N d
  have hn : 0 < n := by dsimp [n,N]; positivity
  let w := fun S : Index d => PriceCapacities.LowerBound.fourierCoeff g S.1
  letI : Nonempty (Index d) := ⟨⟨∅,by simp⟩⟩
  obtain ⟨T,hT⟩ := exists_eq_ciInf_of_finite (f := fun S : Index d => |w S|)
  let e : Index d → Fin (N d) → ℝ := fun S a => parity S.1 (y a)
  have eigen (S : Index d) : A.mulVec (e S) = (n * w S) • e S := eigenvector hd y hy g hg S
  have eval (c : Index d → ℝ) : A.mulVec (synthesis y c) = synthesis y (fun S => c S * (n*w S)) := by
    funext a
    change (∑ b, A a b * ∑ S, c S * e S b) = ∑ S, c S * (n*w S) * e S a
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _
    have he := congrFun (eigen S) a
    change (∑ b, A a b * e S b) = n*w S*e S a at he
    rw [mul_assoc,← he,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _;ring
  let u : Fin (N d) → ℝ := fun a => e T a / Real.sqrt n
  have hu : ∑ a, u a ^ 2 = 1 := by
    simp only [u,e,div_pow,parity_sq,Real.sq_sqrt hn.le,Finset.sum_const, Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    change n * (1/n) = 1
    field_simp
  let U := {v : Fin (N d) → ℝ // ∑ a, v a ^ 2 = 1}
  letI : Nonempty U := ⟨⟨u,hu⟩⟩
  let obj := fun v : U => Real.sqrt (∑ a, (A.mulVec v.1 a)^2)
  change (⨅ v, obj v) = n * ⨅ S, |w S|
  rw [← hT]
  apply le_antisymm
  · apply ciInf_le_of_le (show BddBelow (Set.range obj) from ⟨0,by rintro _ ⟨v,rfl⟩;exact Real.sqrt_nonneg _⟩) ⟨u,hu⟩
    have hAu : A.mulVec u = (n*w T) • u := by
      have eu : u = (Real.sqrt n)⁻¹ • e T := by ext a; simp [u,div_eq_inv_mul]
      rw [eu,Matrix.mulVec_smul,eigen,smul_comm]
    change Real.sqrt (∑ a, (A.mulVec u a)^2) ≤ _
    have hs : (∑ a, (A.mulVec u a)^2) = (n*w T)^2 := by
      simp only [hAu,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,hu,mul_one]
    rw [hs,Real.sqrt_sq_eq_abs,abs_mul,abs_of_pos hn]
  · apply le_ciInf
    rintro ⟨v,hv⟩
    obtain ⟨c,rfl⟩ := onto hd y hy v
    change n * |w T| ≤ Real.sqrt (∑ a, (A.mulVec (synthesis y c) a)^2)
    rw [eval,norm_synth hd y hy]
    rw [norm_synth hd y hy] at hv
    change n * ∑ S, c S ^ 2 = 1 at hv
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    calc
      _ = n * ((n * |w T|)^2 * ∑ S, c S^2) := by rw [mul_left_comm, hv,mul_one]
      _ ≤ n * ∑ S, (c S * (n * w S))^2 := by
        apply mul_le_mul_of_nonneg_left _ hn.le
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro S _
        have hmin := hT.trans_le (ciInf_le (Set.finite_range _).bddBelow S)
        have hsq := pow_le_pow_left₀ (abs_nonneg (w T)) hmin 2
        rw [sq_abs,sq_abs] at hsq
        have hh := mul_le_mul_of_nonneg_left hsq (mul_nonneg (sq_nonneg n) (sq_nonneg (c S)))
        simp only [mul_pow,sq_abs]
        nlinarith only [hh]

end EvenWalshProof
open EvenWalshProof

theorem solution (d : ℕ) (hd : 1 ≤ d) (g : Cube d → ℝ) (hg : ∀ y, g (-y) = g y)
    (y : Fin (2 ^ (d - 1)) → Cube d) (hy : ∀ v : Cube d, ∃! a, y a = v ∨ y a = -v) :
    (∀ S T : Finset (Fin d), Even S.card → Even T.card → S ≠ T →
      ∑ a, parity S (y a) * parity T (y a) = 0) ∧
    (∀ S : Finset (Fin d), Even S.card → (fun a => parity S (y a)) ≠ 0) ∧
    Submodule.span ℝ {v : Fin (2 ^ (d - 1)) → ℝ |
      ∃ S : Finset (Fin d), Even S.card ∧ v = fun a => parity S (y a)} = ⊤ ∧
    (∀ S : Finset (Fin d), Even S.card →
      (Matrix.of fun a b => g (y a * y b)).mulVec (fun a => parity S (y a))
        = (((2 ^ (d - 1) : ℕ) : ℝ) * PriceCapacities.LowerBound.fourierCoeff g S) • (fun a => parity S (y a))) ∧
    leastSingularValue (Matrix.of fun a b => g (y a * y b))
      = ((2 ^ (d - 1) : ℕ) : ℝ) *
          ⨅ S : {S : Finset (Fin d) // Even S.card}, |PriceCapacities.LowerBound.fourierCoeff g S.1| := by
  classical
  refine ⟨?_,?_,?_,?_,singular hd y hy g hg⟩
  · intro S T hS hT hne
    simpa [hne,Subtype.ext_iff] using halforth hd y hy (⟨S,hS⟩ : Index d) ⟨T,hT⟩
  · intro S _ h
    let a : Fin (N d) := ⟨0,by dsimp [N]; positivity⟩
    have he := congrFun h a
    have hs := parity_sq S (y a)
    simp only [Pi.zero_apply] at he
    rw [he] at hs
    norm_num at hs
  · apply top_unique
    intro v _
    obtain ⟨c,rfl⟩ := onto hd y hy v
    change (fun a => ∑ S : Index d, c S * parity S.1 (y a)) ∈ _
    have he : (fun a => ∑ S : Index d, c S * parity S.1 (y a)) =
        ∑ S : Index d, c S • (fun a => parity S.1 (y a)) := by ext a; simp
    rw [he]
    exact Submodule.sum_mem _ (fun S _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨S.1,S.2,rfl⟩))
  · intro S hS
    exact eigenvector hd y hy g hg ⟨S,hS⟩

