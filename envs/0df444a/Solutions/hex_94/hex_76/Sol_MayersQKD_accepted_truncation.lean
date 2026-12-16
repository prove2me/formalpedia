-- Prove2me | solution 1 for MayersQKD.accepted_truncation
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T02:36:10.13072+00:00
-- url     : https://prove2.me/submissions/a50ec777-b8db-4fd9-bc22-3fd7617d19ef

import Mathlib
import Definitions.hex_e9.hex_13.Def_WildeQIT_FinDist
import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy
import Definitions.hex_11.hex_7b.Def_MayersQKD_Bits
import Definitions.hex_7f.hex_b7.Def_MayersQKD_Attack
import Definitions.hex_28.hex_5d.Def_MayersQKD_transcript
import Definitions.hex_b5.hex_02.Def_MayersQKD_testEffect
import Theorems.hex_a0.hex_7e.Thm_MayersQKD_trace_formulas
open MayersQKD MayersBC Matrix Classical
open scoped ComplexConjugate
set_option maxHeartbeats 800000
private abbrev Bit := ZMod 2
private noncomputable def χ (b : Bit) : ℂ := if b = 0 then 1 else -1

private lemma bitCases (b : Bit) : b = 0 ∨ b = 1 := by revert b; decide

private lemma chiAdd (x y : Bit) : χ (x + y) = χ x * χ y := by
  rcases bitCases x with rfl | rfl <;> rcases bitCases y with rfl | rfl <;>
    simp [χ, CharTwo.add_eq_zero]

private lemma chiStar (x : Bit) : star (χ x) = χ x := by unfold χ; split <;> simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma chiDot (x y : ι → Bit) : χ (x ⬝ᵥ y) = ∏ i, χ (x i * y i) := by
  unfold dotProduct
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp [χ]
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, chiAdd, ih]

private lemma orth (y : ι → Bit) :
    ∑ x : ι → Bit, χ (x ⬝ᵥ y) = if y = 0 then (Fintype.card (ι → Bit) : ℂ) else 0 := by
  split
  · rename_i h
    simp [h, χ]
  · rename_i h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    change y i ≠ 0 at hi
    simp_rw [chiDot]
    rw [← Fintype.prod_sum (fun j (b : Bit) => χ (b * y j))]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [← Equiv.sum_comp (ZMod.finEquiv 2).toEquiv (fun b => χ (b * y i)), Fin.sum_univ_two]
    change χ (0 * y i) + χ (1 * y i) = 0
    simp [χ, hi]

private lemma delta (y z : ι → Bit) :
    ∑ x : ι → Bit, χ (x ⬝ᵥ y) * χ (x ⬝ᵥ z) =
      if y = z then (Fintype.card (ι → Bit) : ℂ) else 0 := by
  have eq : y + z = 0 ↔ y = z := by simp [funext_iff, CharTwo.add_eq_zero]
  simp_rw [← chiAdd, ← dotProduct_add, orth, eq]

variable {n N r m : ℕ}
private noncomputable def fiber (f : HashMatrix r m N) (l : Fin r ⊕ Fin m → Bit) :=
  Finset.univ.filter fun x : Bits N => f *ᵥ x = l

private lemma fiberFourier (f : HashMatrix r m N) (l : Fin r ⊕ Fin m → Bit) (z : Bits N) :
    (Fintype.card (Fin r ⊕ Fin m → Bit) : ℂ) * (∑ x ∈ fiber f l, χ (z ⬝ᵥ x)) =
    ∑ u : Fin r ⊕ Fin m → Bit, χ (u ⬝ᵥ l) * ∑ x : Bits N, χ (x ⬝ᵥ (u ᵥ* f + z)) := by
  unfold fiber
  rw [Finset.sum_filter, Finset.mul_sum]
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have he (u : Fin r ⊕ Fin m → Bit) :
      χ (u ⬝ᵥ l) * χ (x ⬝ᵥ (u ᵥ* f + z)) =
        χ (u ⬝ᵥ (f *ᵥ x)) * χ (u ⬝ᵥ l) * χ (z ⬝ᵥ x) := by
    rw [dotProduct_comm x, add_dotProduct, chiAdd, dotProduct_mulVec]
    ring
  simp_rw [he, ← Finset.sum_mul, delta]
  split <;> simp

private lemma same (f : HashMatrix r m N) (l l' : Fin r ⊕ Fin m → Bit) (z : Bits N)
    (hz : ∀ u, u ≠ 0 → u ᵥ* f ≠ z) :
    ∑ x ∈ fiber f l, χ (z ⬝ᵥ x) = ∑ x ∈ fiber f l', χ (z ⬝ᵥ x) := by
  apply mul_left_cancel₀ (show (Fintype.card (Fin r ⊕ Fin m → Bit) : ℂ) ≠ 0 by exact_mod_cast (Fintype.card_pos (α := Fin r ⊕ Fin m → Bit)).ne')
  rw [fiberFourier, fiberFourier]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : u = 0
  · simp [h]
  have he : u ᵥ* f + z ≠ 0 := by
    intro hh
    apply hz u h
    funext i
    simpa only [Pi.add_apply,Pi.zero_apply,CharTwo.add_eq_zero] using congrFun hh i
  rw [orth, if_neg he, mul_zero, mul_zero]

private lemma weighted {I H : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : HashMatrix r m N) (l l' : Fin r ⊕ Fin m → Bit) (a : I → Bits N) (v : I → H)
    (h : ∀ i j, v i ≠ 0 → v j ≠ 0 → ∀ u, u ≠ 0 → u ᵥ* f ≠ a i + a j) :
    let state := fun x : Bits N => ∑ i, χ (a i ⬝ᵥ x) • v i
    ∑ x ∈ fiber f l, ‖state x‖^2 = ∑ x ∈ fiber f l', ‖state x‖^2 := by
  intro state
  have he (s : Fin r ⊕ Fin m → Bit) :
      ∑ x ∈ fiber f s, inner ℂ (state x) (state x) =
        ∑ i, ∑ j, inner ℂ (v i) (v j) * ∑ x ∈ fiber f s, χ ((a i + a j) ⬝ᵥ x) := by
    have ex (x : Bits N) : inner ℂ (state x) (state x) =
        ∑ i, ∑ j, inner ℂ (v i) (v j) * χ ((a i + a j) ⬝ᵥ x) := by
      unfold state
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hc (x : Bit) : conj (χ x) = χ x := chiStar x
      rw [inner_smul_left,inner_smul_right,hc,add_dotProduct,chiAdd]
      ring
    simp_rw [ex, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have eq : ∑ x ∈ fiber f l, inner ℂ (state x) (state x) =
      ∑ x ∈ fiber f l', inner ℂ (state x) (state x) := by
    rw [he,he]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : v i = 0
    · simp [hi]
    by_cases hj : v j = 0
    · simp [hj]
    rw [same f l l' _ (h i j hi hj)]
  have hx (x : H) : (inner ℂ x x).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  simpa only [Complex.re_sum, hx] using congrArg Complex.re eq
private noncomputable def loc (E : Finset (Fin n)) (h : E.card = N) := (E.orderIsoOfFin h).toEquiv
private noncomputable def readE (E : Finset (Fin n)) (h : E.card = N) (w : Bits n) : Bits N :=
  fun i => w (loc E h i)
private noncomputable def put (E : Finset (Fin n)) (h : E.card = N) (u : Bits n) (x : Bits N) : Bits n :=
  fun i => if hi : i ∈ E then x ((loc E h).symm ⟨i,hi⟩) else u i

private lemma readPut (E : Finset (Fin n)) (h : E.card = N) (u : Bits n) (x : Bits N) :
    readE E h (put E h u x) = x := by
  funext i
  simp [readE,put,(loc E h i).property]

private lemma putRead (E : Finset (Fin n)) (h : E.card = N) (w : Bits n) :
    put E h (offBlock E w) (readE E h w) = w := by
  funext i; by_cases hi : i ∈ E <;> simp [put,readE,offBlock,hi]

private lemma restrictEq (E : Finset (Fin n)) (h : E.card = N) (w : Bits n) :
    restrictTo N E w = readE E h w := by
  funext i; unfold restrictTo; rw [dif_pos h]; rfl

private lemma smallWeight (E : Finset (Fin n)) (h : E.card = N) (a b w : Bits n) :
    hammingNorm (readE E h a + readE E h b) ≤ posDist E a w + posDist E b w := by
  unfold hammingNorm posDist
  refine le_trans ?_ (Finset.card_union_le _ _)
  apply Finset.card_le_card_of_injOn (fun i => (loc E h i).val) _
    (Subtype.val_injective.comp (loc E h).injective).injOn
  intro i hi
  have ht := (Finset.mem_filter.mp hi).2
  simp only [Pi.add_apply,readE,ne_eq,CharTwo.add_eq_zero] at ht
  simp only [Finset.mem_coe,Finset.mem_union,Finset.mem_filter,(loc E h i).property,true_and]
  by_cases ha : a (loc E h i) = w (loc E h i)
  · exact Or.inr fun hb => ht (ha.trans hb.symm)
  exact Or.inl ha
private lemma changeBit (x y : Bit) (a t : Bool) (h : a ≠ t) :
    bb84Amp a x y = ∑ b : Bit,
      χ (b*x) * ((Real.sqrt 2 : ℂ)⁻¹ * bb84Amp t b y) := by
  rw [← Equiv.sum_comp (ZMod.finEquiv 2).toEquiv _, Fin.sum_univ_two]
  have hs : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
  have h0 : (ZMod.finEquiv 2).toEquiv 0 = 0 := rfl
  have h1 : (ZMod.finEquiv 2).toEquiv 1 = 1 := rfl
  rw [h0,h1]
  rcases bitCases x with rfl | rfl <;> rcases bitCases y with rfl | rfl <;>
    cases a <;> cases t <;> first | contradiction | (simp [bb84Amp, χ, show (1:Bit).val = 1 by rfl] <;> field_simp <;> ring_nf <;> norm_num [hs])

private noncomputable def amp (a t : Bool) (x b : Bit) : ℂ :=
  if a = t then (if b = x then 1 else 0) else χ (b*x) * (Real.sqrt 2 : ℂ)⁻¹

private lemma expandBit (x y : Bit) (a t : Bool) :
    bb84Amp a x y = ∑ b : Bit, amp a t x b * bb84Amp t b y := by
  by_cases h : a = t
  · subst a; simp [amp,ite_mul]
  rw [changeBit x y a t h]
  simp only [amp,if_neg h,mul_assoc]

private lemma expandAll (θ φ : Bases n) (w : Bits n) :
    bb84State θ w = ∑ b : Bits n, (∏ i, amp (θ i) (φ i) (w i) (b i)) • bb84State φ b := by
  ext y
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,bb84State,WithLp.ofLp_toLp]
  conv_lhs =>
    enter [2,i]
    rw [expandBit _ _ _ (φ i)]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

private noncomputable def baseAmp (θ φ : Bases n) (E : Finset (Fin n)) (u b : Bits n) :=
  ∏ i, if i ∈ E then (Real.sqrt 2 : ℂ)⁻¹ else amp (θ i) (φ i) (u i) (b i)

private lemma expandBlock (θ φ : Bases n) (E : Finset (Fin n)) (h : E.card = N)
    (hop : ∀ i ∈ E, θ i ≠ φ i) (u : Bits n) (x : Bits N) :
    bb84State θ (put E h u x) = ∑ b : Bits n, χ (readE E h b ⬝ᵥ x) •
      (baseAmp θ φ E u b • bb84State φ b) := by
  rw [expandAll θ φ]
  apply Finset.sum_congr rfl
  intro b _
  rw [← mul_smul, chiDot]
  have he : (∏ j, χ (readE E h b j * x j)) =
      ∏ i : Fin n, if hi : i ∈ E then χ (b i * x ((loc E h).symm ⟨i,hi⟩)) else 1 := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ E)]
    have ho (i : {i // i ∉ E}) : i.val ∉ E := i.property
    simp only [dif_pos (Subtype.property _), dif_neg (ho _), Finset.prod_const_one, mul_one]
    apply Finset.prod_bij' (fun j _ => loc E h j) (fun i _ => (loc E h).symm i)
    · intro _ _; simp
    · intro _ _; simp
    · exact fun _ _ => (loc E h).symm_apply_apply _
    · exact fun _ _ => (loc E h).apply_symm_apply _
    · intro j _; simp [readE]
  rw [he,baseAmp,← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ E
  · simp [amp,hop i hi,hi,put]
  · simp [put,hi]

private lemma projected {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : Photons n →ₗ[ℂ] H) (θ φ : Bases n) (E : Finset (Fin n)) (h : E.card = N)
    (hop : ∀ i ∈ E, θ i ≠ φ i) (u w : Bits n) (τ : ℝ)
    (f : HashMatrix r m N) (hd : ∀ z, z ≠ 0 → 2*τ < (hammingNorm (vecMul z f) : ℝ))
    (l l' : Fin r ⊕ Fin m → Bit) :
    let U := T.comp (LinearMap.id - proj false φ w E τ)
    ∑ x ∈ fiber f l, ‖U (bb84State θ (put E h u x))‖^2 =
    ∑ x ∈ fiber f l', ‖U (bb84State θ (put E h u x))‖^2 := by
  intro U
  let v := fun b : Bits n => U (baseAmp θ φ E u b • bb84State φ b)
  have low (b : Bits n) (hb : v b ≠ 0) : (posDist E b w : ℝ) ≤ τ := by
    by_contra! hh
    have hm : bb84State φ b ∈ Lsub false φ w E τ :=
      Submodule.subset_span ⟨b,rfl,hh⟩
    have hp : proj false φ w E τ (bb84State φ b) = bb84State φ b :=
      Submodule.starProjection_eq_self_iff.mpr hm
    apply hb
    unfold v
    rw [map_smul]
    have hz : U (bb84State φ b) = 0 := by
      change T (bb84State φ b - proj false φ w E τ (bb84State φ b)) = 0
      rw [hp,sub_self,map_zero]
    rw [hz,smul_zero]
  have hx (x : Bits N) : U (bb84State θ (put E h u x)) =
      ∑ b, χ (readE E h b ⬝ᵥ x) • v b := by
    rw [expandBlock θ φ E h hop, map_sum]
    exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _
  simp_rw [hx]
  apply weighted f l l' (readE E h) v
  intro a b ha hb z hz eq
  have ht := hd z hz
  rw [eq] at ht
  have hu : (hammingNorm (readE E h a + readE E h b) : ℝ) ≤
      (posDist E a w : ℝ) + posDist E b w := by exact_mod_cast smallWeight E h a b w
  linarith [low a ha,low b hb]

section
variable (A : Attack n r m) (δ : ℝ) (s : A.Seed) (what : Bits n)
    (R : Finset (Fin n)) (θ : Bases n) (E0 E : Finset (Fin n))
    (f : HashMatrix r m (blockLen n)) (sv : Bits r) (av : Bits m) (u : Bits n) (y : A.Y)

private def recT : Transcript A.Seed n r m :=
  (s, what, R, some (θ, some ((E0,E), true, f, sv, av, u)))

local notation "ttv" => recT A s what R θ E0 E f sv av u

private noncomputable def raw (b : Bits m) : Finset (Bits n) :=
  Finset.univ.filter fun w => transcript A δ b w θ R f true s what = ttv

private def label (sv : Bits r) (av b : Bits m) : Fin r ⊕ Fin m → Bit :=
  Sum.elim sv (b + av)

private lemma labelEq (sv : Bits r) (av b : Bits m) (x : Fin r ⊕ Fin m → Bit) :
    ((fun i => x (Sum.inl i)) = sv ∧ b + (fun i => x (Sum.inr i)) = av) ↔
      x = label sv av b := by
  have inv (a : Bits m) : b + (b+a) = a := by
    funext i
    simp [← add_assoc, CharTwo.add_eq_zero]
  constructor
  · rintro ⟨hs,ha⟩
    funext i
    cases i with
    | inl j => exact congrFun hs j
    | inr j =>
      rw [← ha]
      unfold label
      rw [inv]
      rfl
  · intro hx
    subst x
    exact ⟨rfl,inv av⟩

local notation "setW" => raw A δ s what R θ E0 E f sv av u
private lemma rawIff (b : Bits m) (w : Bits n) :
    w ∈ setW b ↔ A.sel s what R θ = some (E0,E) ∧
      TestAccepted δ θ (A.commit s) w what R ∧ offBlock E w = u ∧
      f *ᵥ restrictTo (blockLen n) E w = label sv av b := by
  unfold raw
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _), ← labelEq]
  unfold transcript recT
  by_cases ht : TestAccepted δ θ (A.commit s) w what R
  · cases hs : A.sel s what R θ with
    | none => simp [ht]
    | some pair =>
      by_cases hp : pair = (E0,E)
      · subst pair; simp [ht]; tauto
      · simp [hp,ht]
  · simp [ht]

private lemma acceptedOff (w : Bits n) (hv : IsValidPair θ (A.commit s) R E0 E) :
    TestAccepted δ θ (A.commit s) (offBlock E w) what R ↔
    TestAccepted δ θ (A.commit s) w what R := by
  have he : R.filter (fun i => θ i = A.commit s i ∧ offBlock E w i ≠ what i) =
      R.filter (fun i => θ i = A.commit s i ∧ w i ≠ what i) := by
    apply Finset.filter_congr
    intro i hi
    have hn : i ∉ E := fun h => (Finset.mem_sdiff.mp (hv.2.1 h)).2 hi
    simp [offBlock,hn]
  unfold TestAccepted testErrors
  rw [he]

private lemma pairOK (hs : A.sel s what R θ = some (E0,E)) :
    IsValidPair θ (A.commit s) R E0 E := by
  have h := A.sel_valid s what R θ
  rw [hs] at h
  exact h

private lemma rawBlock (b : Bits m) (F : Bits n → ℝ)
    (hs : A.sel s what R θ = some (E0,E))
    (ht : TestAccepted δ θ (A.commit s) u what R) (hu : offBlock E u = u)
    (h : E.card = blockLen n) :
    ∑ w ∈ setW b, F w =
      ∑ x ∈ fiber f (label sv av b), F (put E h u x) := by
  have hv := pairOK A s what R θ E0 E hs
  apply Finset.sum_bij' (fun w _ => readE E h w) (fun x _ => put E h u x)
  · intro w hw
    have ha := ((rawIff A δ s what R θ E0 E f sv av u b w).mp hw).2.2.2
    rw [restrictEq E h] at ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩
  · intro x hx
    have ho : offBlock E (put E h u x) = u := by
      refine Eq.trans ?_ hu
      funext i; by_cases hi : i ∈ E <;> simp [offBlock,put,hi]
    rw [rawIff]
    refine ⟨hs,?_,ho,?_⟩
    · rw [← acceptedOff A δ s what R θ E0 E _ hv,ho]
      exact ht
    · rw [restrictEq E h,readPut]
      exact (Finset.mem_filter.mp hx).2
  · intro w hw
    have ho := ((rawIff A δ s what R θ E0 E f sv av u b w).mp hw).2.2.1
    rw [← ho,putRead]
  · exact fun x _ => readPut E h u x
  · intro w hw
    have ho := ((rawIff A δ s what R θ E0 E f sv av u b w).mp hw).2.2.1
    rw [← ho,putRead]

private lemma compareRaw (ε : ℝ)
    (hd : ∀ z : Fin r ⊕ Fin m → ZMod 2, z ≠ 0 →
      2 * (ε * n) < (hammingNorm (Matrix.vecMul z f) : ℝ))
    (b b' : Bits m) :
    let T := (A.K ttv y).comp (A.M s what)
    let U := T.comp (LinearMap.id - proj false (A.commit s) what E (ε*n))
    ∑ w ∈ setW b, ‖U (bb84State θ w)‖^2 =
    ∑ w ∈ setW b', ‖U (bb84State θ w)‖^2 := by
  intro T U
  by_cases ok : A.sel s what R θ = some (E0,E) ∧
      TestAccepted δ θ (A.commit s) u what R ∧ offBlock E u = u
  · obtain ⟨hs,ht,hu⟩ := ok
    have hv := pairOK A s what R θ E0 E hs
    have h := hv.2.2.2
    have hop (i) (hi : i ∈ E) : θ i ≠ A.commit s i :=
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hv.2.1 hi)).1).2
    have he (l) := rawBlock A δ s what R θ E0 E f sv av u l
      (fun w => ‖U (bb84State θ w)‖^2) hs ht hu h
    rw [he b,he b']
    exact projected T θ (A.commit s) E h hop u what (ε*n) f hd _ _
  · have empty (l) : setW l = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro w hw
      obtain ⟨hs,ht,ho,_⟩ := (rawIff A δ s what R θ E0 E f sv av u l w).mp hw
      apply ok
      rw [← ho]
      refine ⟨hs,(acceptedOff A δ s what R θ E0 E w (pairOK A s what R θ E0 E hs)).mpr ht,?_⟩
      funext i; by_cases hi : i ∈ E <;> simp [offBlock,hi]
    simp [empty]
end
private lemma orthoBit (t : Bool) (a b : ZMod 2) :
    ∑ x, bb84Amp t b x * conj (bb84Amp t a x) = if a = b then (1:ℂ) else 0 := by
  rw [← (ZMod.finEquiv 2).toEquiv.sum_comp, Fin.sum_univ_two]
  have z : (ZMod.finEquiv 2).toEquiv 0 = 0 := rfl
  have o : (ZMod.finEquiv 2).toEquiv 1 = 1 := rfl
  rw [z,o]
  have sq : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have nz : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
  have bit (i : ZMod 2) : i = 0 ∨ i = 1 := by revert i; decide
  rcases bit a with rfl|rfl <;> rcases bit b with rfl|rfl <;> cases t <;>
    simp [bb84Amp] <;> field_simp <;> ring_nf <;> norm_num [sq, show (1 : ZMod 2).val = 1 by rfl]


private lemma orthoState (θ : Bases N) (a b : Bits N) :
    inner ℂ (bb84State θ a) (bb84State θ b) = if a = b then (1:ℂ) else 0 := by
  rw [PiLp.inner_apply]
  change ∑ x : Bits N, (∏ i, bb84Amp (θ i) (b i) (x i)) *
    conj (∏ i, bb84Amp (θ i) (a i) (x i)) = _
  simp only [map_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i x => bb84Amp (θ i) (b i) x * conj (bb84Amp (θ i) (a i) x))]
  simp_rw [orthoBit]
  rw [Finset.prod_ite_zero]
  simp [funext_iff]

private lemma complete (A : Attack n r m) (t : Transcript A.Seed n r m)
    (v : EuclideanSpace ℂ A.Mem) :
    ∑ y, ‖A.K t y v‖^2 = ‖v‖^2 := by
  have h := A.K_complete t
  unfold IsMeasurement at h
  have eq : ∑ y, inner ℂ (A.K t y v) (A.K t y v) = inner ℂ v v := by
    simp_rw [← LinearMap.adjoint_inner_right]
    change ∑ y, inner ℂ v ((LinearMap.adjoint (A.K t y) ∘ₗ A.K t y) v) = _
    rw [← inner_sum, ← LinearMap.sum_apply, h, LinearMap.id_apply]
  have hx (x : EuclideanSpace ℂ A.Mem) : (inner ℂ x x).re = ‖x‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  simpa only [Complex.re_sum,hx] using congrArg Complex.re eq

private lemma measureSum (A : Attack n r m) (s : A.Seed) (θ : Bases n) (a : Bits n) :
    ∑ w, ‖A.M s w (bb84State θ a)‖^2 = 1 := by
  let ψ := bb84State θ a
  have complete := A.M_complete s
  unfold IsMeasurement at complete
  have he : ∑ w, inner ℂ (A.M s w ψ) (A.M s w ψ) = 1 := by
    simp_rw [← LinearMap.adjoint_inner_right]
    change ∑ w, inner ℂ ψ ((LinearMap.adjoint (A.M s w) ∘ₗ A.M s w) ψ) = _
    rw [← inner_sum, ← LinearMap.sum_apply, complete, LinearMap.id_apply, orthoState, if_pos rfl]
  have hx (x : EuclideanSpace ℂ A.Mem) : (inner ℂ x x).re = ‖x‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  simpa only [Complex.re_sum,hx,Complex.one_re] using congrArg Complex.re he

private noncomputable def projMass (A : Attack n r m) (δ ε : ℝ) (s : A.Seed) (c : Bool)
    (θ : Bases n) (R : Finset (Fin n)) (w : Bits n) : ℝ :=
  (1/8:ℝ)^n * ∑ a : Bits n, ‖A.M s w (proj true (A.commit s) w
    (T0 θ (A.commit s) ∩ R) (δ*n) (P0 A ε s w R θ c (bb84State (A.commit s) a)))‖^2

private lemma sandwich (A : Attack n r m) (δ : ℝ) (s : A.Seed) (pass : Bool)
    (θ : Bases n) (R : Finset (Fin n)) (what : Bits n) (Q : Photons n →ₗ[ℂ] Photons n)
    (hs : ∀ x y, inner ℂ (Q x) y = inner ℂ x (Q y)) :
    prepTrace (fun w θ' => Q ∘ₗ testEffect A δ s pass θ R what w θ' ∘ₗ Q) =
      (((1/8:ℝ)^n * ∑ w ∈ Finset.univ.filter
        (fun w => TestAccepted δ θ (A.commit s) w what R ↔ pass = true),
        ‖A.M s what (Q (bb84State θ w))‖^2 : ℝ) : ℂ) := by
  unfold prepTrace
  have hc : ((1/8:ℝ) : ℂ)^n = (1/4:ℂ)^n * (1/2:ℂ)^n := by
    rw [← mul_pow]; norm_num
  rw [Complex.ofReal_mul, Complex.ofReal_pow, hc, mul_assoc, Finset.sum_filter,
    Complex.ofReal_sum]
  apply congrArg (fun z : ℂ => (1/4:ℂ)^n * z)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [Fintype.sum_eq_single θ]
  · by_cases h : TestAccepted δ θ (A.commit s) w what R ↔ pass = true
    · simp only [LinearMap.comp_apply, testEffect, h, and_self, if_true, LinearMap.smul_apply]
      rw [← hs, inner_smul_right, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
        Complex.ofReal_pow]
      rfl
    · simp [testEffect,h]
  · intro θ' h
    simp [testEffect,h]

private lemma aliceForm (A : Attack n r m) (δ ε : ℝ) (s : A.Seed) (c : Bool)
    (θ : Bases n) (R : Finset (Fin n)) (w : Bits n) :
    projMass A δ ε s c θ R w =
      (1/8:ℝ)^n * ∑ x ∈ Finset.univ.filter (fun x => TestAccepted δ θ (A.commit s) x w R),
        ‖A.M s w (P0 A ε s w R θ c (bb84State θ x))‖^2 := by
  have hs := sandwich A δ s true θ R w (P0 A ε s w R θ c)
    (Submodule.inner_starProjection_left_eq_right
      (Lsub false (A.commit s) w (EcOf A s w R θ c) (ε*n)))
  rw [(trace_formulas A δ ε s c true θ R w).2.2] at hs
  apply Complex.ofReal_injective
  simpa only [projMass,iff_true] using hs


private abbrev Mat (n r m : ℕ) := HashMatrix r m (blockLen n)
private abbrev Idx (A : Attack n r m) :=
  Bits n × Bases n × Finset (Fin n) × Mat n r m × Bits n × A.Y
private def Bad (d : ℝ) (f : HashMatrix r m N) :=
  ∃ z : Fin r ⊕ Fin m → ZMod 2, z ≠ 0 ∧ (hammingNorm (vecMul z f) : ℝ) ≤ d*N
private noncomputable def coeff (n r m : ℕ) :=
  (1/8:ℝ)^n * (1/2:ℝ)^((r+m)*blockLen n)

section
variable (A : Attack n r m) (δ ε d : ℝ) (s : A.Seed) (b : Bits m)
private noncomputable def seen : Idx A → View A
  | (x,θ,R,f,w,y) => (transcript A δ b x θ R f true s w,y)
private def okRun : Idx A → Prop
  | (x,θ,R,_,w,_) => TestAccepted δ θ (A.commit s) x w R
private noncomputable def actual : Idx A → ℝ
  | (x,θ,R,f,w,y) => coeff n r m *
    ‖A.K (transcript A δ b x θ R f true s w) y (A.M s w (bb84State θ x))‖^2
private noncomputable def errorWt : Idx A → ℝ
  | (x,θ,R,f,w,y) => if TestAccepted δ θ (A.commit s) x w R then coeff n r m *
    ‖A.K (transcript A δ b x θ R f true s w) y
      (A.M s w (P0 A ε s w R θ true (bb84State θ x)))‖^2 else 0
private noncomputable def ideal : Idx A → ℝ
  | (x,θ,R,f,w,y) => if Bad d f then 0 else
    if TestAccepted δ θ (A.commit s) x w R then coeff n r m *
    ‖A.K (transcript A δ b x θ R f true s w) y
      (A.M s w (bb84State θ x - P0 A ε s w R θ true (bb84State θ x)))‖^2 else 0
private noncomputable def push {I V : Type} [Fintype I] [DecidableEq V] (g : I → V) (p : I → ℝ) (v : V) :=
  ∑ i, if g i = v then p i else 0
private noncomputable def refWt :=
  push (seen A δ s b) (ideal A δ ε d s b)
private noncomputable def trueWt :=
  push (seen A δ s b) (fun i => if okRun A δ s i then actual A δ s b i else 0)

private lemma commonX (hd : 2*(ε*n) ≤ d * blockLen n) (b' : Bits m)
    (v : View A) (θ : Bases n) (R : Finset (Fin n)) (f : Mat n r m) (w : Bits n) (y : A.Y) :
    let F := fun (l : Bits m) (x : Bits n) =>
      if seen A δ s l (x,θ,R,f,w,y) = v then ideal A δ ε d s l (x,θ,R,f,w,y) else 0
    ∑ x, F b x = ∑ x, F b' x := by
  intro F
  by_cases hf : Bad d f
  · simp [F,ideal,hf]
  have hdist (z : Fin r ⊕ Fin m → ZMod 2) (hz : z ≠ 0) :
      2*(ε*n) < (hammingNorm (vecMul z f) : ℝ) :=
    hd.trans_lt (lt_of_not_ge fun h => hf ⟨z,hz,h⟩)
  cases hs : A.sel s w R θ with
  | none => simp [F,seen,ideal,transcript,hs]
  | some pair =>
    obtain ⟨E0,E⟩ := pair
    by_cases hv : ∃ sv av u, v = (recT A s w R θ E0 E f sv av u,y)
    · obtain ⟨sv,av,u,rfl⟩ := hv
      let t := recT A s w R θ E0 E f sv av u
      let U := ((A.K t y).comp (A.M s w)).comp
        (LinearMap.id - proj false (A.commit s) w E (ε*n))
      have H (l : Bits m) : ∑ x, F l x = coeff n r m *
          ∑ x ∈ raw A δ s w R θ E0 E f sv av u l, ‖U (bb84State θ x)‖^2 := by
        rw [raw, Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases ht : transcript A δ l x θ R f true s w = t
        · have ha := ((rawIff A δ s w R θ E0 E f sv av u l x).mp
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩)).2.1
          unfold t at ht
          simp only [F,seen,ideal,ht,hf,ha,if_false,if_true,U,t,LinearMap.comp_apply,
            LinearMap.sub_apply,LinearMap.id_apply,P0,EcOf,hs]
        · unfold t at ht
          simp [F,seen,ht]
      rw [H,H]
      exact congrArg (fun z => coeff n r m * z)
        (compareRaw A δ s w R θ E0 E f sv av u y ε hdist b b')
    · have H (l : Bits m) (x : Bits n) : F l x = 0 := by
        by_cases ha : TestAccepted δ θ (A.commit s) x w R
        · have hn : seen A δ s l (x,θ,R,f,w,y) ≠ v := by
            intro he
            apply hv
            let a := f.mulVec (restrictTo (blockLen n) E x)
            refine ⟨fun i => a (Sum.inl i), l + fun i => a (Sum.inr i), offBlock E x, he.symm.trans ?_⟩
            simp [seen,transcript,hs,ha,recT,a]
          exact if_neg hn
        · simp [F,ideal,ha]
      simp [H]

private lemma common (hd : 2*(ε*n) ≤ d * blockLen n) (v : View A) :
    refWt A δ ε d s b v = refWt A δ ε d s 0 v := by
  unfold refWt push
  simp only [Fintype.sum_prod_type]
  iterate 5
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
  rename_i θ _ R _ f _ w _ y _
  exact commonX A δ ε d s b hd 0 v θ R f w y
end

private abbrev matrixOf (A : Attack n r m) (i : Idx A) := i.2.2.2.1
private lemma totalSet (A : Attack n r m) (δ : ℝ) (s : A.Seed) (b : Bits m)
    (S : Finset (Mat n r m)) :
    (∑ i, if matrixOf A i ∈ S then actual A δ s b i else 0) =
      (S.card : ℝ) / (2:ℝ)^((r+m)*blockLen n) := by
  have hb : (Fintype.card (Bits n) : ℝ) = 2^n := by simp [Bits,ZMod.card]
  have ht : (Fintype.card (Bases n) : ℝ) = 2^n := by simp [Bases]
  have hr : (Fintype.card (Finset (Fin n)) : ℝ) = 2^n := by simp
  simp only [Fintype.sum_prod_type, matrixOf, actual]
  have aux (x : Bits n) (θ : Bases n) (R : Finset (Fin n)) (f : Mat n r m) :
      (∑ w, ∑ y, if f ∈ S then coeff n r m *
        ‖A.K (transcript A δ b x θ R f true s w) y (A.M s w (bb84State θ x))‖^2 else 0) =
        if f ∈ S then coeff n r m else 0 := by
    by_cases hf : f ∈ S
    · simp only [hf, if_true, ← Finset.mul_sum, complete, measureSum, mul_one]
    · simp [hf]
  simp_rw [aux]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,hb,ht,hr,coeff,
    div_pow,one_pow,show (8:ℝ)^n = 2^n*2^n*2^n by rw [← mul_pow, ← mul_pow]; norm_num]
  field_simp

private lemma cardMat : (Fintype.card (Mat n r m) : ℝ) = 2^((r+m)*blockLen n) := by
  change (Fintype.card ((Fin r ⊕ Fin m) → Fin (blockLen n) → ZMod 2) : ℝ) = _
  simp [ZMod.card, ← pow_mul, Nat.mul_comm]

private def rearrange (A : Attack n r m) :
    (Bases n × Finset (Fin n) × Bits n × Bits n × Mat n r m × A.Y) ≃ Idx A where
  toFun | (θ,R,w,x,f,y) => (x,θ,R,f,w,y)
  invFun | (x,θ,R,f,w,y) => (θ,R,w,x,f,y)
  left_inv := by rintro ⟨_,_,_,_,_,_⟩; rfl
  right_inv := by rintro ⟨_,_,_,_,_,_⟩; rfl

private lemma errorSum (A : Attack n r m) (δ ε : ℝ) (s : A.Seed) (b : Bits m) :
    ∑ i, errorWt A δ ε s b i = ∑ θ, ∑ R, ∑ w, projMass A δ ε s true θ R w := by
  rw [← Equiv.sum_comp (rearrange A)]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun R _ =>
    Finset.sum_congr rfl fun w _ => ?_
  rw [aliceForm, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (∑ f : Mat n r m, ∑ y, errorWt A δ ε s b (x,θ,R,f,w,y)) = _
  simp only [errorWt]
  by_cases h : TestAccepted δ θ (A.commit s) x w R
  swap
  · simp [h]
  simp only [h, if_true, ← Finset.mul_sum, complete, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul,cardMat,coeff,div_pow,one_pow]
  field_simp

private lemma normDiff {H : Type} [NormedAddCommGroup H] (x z : H) (t : ℝ) (ht : 0 < t) :
    |‖x‖^2 - ‖x-z‖^2| ≤ t*‖x‖^2 + (1/t+1)*‖z‖^2 := by
  have h : |‖x‖ - ‖x-z‖| ≤ ‖z‖ := by
    simpa using abs_norm_sub_norm_le x (x-z)
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖x‖+‖x-z‖)]
  rw [mul_comm (‖x‖ + ‖x-z‖)]
  refine (mul_le_mul h (add_le_add_right (norm_sub_le x z) ‖x‖) (by positivity) (by positivity)).trans ?_
  field_simp
  nlinarith [sq_nonneg (t*‖x‖ - ‖z‖)]

private lemma pushBound {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
    (g : I → V) (p q : I → ℝ) :
    (∑ v, |push g p v - push g q v|) ≤ ∑ i, |p i - q i| := by
  unfold push
  simp_rw [← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum fun v _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Fintype.sum_eq_single (g i)]
  · simp
  · intro j hj
    simp [Ne.symm hj]

private noncomputable def badSet (n r m : ℕ) (d : ℝ) :=
  Finset.univ.filter (fun f : Mat n r m => Bad d f)
private noncomputable def fracBad (n r m : ℕ) (d : ℝ) :=
  ((badSet n r m d).card : ℝ) / (2:ℝ)^((r+m)*blockLen n)

private lemma localBound (A : Attack n r m) (δ ε d t : ℝ) (s : A.Seed) (b : Bits m)
    (ht : 0 < t) (i : Idx A) :
    |(if okRun A δ s i then actual A δ s b i else 0) - ideal A δ ε d s b i| ≤
      (if matrixOf A i ∈ badSet n r m d then actual A δ s b i else 0) +
      t * actual A δ s b i + (1/t+1)*errorWt A δ ε s b i := by
  obtain ⟨x,θ,R,f,w,y⟩ := i
  have hc : 0 ≤ coeff n r m := by unfold coeff; positivity
  simp only [badSet, matrixOf, Finset.mem_filter, Finset.mem_univ, true_and, actual,
    okRun,ideal,errorWt]
  by_cases ha : TestAccepted δ θ (A.commit s) x w R
  swap
  · by_cases hf : Bad d f <;> simp [ha,hf] <;> positivity
  by_cases hf : Bad d f
  · simp only [ha,hf,if_true,sub_zero,abs_of_nonneg (by positivity :
      0 ≤ coeff n r m * ‖A.K (transcript A δ b x θ R f true s w) y (A.M s w (bb84State θ x))‖^2)]
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  simp only [ha,hf,if_true,if_false,zero_add, map_sub, ← mul_sub, abs_mul, abs_of_nonneg hc]
  refine (mul_le_mul_of_nonneg_left (normDiff _ _ t ht) hc).trans ?_
  exact le_of_eq (by ring)

private lemma fixedBound (A : Attack n r m) (δ ε d t : ℝ) (s : A.Seed) (b : Bits m)
    (ht : 0 < t) (ht1 : t ≤ 1)
    (hp : (∑ θ, ∑ R, ∑ w, projMass A δ ε s true θ R w) ≤ t^2) :
    (∑ v, |trueWt A δ s b v - refWt A δ ε d s b v|) ≤ fracBad n r m d + 3*t := by
  have h1 : ∑ i, actual A δ s b i = 1 := by
    simpa only [Finset.mem_univ, if_true, Finset.card_univ, cardMat,
      div_self (by positivity : (2:ℝ)^((r+m)*blockLen n) ≠ 0)] using
      totalSet A δ s b Finset.univ
  refine (pushBound _ _ _).trans ((Finset.sum_le_sum fun i _ =>
    localBound A δ ε d t s b ht i).trans ?_)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    errorSum,h1,totalSet]
  unfold fracBad
  refine (add_le_add_right (mul_le_mul_of_nonneg_left hp
    (by positivity : 0 ≤ 1/t+1)) _).trans ?_
  rw [show (1/t+1)*t^2 = t+t^2 by field_simp]
  nlinarith

private lemma realLaw (A : Attack n r m) (δ : ℝ) (μ : WildeQIT.FinDist (Bits m))
    (b : Bits m) (v : View A) :
    2 * mass (jointWeight A δ μ) (fun ω =>
        (runPass A δ ω.2.1 ω.2.2 ∧ ω.1 = true) ∧ ω.2.2.1 = b ∧ viewOf A δ ω = v) =
      μ.prob b * ∑ s, A.seedLaw.prob s * trueWt A δ s b v := by
  unfold mass
  rw [Finset.sum_filter,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [Bool.false_eq_true,and_false,false_and,if_false,Finset.sum_const_zero,add_zero,
    and_true]
  rw [Fintype.sum_prod_type]
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single b]
  · unfold trueWt push
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨x,θ,R,f,w,y⟩ := i
    by_cases h : TestAccepted δ θ (A.commit s) x w R
    swap
    · simp [runPass,okRun,h]
    simp only [runPass,okRun,h,true_and,viewOf,seen,jointWeight,runWeight,runKernel,
      actual,coeff,if_true,← mul_pow,show (1/4:ℝ)*(1/2)=1/8 by norm_num]
    split <;> ring
  · intro b' hb
    simp [hb]

private lemma mix {S V : Type} [Fintype S] [Fintype V] (μ : WildeQIT.FinDist S)
    (p q : S → V → ℝ) (C : ℝ) (h : ∀ s, (∑ v, |p s v - q s v|) ≤ C) :
    (∑ v, |(∑ s, μ.prob s * p s v) - ∑ s, μ.prob s * q s v|) ≤ C := by
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  refine (Finset.sum_le_sum fun v _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_comm]
  refine le_trans (b := ∑ s, μ.prob s * C) ?_ (by rw [← Finset.sum_mul,μ.sum_eq_one,one_mul])
  refine Finset.sum_le_sum fun s _ => ?_
  simp only [abs_mul, abs_of_nonneg (μ.nonneg s), ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h s) (μ.nonneg s)

theorem solution (n r m : ℕ) (δ ε γ d : ℝ)
    (A : Attack n r m) (prior : WildeQIT.FinDist (Bits m))
    (hγ : 0 < γ) (hd : 2 * (ε * n) ≤ d * blockLen n)
    (hp : ∀ s : A.Seed, (∑ θ : Bases n, ∑ R : Finset (Fin n), ∑ w : Bits n,
      (1/8:ℝ)^n * ∑ a : Bits n, ‖A.M s w (proj true (A.commit s) w
        (T0 θ (A.commit s) ∩ R) (δ*n) (P0 A ε s w R θ true
          (bb84State (A.commit s) a)))‖^2) ≤ (2:ℝ)^(-(4*γ*n))) :
    let p := fun (b : Bits m) (v : View A) =>
      2 * mass (jointWeight A δ prior) (fun ω =>
        (runPass A δ ω.2.1 ω.2.2 ∧ ω.1 = true) ∧ ω.2.2.1 = b ∧ viewOf A δ ω = v)
    ∃ q : View A → ℝ, (∑ b, ∑ v, |p b v - prior.prob b * q v|) ≤
    ((Finset.univ.filter fun f : HashMatrix r m (blockLen n) =>
        ∃ y : Fin r ⊕ Fin m → ZMod 2, y ≠ 0 ∧ (hammingNorm (Matrix.vecMul y f) : ℝ) ≤ d * (blockLen n)).card : ℝ) /
      (2 : ℝ) ^ ((r + m) * (blockLen n)) + 3 * (2:ℝ)^(-(2*γ*n)) := by
  intro p
  let t := (2:ℝ)^(-(2*γ*n))
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
    exact neg_nonpos.mpr (by positivity))
  have he : (2:ℝ)^(-(4*γ*n)) = t^2 := by
    unfold t
    rw [sq, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1
    ring
  refine ⟨fun v => ∑ s, A.seedLaw.prob s * refWt A δ ε d s 0 v, ?_⟩
  let C := fracBad n r m d + 3*t
  refine le_trans (b := ∑ b, prior.prob b * C) ?_ ?_
  · refine Finset.sum_le_sum fun b _ => ?_
    have h (s : A.Seed) : (∑ v, |trueWt A δ s b v - refWt A δ ε d s 0 v|) ≤ C := by
      have H := fixedBound A δ ε d t s b ht ht1 ((hp s).trans_eq he)
      simp_rw [common A δ ε d s b hd] at H
      exact H
    unfold p
    simp_rw [realLaw, ← mul_sub, abs_mul, abs_of_nonneg (prior.nonneg b), ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (mix A.seedLaw _ _ C h) (prior.nonneg b)
  · rw [← Finset.sum_mul,prior.sum_eq_one,one_mul]
    apply le_of_eq
    unfold C fracBad badSet t
    congr 4
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.rfl
