-- Prove2me | solution 1 for CombOpt.ChvatalRank.closure_rational_polyhedron
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:57:57.136656+00:00
-- url     : https://prove2.me/submissions/012a136e-2869-4009-994a-9b7c21d5df52

import Mathlib
import Definitions.hex_d6.hex_4b.Def_CombOpt_ChvatalRank_IsRationalPolyhedron
import Definitions.hex_92.hex_ad.Def_CombOpt_ChvatalRank_chvatalClosure
import Theorems.hex_ab.hex_e8.Thm_LinearOptimization_farkas_inequality_form_fintype

open Matrix
open CombOpt.ChvatalRank Matrix Set
open scoped Matrix

private lemma clear_row {I : Type*} [Fintype I] (v : I → ℚ) : ∃ (d : ℝ) (w : I → ℤ), 0 < d ∧ ∀ i, (w i : ℝ) = d * (v i : ℝ) := by
  classical
  let D := ∏ i, (v i).den
  have hp : 0 < D := Finset.prod_pos fun i _ => (v i).den_pos
  have dvd (i) : (v i).den ∣ D := Finset.dvd_prod_of_mem (fun j => (v j).den) (Finset.mem_univ i)
  choose k hk using dvd
  refine ⟨D,fun i => (k i : ℤ)*(v i).num,by exact_mod_cast hp,?_⟩
  intro i; rw [hk i,Rat.cast_def]; push_cast; field_simp

private lemma integer_rows {n : ℕ} {P : Set (Fin n → ℝ)} (hp : IsRationalPolyhedron P) :
    ∃ (m : ℕ) (A : Fin m → Fin n → ℤ) (b : Fin m → ℤ), ∀ x, x ∈ P ↔ ∀ i, (fun j => (A i j : ℝ)) ⬝ᵥ x ≤ (b i : ℝ) := by
  classical
  obtain ⟨m,B,d,rfl⟩ := hp
  choose scale z pos ez using fun i => clear_row (fun j : Option (Fin n) => j.elim (d i) (B i))
  refine ⟨m,fun i j => z i (some j),fun i => z i none,fun x => ?_⟩
  change (∀ i, (fun j => (B i j : ℝ)) ⬝ᵥ x ≤ (d i : ℝ)) ↔ _
  have hs i : (fun j => (z i (some j) : ℝ)) ⬝ᵥ x = scale i * ((fun j => (B i j : ℝ)) ⬝ᵥ x) := by simp [dotProduct,Finset.mul_sum,ez,mul_assoc]
  simp_rw [hs,ez]; exact forall_congr' fun i => (mul_le_mul_iff_right₀ (pos i)).symm

private lemma valid_combination {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b t : Fin m → ℝ) (x : Fin n → ℝ) (hn : 0 ≤ t) (hx : A.mulVec x ≤ b) : A.transpose.mulVec t ⬝ᵥ x ≤ t ⬝ᵥ b := by
  calc _ = ∑ i, t i * (A.mulVec x i) := by simp only [Matrix.mulVec,dotProduct,transpose_apply,Finset.sum_mul,Finset.mul_sum]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
       _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (hn i)

private lemma small_combination {m : ℕ} (q : Fin m → ℤ) (a : Fin m → ℝ) (hn : 0 ≤ a) (ho : ∀ i, a i ≤ 1) :
    -(∑ i, |q i| : ℤ) ≤ (∑ i, (q i : ℝ)*a i) ∧ (∑ i, (q i : ℝ)*a i) ≤ (∑ i, |q i| : ℤ) := by
  have h (i) : |(q i : ℝ)*a i| ≤ (|q i| : ℤ) := by rw [abs_mul,abs_of_nonneg (hn i),Int.cast_abs]; exact mul_le_of_le_one_right (abs_nonneg _) (ho i)
  constructor
  · push_cast; rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum fun i _ => by simpa using (abs_le.mp (h i)).1
  · push_cast; exact Finset.sum_le_sum fun i _ => by simpa using (abs_le.mp (h i)).2

theorem solution {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsRationalPolyhedron P) : IsRationalPolyhedron (chvatalClosure P) := by
  classical
  by_cases nh : P.Nonempty
  swap
  · have eq : chvatalClosure P = P := by apply subset_antisymm (fun x hx => hx.1); intro x hx; exact (nh ⟨x,hx⟩).elim
    rw [eq]; exact hP
  obtain ⟨m,Z,d,hrows⟩ := integer_rows hP
  let A : Matrix (Fin m) (Fin n) ℝ := fun i j => Z i j
  let b : Fin m → ℝ := fun i => d i
  have rows (x) : x ∈ P ↔ A.mulVec x ≤ b := hrows x
  let B (j) := ∑ i, |Z i j|
  let D := ∑ i, |d i|
  let C := (∀ j : Fin n, Set.Icc (-(B j)) (B j)) × Set.Icc (-D) D
  let normal (k : C) (j : Fin n) : ℝ := (k.1 j).val
  let lim (k : C) : ℝ := k.2.val
  let K := {k : C // IsGomoryChvatalCut P (normal k) (lim k)}
  have describe (x : Fin n → ℝ) : x ∈ chvatalClosure P ↔ x ∈ P ∧ ∀ k : K, normal k.val ⬝ᵥ x ≤ lim k.val := by
    constructor
    · rintro ⟨hx,h⟩; exact ⟨hx,fun k => h _ _ k.property⟩
    · rintro ⟨hx,small⟩; refine ⟨hx,?_⟩; rintro c _ ⟨ic,s,val,rfl⟩
      choose ci ici using ic
      obtain ⟨y,hy,coeff,bound⟩ := (LinearOptimization.farkas_inequality_form_fintype A b c s ⟨nh.choose,(rows _).mp nh.choose_spec⟩).mp (fun z hz => val z ((rows _).mpr hz))
      let t (i) : ℤ := ⌊y i⌋
      let u (i) : ℝ := t i
      let f (i) := y i-u i
      have hn : 0 ≤ u := fun i => by dsimp [u,t]; exact_mod_cast (Int.floor_nonneg.mpr (hy i))
      have fn : 0 ≤ f := fun i => sub_nonneg.mpr (Int.floor_le _)
      have fo i : f i ≤ 1 := (Int.fract_lt_one (y i)).le
      let a (j) : ℤ := ∑ i, Z i j * t i
      let h : ℤ := ∑ i, d i * t i
      let g (j) := ci j - a j
      have ca : A.transpose.mulVec u = fun j => (a j : ℝ) := by ext j; change (∑ i, (Z i j : ℝ) * (t i : ℝ)) = (a j : ℝ); simp [a]
      have cb : u ⬝ᵥ b = (h : ℝ) := by simp [u,b,dotProduct,h,mul_comm]
      have cf : A.transpose.mulVec f = fun j => (g j : ℝ) := by change A.transpose.mulVec (y-u) = _; rw [Matrix.mulVec_sub,coeff,ca]; ext j; simp [g,ici]
      have fb : f ⬝ᵥ b + (h : ℝ) = y ⬝ᵥ b := by change (y-u) ⬝ᵥ b + _ = _; rw [sub_dotProduct,cb]; ring
      have cg j : -(B j) ≤ g j ∧ g j ≤ B j := by
        have he := congrFun cf j; change (∑ i, (Z i j : ℝ) * f i) = (g j : ℝ) at he
        have hh := small_combination (fun i => Z i j) f fn fo; rw [he] at hh; exact_mod_cast hh
      have cfloor : -D ≤ ⌊f ⬝ᵥ b⌋ ∧ ⌊f ⬝ᵥ b⌋ ≤ D := by
        have hh := small_combination d f fn fo
        have he : f ⬝ᵥ b = ∑ i, (d i : ℝ)*f i := by simp [dotProduct,b,mul_comm]
        rw [he]; refine ⟨Int.le_floor.mpr (by simpa [D] using hh.1),?_⟩; have hz := Int.floor_le_floor hh.2; rw [Int.floor_intCast] at hz; exact hz
      let k : C := (fun j => ⟨g j,cg j⟩,⟨⌊f ⬝ᵥ b⌋,cfloor⟩)
      have cut : IsGomoryChvatalCut P (normal k) (lim k) := by
        refine ⟨fun j => ⟨g j,rfl⟩,f ⬝ᵥ b,fun z hz => ?_,rfl⟩
        change (fun j => (g j : ℝ)) ⬝ᵥ z ≤ _; rw [← cf]; exact valid_combination A b f z fn ((rows _).mp hz)
      have t1 := small ⟨k,cut⟩; change (fun j => (g j : ℝ)) ⬝ᵥ x ≤ (⌊f ⬝ᵥ b⌋ : ℤ) at t1
      have t2 := valid_combination A b u x hn ((rows _).mp hx); rw [ca,cb] at t2
      have csum : c = (fun j => (g j : ℝ)) + fun j => (a j : ℝ) := by ext j; simp [g,ici]
      have bd := Int.floor_le_floor bound; rw [← fb,Int.floor_add_intCast] at bd
      have hh : (⌊f ⬝ᵥ b⌋ : ℝ) + h ≤ (⌊s⌋ : ℤ) := by exact_mod_cast bd
      rw [csum,add_dotProduct]; linarith
  let I := Fin m ⊕ K
  let row : I → Fin n → ℚ := Sum.elim (fun i j => Z i j) (fun k j => (k.val.1 j).val)
  let rhs : I → ℚ := Sum.elim (fun i => d i) (fun k => k.val.2.val)
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I,fun k => row (e.symm k),fun k => rhs (e.symm k),?_⟩
  ext x; rw [describe]; change _ ↔ ∀ l, (fun j => (row (e.symm l) j : ℝ)) ⬝ᵥ x ≤ (rhs (e.symm l) : ℝ)
  constructor
  · rintro ⟨hx,hs⟩ l; obtain ⟨i,rfl⟩ := e.surjective l; rw [e.symm_apply_apply]; rcases i with i|k
    · simpa [row,rhs] using (hrows x).mp hx i
    · simpa [row,rhs,normal,lim] using hs k
  · intro all; refine ⟨(hrows x).mpr (fun i => ?_),fun k => ?_⟩
    · simpa [row,rhs] using all (e (.inl i))
    · simpa [row,rhs,normal,lim] using all (e (.inr k))
