-- Prove2me | solution 1 for CombOpt.TotalUnimodularity.veinott_dantzig
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:59:02.660167+00:00
-- url     : https://prove2.me/submissions/a0c8371d-5050-46c6-866e-b1fb61379c12

import Mathlib
import Definitions.hex_75.hex_ba.Def_CombOpt_TotalUnimodularity_IsIntegralPolyhedron
import Definitions.hex_97.hex_c7.Def_CombOpt_TotalUnimodularity_IsUnimodular
import Theorems.hex_2b.hex_03.Thm_CombOpt_TotalUnimodularity_inv_mulVec_integral_iff_det
open Set Matrix CombOpt.TotalUnimodularity
open scoped Matrix

private lemma run_to_row {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x v : Fin n → ℝ) (hx : A *ᵥ x ≤ b) (h : ∀ i, (A *ᵥ x) i = b i → (A *ᵥ v) i = 0) :
    ∃ s : ℝ, 0 < s ∧ A *ᵥ (x+s • v) ≤ b ∧ ((∃ i, 0 < (A *ᵥ v) i) → ∃ i, (A *ᵥ x) i < b i ∧ (A *ᵥ (x+s • v)) i = b i) := by
  classical
  let slope := A *ᵥ v
  let gap (i : Fin m) := b i - (A *ᵥ x) i
  let T := Finset.univ.filter (fun i => 0 < slope i)
  have form (i) (s : ℝ) : (A *ᵥ (x+s • v)) i = (A *ᵥ x) i + s*slope i := by simp [slope,Matrix.mulVec_add,Matrix.mulVec_smul]
  have pos (i) (hi : i ∈ T) : 0 < gap i := by
    apply sub_pos.mpr; apply lt_of_le_of_ne (hx i); intro eq; exact (Finset.mem_filter.mp hi).2.ne' (h i eq)
  by_cases hn : T.Nonempty
  · obtain ⟨j,hj,hm⟩ := T.exists_min_image (fun i => gap i/slope i) hn
    have hjp := (Finset.mem_filter.mp hj).2
    let s := gap j/slope j
    have hs : 0 < s := div_pos (pos j hj) hjp
    refine ⟨s,hs,fun i => ?_,fun _ => ⟨j,sub_pos.mp (pos j hj),?_⟩⟩
    · rw [form]; by_cases hp : 0 < slope i
      · have hh := (le_div_iff₀ hp).mp (hm i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hp⟩)); change s * slope i ≤ b i - (A *ᵥ x) i at hh; linarith
      · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hs.le (le_of_not_gt hp))).trans (hx i)
    · rw [form]; dsimp [s]; rw [div_mul_cancel₀ _ hjp.ne']; dsimp [gap]; ring
  · have hle (i) : slope i ≤ 0 := le_of_not_gt fun hi => hn ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
    refine ⟨1,zero_lt_one,fun i => ?_,fun ⟨i,hi⟩ => (hi.not_ge (hle i)).elim⟩
    rw [form,one_mul]; exact (add_le_of_nonpos_right (hle i)).trans (hx i)

private lemma face_normal {n : ℕ} (P F : Set (Fin n → ℝ)) (h : IsFace P F) (hn : F.Nonempty) :
    ∃ w t, (∀ x ∈ P, w ⬝ᵥ x ≤ t) ∧ F = P ∩ {x | w ⬝ᵥ x = t} := by
  rcases h with he | he | ⟨w,t,_,v,_,e⟩
  · exact (hn.ne_empty he).elim
  · exact ⟨0,0,by simp,by simp [he]⟩
  · exact ⟨w,t,v,e⟩

open Set Matrix CombOpt.TotalUnimodularity
open scoped Matrix

private lemma extend_dot {I J : Type*} [Fintype I] [Fintype J] (f : I → J) (hf : Function.Injective f) (a : J → ℝ) (v : I → ℝ) :
    a ⬝ᵥ Function.extend f v 0 = (fun i => a (f i)) ⬝ᵥ v := by
  classical
  unfold dotProduct
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨f,hf⟩))]
  · simp [Finset.sum_map,hf.extend_apply]
  · intro j _ hj; have hn : ¬∃ i, f i = j := by simpa using hj
    simp [Function.extend_apply' _ _ _ hn]

private lemma restricted_mul {m : ℕ} {I J : Type*} [Fintype I] [Fintype J] (A : Matrix (Fin m) J ℝ) (f : I → J) (hf : Function.Injective f) (v : I → ℝ) :
    A *ᵥ Function.extend f v 0 = (A.submatrix id f) *ᵥ v := funext fun i => extend_dot f hf (A i) v

private lemma vd_forward {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (hr : (A.map (Int.cast : ℤ → ℝ)).rank = m)
    (h : ∀ b : Fin m → ℤ, IsIntegralPolyhedron {x : Fin n → ℝ | A.map (Int.cast : ℤ → ℝ) *ᵥ x = (fun i => (b i : ℝ)) ∧ 0 ≤ x}) : IsUnimodular A := by
  classical
  refine ⟨hr,fun f hf hdet => ?_⟩
  let B := A.submatrix id f
  let R := A.map (Int.cast : ℤ → ℝ)
  let D := B.map (Int.cast : ℤ → ℝ)
  have hd : D.det ≠ 0 := by
    have eq : (B.det : ℝ) = D.det := (Int.castRingHom ℝ).map_det B
    rw [← eq]; exact_mod_cast hdet
  apply (CombOpt.TotalUnimodularity.inv_mulVec_integral_iff_det B hd).mp
  intro b; let v := D⁻¹ *ᵥ (fun i => (b i : ℝ)); let k (i) : ℤ := ⌊v i⌋; let y (i) := v i - (k i : ℝ)
  let d := b - B *ᵥ k
  have hv : D *ᵥ v = (fun i => (b i : ℝ)) := by simp [v,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.mpr hd)]
  have hy : D *ᵥ y = (fun i => (d i : ℝ)) := by
    change D *ᵥ (v - fun i => (k i : ℝ)) = _; rw [Matrix.mulVec_sub,hv]; ext i; simp [d,D,Matrix.mulVec,dotProduct]
  let P := {x : Fin n → ℝ | R *ᵥ x = (fun i => (d i : ℝ)) ∧ 0 ≤ x}
  let outside := Finset.univ.filter fun j => j ∉ Set.range f
  let w (j : Fin n) : ℝ := if j ∈ outside then -1 else 0
  have wd (x : Fin n → ℝ) : w ⬝ᵥ x = -(∑ j ∈ outside, x j) := by simp [w,dotProduct,ite_mul,Finset.sum_ite_mem]
  let F := P ∩ {x | w ⬝ᵥ x = 0}; let pt := Function.extend f y 0
  have out (j) (hj : j ∈ outside) : pt j = 0 := Function.extend_apply' _ _ _ (Finset.mem_filter.mp hj).2
  have pn : pt ∈ F := by
    refine ⟨⟨(restricted_mul R f hf y).trans hy,fun j => ?_⟩,?_⟩
    · by_cases hj : j ∈ Set.range f
      · obtain ⟨i,rfl⟩ := hj; change 0 ≤ Function.extend f y 0 (f i); rw [hf.extend_apply]; exact sub_nonneg.mpr (Int.floor_le _)
      · rw [show pt j = 0 from out j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)]; rfl
    · change w ⬝ᵥ pt = 0; rw [wd,Finset.sum_eq_zero out,neg_zero]
  have face : IsFace P F := by
    by_cases hw : w = 0
    · right; left; exact Set.inter_eq_left.mpr fun j _ => by simp [hw]
    · exact Or.inr (Or.inr ⟨w,0,hw,fun x hx => by rw [wd]; exact neg_nonpos.mpr (Finset.sum_nonneg fun j _ => hx.2 j),⟨pt,pn⟩,rfl⟩)
  obtain ⟨z,hz⟩ := h d F face ⟨pt,pn⟩
  let zz (j) : ℝ := z j
  have zero : ∀ j ∈ outside, zz j = 0 := by
    apply (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ outside) => hz.1.2 j)).mp
    have ht : w ⬝ᵥ zz = 0 := hz.2; simpa [wd] using ht
  have zext : zz = Function.extend f (fun i => zz (f i)) 0 := by
    ext j; by_cases hj : j ∈ Set.range f
    · obtain ⟨i,rfl⟩ := hj; rw [hf.extend_apply]
    · rw [Function.extend_apply' _ _ _ hj]; exact zero j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
  have hzD : D *ᵥ (fun i => zz (f i)) = D *ᵥ y := by
    rw [hy]; change R.submatrix id f *ᵥ _ = _; rw [← restricted_mul R f hf,← zext]; exact hz.1.1
  have eq := congrArg (fun v => D⁻¹ *ᵥ v) hzD
  simp only [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul D (isUnit_iff_ne_zero.mpr hd),Matrix.one_mulVec] at eq
  refine ⟨fun i => z (f i) + k i,funext fun i => ?_⟩; change v i = _; have ht : (z (f i) : ℝ) = v i - (k i : ℝ) := congrFun eq i; push_cast; linarith

private lemma vd_basic {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (F : Set (Fin n → ℝ))
    (hf : IsFace {x | A *ᵥ x = b ∧ 0 ≤ x} F) (hn : F.Nonempty) :
    ∃ x ∈ F, LinearIndepOn ℝ A.col {j | x j ≠ 0} := by
  classical
  let P := {x | A *ᵥ x = b ∧ 0 ≤ x}; obtain ⟨w,t,valid,eq⟩ := face_normal P F hf hn
  let Z (x : Fin n → ℝ) := Finset.univ.filter fun i => x i = 0
  let C := (Finset.range (n+1)).filter fun k => ∃ x ∈ F, (Z x).card = k
  have inC (x) (hx : x ∈ F) : (Z x).card ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (Z x))),x,hx,rfl⟩
  obtain ⟨a,ha⟩ := hn; obtain ⟨k,hk,best⟩ := C.exists_max_image id ⟨_,inC a ha⟩
  obtain ⟨x,hxF,hk⟩ := (Finset.mem_filter.mp hk).2
  obtain ⟨⟨hx,hpos⟩,ht⟩ := (eq ▸ hxF : x ∈ P ∩ {x | w ⬝ᵥ x = t}); change w ⬝ᵥ x = t at ht
  have ker (v : Fin n → ℝ) (hv : A *ᵥ v = 0) (hz : ∀ i, x i = 0 → v i = 0) : v = 0 := by
    let N : Matrix (Fin n) (Fin n) ℝ := -1
    have go (a : Fin n → ℝ) (h : ∀ i, x i = 0 → a i = 0) : ∃ s : ℝ, 0 < s ∧ (∀ i, 0 ≤ (x+s • a) i) ∧ ((∃ i, a i < 0) → ∃ i, 0 < x i ∧ (x+s • a) i = 0) := by
      obtain ⟨s,hs,hp,hit⟩ := run_to_row N 0 x a (fun i => by simpa [N,Matrix.neg_mulVec] using hpos i) (fun i hi => by simp [N,Matrix.neg_mulVec] at hi ⊢; exact h i hi)
      refine ⟨s,hs,fun i => ?_,?_⟩
      · simpa only [N,Matrix.neg_mulVec,Matrix.one_mulVec,Pi.neg_apply,Pi.zero_apply,neg_nonpos] using hp i
      · simpa only [N,Matrix.neg_mulVec,Matrix.one_mulVec,Pi.neg_apply,Pi.zero_apply,neg_lt_zero,neg_pos,neg_eq_zero] using hit
    obtain ⟨s,hs,hp,hit⟩ := go v hz
    obtain ⟨r,hr,hn,hit'⟩ := go (-v) (fun i hi => by simp [hz i hi])
    have path (v : Fin n → ℝ) (s : ℝ) (h : A *ᵥ v = 0) (hp : ∀ i, 0 ≤ (x+s • v) i) : x+s • v ∈ P := ⟨by simp [Matrix.mulVec_add,Matrix.mulVec_smul,h,hx],hp⟩
    have hv' : A *ᵥ -v = 0 := by simp [Matrix.mulVec_neg,hv]
    have h₁ := valid _ (path v s hv hp); have h₂ := valid _ (path (-v) r hv' hn)
    simp only [dotProduct_add,dotProduct_smul,dotProduct_neg,smul_eq_mul,ht,add_le_iff_nonpos_right] at h₁ h₂
    have hw : w ⬝ᵥ v = 0 := le_antisymm (nonpos_of_mul_nonpos_right h₁ hs) (by have := nonpos_of_mul_nonpos_right h₂ hr; linarith)
    have nohit (v : Fin n → ℝ) (s : ℝ) (h : x+s • v ∈ P) (hw : w ⬝ᵥ v = 0) (hz : ∀ i, x i = 0 → v i = 0) : ¬ ∃ i, 0 < x i ∧ (x+s • v) i = 0 := by
      rintro ⟨j,hj,hj'⟩; have hF : x+s • v ∈ F := eq.symm ▸ ⟨h,by change w ⬝ᵥ _ = _; simp [dotProduct_add,dotProduct_smul,hw,ht]⟩
      have sub : Z x ⊂ Z (x+s • v) := by
        apply Finset.ssubset_iff_subset_ne.mpr; refine ⟨fun i hi => ?_,?_⟩
        · have hx := (Finset.mem_filter.mp hi).2; simp [Z,hx,hz i hx]
        · intro e; have hjz : j ∈ Z (x+s • v) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj'⟩; rw [← e] at hjz; exact hj.ne' (Finset.mem_filter.mp hjz).2
      have bigger := Finset.card_lt_card sub; have smaller : (Z (x+s • v)).card ≤ k := best _ (inC _ hF); omega
    funext i; apply le_antisymm (le_of_not_gt fun h => ?_) (le_of_not_gt fun h => ?_)
    · exact nohit _ _ (path (-v) r hv' hn) (by simp [hw]) (fun j hj => by simp [hz j hj]) (hit' ⟨i,neg_neg_of_pos h⟩)
    · exact nohit _ _ (path v s hv hp) hw hz (hit ⟨i,h⟩)
  let T := {j | x j ≠ 0}; let B := A.submatrix id (Subtype.val : T → Fin n)
  refine ⟨x,hxF,show LinearIndependent ℝ B.col from Matrix.mulVec_injective_iff.mp ?_⟩
  apply (LinearMap.ker_eq_bot.mp _ : Function.Injective B.mulVecLin)
  rw [LinearMap.ker_eq_bot']; intro v hv
  let u := Function.extend (Subtype.val : T → Fin n) v 0
  have h := ker u ((restricted_mul A Subtype.val Subtype.val_injective v).trans hv) (fun i hi => Function.extend_apply' _ _ _ (by rintro ⟨j,rfl⟩; exact j.property hi))
  funext j; have hh := congrFun h j.val; simpa [u,Subtype.val_injective.extend_apply] using hh

theorem solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (hA : (A.map (Int.cast : ℤ → ℝ)).rank = m) :
    (∀ b : Fin m → ℤ, IsIntegralPolyhedron {x : Fin n → ℝ | A.map (Int.cast : ℤ → ℝ) *ᵥ x = (fun i => (b i : ℝ)) ∧ 0 ≤ x}) ↔ IsUnimodular A := by
  classical
  refine ⟨vd_forward A hA,?_⟩
  intro hu b F hf hn
  let R := A.map (Int.cast : ℤ → ℝ)
  obtain ⟨x,hx,hi⟩ := vd_basic R _ F hf hn
  let S := {j | x j ≠ 0}
  let T := hi.extend (Set.subset_univ S)
  have li : LinearIndependent ℝ (fun j : T => R.col j.val) := hi.linearIndepOn_extend (Set.subset_univ S)
  have span := hi.span_image_extend_eq_span_image (Set.subset_univ S)
  have card : Fintype.card T = m := by
    rw [← finrank_span_eq_card li]
    have eq : Set.range (fun j : T => R.col j.val) = R.col '' T := (Set.image_eq_range _ _).symm
    rw [eq,span,Set.image_univ,← Matrix.rank_eq_finrank_span_cols]; exact hA
  let e : Fin m ≃ T := (Fintype.equivFinOfCardEq card).symm
  let f (i : Fin m) := (e i).val
  have inj : Function.Injective f := Subtype.val_injective.comp e.injective
  let B := A.submatrix id f
  let D := B.map (Int.cast : ℤ → ℝ)
  have ind : LinearIndependent ℝ D.col := li.comp e e.injective
  have hd : D.det ≠ 0 := Matrix.nonsingular_iff_det_ne_zero.mp (.of_linearIndependent_col ind)
  have castdet : (B.det : ℝ) = D.det := (Int.castRingHom ℝ).map_det B
  have nz : B.det ≠ 0 := fun h => hd (by rw [← castdet,h,Int.cast_zero])
  obtain ⟨z,hz⟩ := (CombOpt.TotalUnimodularity.inv_mulVec_integral_iff_det B hd).mpr (hu.2 f inj nz) b
  have xs : x = Function.extend f (fun i => x (f i)) 0 := by
    funext j; by_cases hj : j ∈ Set.range f
    · obtain ⟨i,rfl⟩ := hj; rw [inj.extend_apply]
    · rw [Function.extend_apply' _ _ _ hj]; by_contra h
      have ht : j ∈ T := hi.subset_extend (Set.subset_univ S) h
      exact hj ⟨e.symm ⟨j,ht⟩,by simp [f]⟩
  obtain ⟨w,t,_,hface⟩ := face_normal _ _ hf hn
  have hxR : R *ᵥ x = (fun i => (b i : ℝ)) := (hface ▸ hx : x ∈ _ ∩ {x | w ⬝ᵥ x = t}).1.1
  have bx : D *ᵥ (fun i => x (f i)) = _ := (restricted_mul R f inj _).symm.trans ((congrArg (R *ᵥ ·) xs.symm).trans hxR)
  have eq := congrArg (fun v => D⁻¹ *ᵥ v) bx
  change D⁻¹ *ᵥ (fun i => (b i : ℝ)) = (fun i => (z i : ℝ)) at hz
  simp only [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul D (isUnit_iff_ne_zero.mpr hd),Matrix.one_mulVec,hz] at eq
  let zz := Function.extend f z 0
  have coords : (fun j => (zz j : ℝ)) = x := by
    funext j; by_cases hj : j ∈ Set.range f
    · obtain ⟨i,rfl⟩ := hj; simpa [zz,inj.extend_apply] using (congrFun eq i).symm
    · have h := congrFun xs j; simpa [zz,Function.extend_apply' _ _ _ hj] using h.symm
  exact ⟨zz,coords.symm ▸ hx⟩
