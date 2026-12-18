-- Prove2me | solution 1 for Ma2026.coro_kernel
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:25:22.95325+00:00
-- url     : https://prove2.me/submissions/da0fb093-1845-44cd-942d-72cf325668f6

import Theorems.hex_9e.hex_4e.Thm_Ma2026_thm_direct
import Theorems.hex_08.hex_e6.Thm_Ma2026_proj_P
import Theorems.hex_ec.hex_16.Thm_Ma2026_omega_props

open Matrix Ma2026 Module
open scoped ComplexOrder

namespace KernelProof

variable {n : Type} [Fintype n]

noncomputable abbrev img (M : Matrix n n ℂ) := LinearMap.range M.mulVecLin
noncomputable abbrev nul (M : Matrix n n ℂ) := LinearMap.ker M.mulVecLin

lemma rk (M : Matrix n n ℂ) : M.rank + finrank ℂ (nul M) = Fintype.card n := by
  exact M.mulVecLin.finrank_range_add_finrank_ker.trans (finrank_pi ℂ)

lemma rk_le {A B : Matrix n n ℂ} (h : ∀ x, B *ᵥ x = 0 → A *ᵥ x = 0) : A.rank ≤ B.rank := by
  have hk : nul B ≤ nul A := fun x hx => h x hx
  have := Submodule.finrank_mono hk
  have := rk A
  have := rk B
  omega

lemma img_mul (A B : Matrix n n ℂ) : img (A * B) ≤ img A := by
  rintro _ ⟨x, rfl⟩
  exact ⟨B *ᵥ x, mulVec_mulVec x A B⟩

lemma rk_adj {A B : Matrix n n ℂ} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    (A * B).rank = (B * A).rank := by
  rw [← rank_conjTranspose (A * B), conjTranspose_mul, ha.eq, hb.eq]

lemma compression_img {R a : Matrix n n ℂ} (h : R.PosSemidef) (ha : a.IsHermitian) :
    img (a * R * a) = img (a * R) := by
  apply Submodule.eq_of_le_of_finrank_le (img_mul _ _)
  change (a * R).rank ≤ (a * R * a).rank
  rw [rk_adj ha h.1]
  apply rk_le
  intro x hx
  rw [← mulVec_mulVec, ← mulVec_mulVec] at hx
  rw [← mulVec_mulVec, ← h.dotProduct_mulVec_zero_iff, star_mulVec, ha.eq,
    ← dotProduct_mulVec, hx, dotProduct_zero]

lemma factor [DecidableEq n] {A a : Matrix n n ℂ} (h : (A * a).rank = A.rank)
    (b : Matrix n n ℂ) : ∃ X : Matrix n n ℂ, A * a * X = A * b := by
  have he : img (A * a) = img A :=
    Submodule.eq_of_le_of_finrank_le (img_mul _ _) h.ge
  have hl := img_mul A b
  rw [← he] at hl
  have hc (i : n) : ∃ x, (A * a) *ᵥ x = (A * b) *ᵥ Pi.single i 1 :=
    hl ⟨Pi.single i 1, rfl⟩
  choose f hf using hc
  refine ⟨Matrix.of fun i j => f j i, ?_⟩
  apply ext_of_mulVec_single
  intro j
  rw [← mulVec_mulVec, mulVec_single_one]
  exact hf j

-- Restrict a skew form to a complement of its radical and take determinants.
lemma even_skew (M : Matrix n n ℂ) (hM : Mᵀ = -M) : Even M.rank := by
  classical
  let e : (Fin M.rank → ℂ) ≃ₗ[ℂ] img M := (Module.finBasis ℂ (img M)).equivFun.symm
  obtain ⟨g, hg⟩ := M.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective
    M.mulVecLin.range_rangeRestrict
  let L := LinearMap.toMatrix' (g.comp e.toLinearMap)
  have hL (v) : M *ᵥ (L *ᵥ v) = (e v).val := by
    simp only [L, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact congrArg Subtype.val (LinearMap.congr_fun hg (e v))
  let B := Lᵀ * M * L
  have hB : Bᵀ = -B := by simp [B, transpose_mul, hM, Matrix.mul_assoc]
  have hn : B.det ≠ 0 := by
    rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff]
    rintro ⟨x, hx, he⟩
    change (Lᵀ * M * L) *ᵥ x = 0 at he
    simp only [← mulVec_mulVec] at he
    have hz (y : n → ℂ) : y ⬝ᵥ M *ᵥ (L *ᵥ x) = 0 := by
      obtain ⟨z, h⟩ := e.surjective ⟨M *ᵥ y, ⟨y, rfl⟩⟩
      have hy : M *ᵥ (L *ᵥ z) = M *ᵥ y := (hL z).trans (congrArg Subtype.val h)
      rw [dotProduct_mulVec, ← mulVec_transpose, hM, neg_mulVec, ← hy,
        ← neg_mulVec, ← hM, mulVec_transpose, ← dotProduct_mulVec,
        dotProduct_comm, ← dotProduct_transpose_mulVec L, he, dotProduct_zero]
    apply hx
    apply e.injective
    rw [map_zero]
    apply Subtype.ext
    rw [← hL]
    funext i
    simpa using hz (Pi.single i 1)
  by_contra h
  have ho := Nat.not_even_iff_odd.mp h
  have hd := det_transpose B
  rw [hB, det_neg, Fintype.card_fin, ho.neg_one_pow, neg_one_mul] at hd
  exact hn (by linear_combination -hd / 2)

lemma dim_sup {E F : Submodule ℂ (n → ℂ)} (h : Disjoint E F) :
    finrank ℂ (E ⊔ F : Submodule ℂ (n → ℂ)) = finrank ℂ E + finrank ℂ F := by
  have he := E.finrank_sup_add_finrank_inf_eq F
  rwa [h.eq_bot, finrank_bot, add_zero] at he

lemma dim_bound {R S a b : Matrix n n ℂ} (h : (a + b) * R = R)
    (h' : (a + bᵀ) * S = S) (h₁ : img (a * R) = img (a * S))
    (h₂ : img (b * R) = img (b * Sᵀ)) (h₃ : img (bᵀ * Rᵀ) = img (bᵀ * S))
    (h₄ : img (aᵀ * Rᵀ) = img (aᵀ * Sᵀ)) (hr : R * (a + b) = R)
    (hs : S * (a + bᵀ) = S) (hd : Disjoint (img R ⊔ img Rᵀ) (img S ⊔ img Sᵀ))
    (hdR : Disjoint (img R) (img Rᵀ)) (hdS : Disjoint (img S) (img Sᵀ)) :
    R.rank + Rᵀ.rank + (S.rank + Sᵀ.rank) ≤
      (a * R).rank + (b * R).rank + ((aᵀ * Rᵀ).rank + (bᵀ * Rᵀ).rank) := by
  have aux (X Y Z : Matrix n n ℂ) (he : (X + Y) * Z = Z) :
      img Z ≤ img (X * Z) ⊔ img (Y * Z) := by
    rintro _ ⟨v, rfl⟩
    exact Submodule.mem_sup.mpr ⟨_, ⟨v, rfl⟩, _, ⟨v, rfl⟩, by
      simp only [mulVecLin_apply, ← add_mulVec, ← add_mul, he]⟩
  have hrt := congrArg Matrix.transpose hr
  have hst := congrArg Matrix.transpose hs
  simp only [transpose_mul, transpose_add, transpose_transpose] at hrt hst
  have hy := aux _ _ _ h'
  have hy' := aux _ _ _ hst
  rw [← h₁, ← h₃] at hy
  rw [← h₄, ← h₂] at hy'
  have hi : (img R ⊔ img Rᵀ) ⊔ (img S ⊔ img Sᵀ) ≤
      (img (a * R) ⊔ img (b * R)) ⊔ (img (aᵀ * Rᵀ) ⊔ img (bᵀ * Rᵀ)) := by
    apply sup_le
    · exact sup_le_sup (aux _ _ _ h) (aux _ _ _ hrt)
    · exact sup_le (hy.trans (sup_le (le_sup_left.trans le_sup_left)
        (le_sup_right.trans le_sup_right)))
        (hy'.trans (sup_le (le_sup_left.trans le_sup_right) (le_sup_right.trans le_sup_left)))
  have he := Submodule.finrank_mono hi
  rw [dim_sup hd, dim_sup hdR, dim_sup hdS] at he
  exact he.trans ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans
    (Nat.add_le_add (Submodule.finrank_add_le_finrank_add_finrank _ _)
      (Submodule.finrank_add_le_finrank_add_finrank _ _)))

lemma four_blocks [DecidableEq n] (R S a b : Matrix n n ℂ)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (ha : a.IsHermitian) (hb : b.IsHermitian)
    (hp : (a + b) * R = R) (hq : (a + bᵀ) * S = S)
    (he : a * R * a = a * S * a) (hf : b * R * b = b * Sᵀ * b)
    (hd : Disjoint (img R ⊔ img Rᵀ) (img S ⊔ img Sᵀ))
    (hdR : Disjoint (img R) (img Rᵀ)) (hdS : Disjoint (img S) (img Sᵀ)) :
    R.rank = S.rank ∧ Even R.rank := by
  have hp' := congrArg Matrix.conjTranspose hp
  have hq' := congrArg Matrix.conjTranspose hq
  simp only [conjTranspose_mul, conjTranspose_add, ha.eq, hb.eq, hb.transpose.eq, hr.1.eq,
    hs.1.eq] at hp' hq'
  have he' := congrArg Matrix.transpose he
  have hf' := congrArg Matrix.transpose hf
  simp only [transpose_mul, transpose_transpose, ← Matrix.mul_assoc] at he' hf'
  have h₁ : img (a * R) = img (a * S) := by
    rw [← compression_img hr ha, he, compression_img hs ha]
  have h₂ : img (b * R) = img (b * Sᵀ) := by
    rw [← compression_img hr hb, hf, compression_img hs.transpose hb]
  have h₃ : img (bᵀ * Rᵀ) = img (bᵀ * S) := by
    rw [← compression_img hr.transpose hb.transpose, hf', compression_img hs hb.transpose]
  have h₄ : img (aᵀ * Rᵀ) = img (aᵀ * Sᵀ) := by
    rw [← compression_img hr.transpose ha.transpose, he', compression_img hs.transpose ha.transpose]
  have bound := dim_bound hp hq h₁ h₂ h₃ h₄ hp' hq' hd hdR hdS
  rw [rank_transpose, rank_transpose, ← transpose_mul, ← transpose_mul, rank_transpose,
    rank_transpose, rk_adj hr.1 ha, rk_adj hr.1 hb] at bound
  have ra := rank_mul_le_right a R
  have rb := rank_mul_le_right b R
  have sa : (a * R).rank ≤ S.rank := by
    change finrank ℂ (img (a * R)) ≤ _
    rw [h₁]; exact rank_mul_le_right _ _
  have sb : (b * R).rank ≤ S.rank := by
    change finrank ℂ (img (b * R)) ≤ _
    rw [h₂]; exact (rank_mul_le_right b Sᵀ).trans_eq (rank_transpose S)
  have eqA : (a * R).rank = R.rank := by omega
  have eqB : (b * R).rank = R.rank := by omega
  refine ⟨by omega, ?_⟩
  obtain ⟨X, hX⟩ := factor ((rk_adj hr.1 ha).trans eqA) b
  have hSY : (Sᵀ * aᵀ).rank = Sᵀ.rank := by
    rw [← transpose_mul, rank_transpose, rank_transpose]
    change finrank ℂ (img (a * S)) = _
    rw [← h₁]; exact eqA.trans (by omega)
  obtain ⟨Y, hY⟩ := factor hSY b
  -- The discrepancy of the two lifts around the four joint eigenspaces is skew.
  let M := bᵀ * S * a * X - bᵀ * Rᵀ * aᵀ * Y
  have cross : bᵀ * S * a * X = (bᵀ * Rᵀ * aᵀ * Y)ᵀ := by
    have hy := congrArg Matrix.transpose hY
    simp only [transpose_mul, transpose_transpose, ← Matrix.mul_assoc] at hy ⊢
    rw [← hy, Matrix.mul_assoc Yᵀ a S, Matrix.mul_assoc Yᵀ (a * S) a, ← he,
      Matrix.mul_assoc Yᵀ (a * R * a) X, Matrix.mul_assoc a R a,
      Matrix.mul_assoc a (R * a) X, hX]
    simp only [Matrix.mul_assoc]
  have hm : Mᵀ = -M := by
    unfold M
    rw [cross, transpose_sub, transpose_transpose, neg_sub]
  have hsum : M = (S * a * X + Sᵀ * b) - (R * b + Rᵀ * aᵀ * Y) := by
    have hy := congrArg Matrix.transpose hp'
    simp only [transpose_mul, transpose_add] at hy
    have hqT := congrArg Matrix.transpose hq'
    simp only [transpose_mul, transpose_add, transpose_transpose] at hqT
    have e₁ : S * a * X = a * R * b + bᵀ * S * a * X := by
      calc S * a * X = (a + bᵀ) * S * a * X := by rw [hq]
        _ = _ := by rw [add_mul, add_mul, add_mul, ← he, Matrix.mul_assoc a R,
          Matrix.mul_assoc a, hX, Matrix.mul_assoc a R b]
    have e₂ : Rᵀ * aᵀ * Y = aᵀ * Sᵀ * b + bᵀ * Rᵀ * aᵀ * Y := by
      calc Rᵀ * aᵀ * Y = (aᵀ + bᵀ) * Rᵀ * aᵀ * Y := by rw [hy]
        _ = _ := by rw [add_mul, add_mul, add_mul, he', Matrix.mul_assoc aᵀ Sᵀ,
          Matrix.mul_assoc aᵀ, hY, Matrix.mul_assoc aᵀ Sᵀ b]
    have e₃ : Sᵀ * b = aᵀ * Sᵀ * b + b * R * b := by
      rw [hf, ← add_mul, ← add_mul, hqT]
    have e₄ : R * b = a * R * b + b * R * b := by rw [← add_mul, ← add_mul, hp]
    rw [e₁, e₂, e₃, e₄]
    unfold M
    abel
  have lower : (R * b).rank ≤ M.rank := by
    apply rk_le
    intro v hv
    rw [hsum, sub_mulVec, sub_eq_zero, add_mulVec, add_mulVec] at hv
    have hzero := Submodule.disjoint_def.mp hd _
      (show (R * b) *ᵥ v + (Rᵀ * aᵀ * Y) *ᵥ v ∈ img R ⊔ img Rᵀ from
        Submodule.mem_sup.mpr ⟨_, img_mul R b ⟨v, rfl⟩, _,
          img_mul Rᵀ aᵀ (img_mul _ Y ⟨v, rfl⟩), rfl⟩)
      (Submodule.mem_sup.mpr ⟨_, img_mul S a (img_mul _ X ⟨v, rfl⟩), _,
        img_mul Sᵀ b ⟨v, rfl⟩, hv⟩)
    apply Submodule.disjoint_def.mp hdR ((R * b) *ᵥ v) (img_mul R b ⟨v, rfl⟩)
    rw [eq_neg_of_add_eq_zero_left hzero]
    exact (img Rᵀ).neg_mem (img_mul Rᵀ aᵀ (img_mul _ Y ⟨v, rfl⟩))
  rw [rk_adj hr.1 hb, eqB] at lower
  have upper : M.rank ≤ R.rank := by
    have hi : img M ≤ img (bᵀ * Rᵀ) := by
      rintro _ ⟨v, rfl⟩
      change M *ᵥ v ∈ _
      unfold M
      rw [sub_mulVec]
      apply Submodule.sub_mem
      · rw [h₃]; exact img_mul _ a (img_mul _ X ⟨v, rfl⟩)
      · exact img_mul _ aᵀ (img_mul _ Y ⟨v, rfl⟩)
    exact (Submodule.finrank_mono hi).trans ((rank_mul_le_right _ _).trans_eq (rank_transpose R))
  rw [← le_antisymm upper lower]
  exact even_skew M hm

variable [DecidableEq n]

structure Half (P : Matrix n n ℂ) : Prop where
  idem : P * P = P
  herm : P.IsHermitian
  tr : Pᵀ = 1 - P

lemma half_of_J (J : Matrix n n ℝ) (ht : Jᵀ = -J) (h2 : J * J = -1) :
    Half ((1 / 2 : ℂ) • (1 - Complex.I • toC J)) := by
  obtain ⟨h, h', hc⟩ := proj_P J ht h2
  exact ⟨h, h', by rw [← hc, ← conjTranspose_transpose, h']⟩

lemma half_rank {P : Matrix n n ℂ} (hp : Half P) :
    P.rank + P.rank = Fintype.card n := by
  have hk : nul P = img Pᵀ := by
    rw [hp.tr]
    ext x
    constructor
    · intro hx
      change P *ᵥ x = 0 at hx
      exact ⟨x, by simp [hx]⟩
    · rintro ⟨y, rfl⟩
      change P *ᵥ ((1 - P) *ᵥ y) = 0
      rw [mulVec_mulVec, mul_sub, mul_one, hp.idem, sub_self, zero_mulVec]
  have h := rk P
  rw [hk] at h
  change P.rank + Pᵀ.rank = _ at h
  rwa [rank_transpose] at h

lemma half_disjoint {P R : Matrix n n ℂ} (hp : Half P) (h : P * R = R) (h' : R * P = R) :
    Disjoint (img R) (img Rᵀ) := by
  have ht := congrArg Matrix.transpose h'
  rw [transpose_mul, hp.tr, sub_mul, one_mul] at ht
  have hz : P * Rᵀ = 0 := sub_eq_self.mp ht
  rw [Submodule.disjoint_def]
  rintro x ⟨y, hy⟩ ⟨z, hz'⟩
  change R *ᵥ y = x at hy
  change Rᵀ *ᵥ z = x at hz'
  calc x = P *ᵥ x := by rw [← hy, mulVec_mulVec, h]
    _ = 0 := by rw [← hz', mulVec_mulVec, hz, zero_mulVec]

noncomputable def cay (W : Matrix n n ℂ) := 1 - (W⁻¹ + W⁻¹)

lemma compressed_psd {P W : Matrix n n ℂ} (hp : Half P) (hw : W.IsHermitian)
    (hu : IsUnit W.det) (hn : (W - (P + P)).PosSemidef) :
    (P * cay W * P).PosSemidef := by
  let D := W⁻¹
  let X := P * D * P
  let R := P * cay W * P
  have hr : R = P - (X + X) := by
    simp only [R, cay, mul_sub, mul_one, mul_add, sub_mul, hp.idem, add_mul, X, D]
  have hx : X.IsHermitian := by
    simp only [X, D, IsHermitian, conjTranspose_mul, hp.herm.eq, hw.inv.eq, Matrix.mul_assoc]
  have hrh : R.IsHermitian := hr.symm ▸ hp.herm.sub (hx.add hx)
  have ht := hn.conjTranspose_mul_mul_same (D * P)
  have ht' : (D * P)ᴴ * (W - (P + P)) * (D * P) = X - (X * X + X * X) := by
    have he : D * W = 1 := nonsing_inv_mul W hu
    have hh : Dᴴ = D := hw.inv.eq
    have hxP : X * P = X := by rw [show X = P * D * P from rfl, Matrix.mul_assoc _ P P, hp.idem]
    have hxx : P * D * P * (D * P) = X * X := by
      change X * (D * P) = X * (P * D * P)
      rw [Matrix.mul_assoc P D P, ← Matrix.mul_assoc X P, hxP]
    rw [conjTranspose_mul, hp.herm.eq, hh, mul_sub, Matrix.mul_assoc P D W, he, mul_one,
      mul_add, sub_mul, add_mul, hxx, ← Matrix.mul_assoc]
  rw [ht'] at ht
  have hs := (posSemidef_conjTranspose_mul_self R).add (ht.add ht)
  rw [hrh.eq, hr] at hs
  have hx₁ : P * X = X := by simp only [X, ← Matrix.mul_assoc, hp.idem]
  have hx₂ : X * P = X := by simp only [X, Matrix.mul_assoc, hp.idem]
  simp only [mul_sub, sub_mul, add_mul, mul_add, hp.idem, hx₁, hx₂] at hs
  change R.PosSemidef
  rw [hr]
  convert hs using 1
  abel

lemma compressed_rank {P W : Matrix n n ℂ} (hp : Half P) (hu : IsUnit W.det) :
    (P * cay W * P).rank + finrank ℂ (nul (W - (P + P))) = P.rank := by
  let N := W - (P + P)
  let L := N * W⁻¹
  have hl : L = 1 - (P * W⁻¹ + P * W⁻¹) := by
    rw [show L = (W - (P + P)) * W⁻¹ from rfl, sub_mul, mul_nonsing_inv W hu, add_mul]
  have hr : P * cay W * P = L * P := by
    simp only [cay, hl, mul_sub, mul_one, mul_add, sub_mul, one_mul, hp.idem]
  have fixed (x) (hx : x ∈ nul L) : P *ᵥ x = x := by
    change L *ᵥ x = 0 at hx
    rw [hl, sub_mulVec, one_mulVec, sub_eq_zero] at hx
    calc P *ᵥ x = P *ᵥ ((P * W⁻¹ + P * W⁻¹) *ᵥ x) := by rw [← hx]
      _ = x := by rw [mulVec_mulVec, mul_add, ← Matrix.mul_assoc, hp.idem, ← hx]
  have hd : Disjoint (nul P) (nul L) := by
    rw [Submodule.disjoint_def]
    exact fun x hx hy => (fixed x hy).symm.trans hx
  have hk : nul (L * P) = nul P ⊔ nul L := by
    apply le_antisymm
    · intro x hx
      change (L * P) *ᵥ x = 0 at hx
      refine Submodule.mem_sup.mpr ⟨x - P *ᵥ x, ?_, P *ᵥ x, ?_, sub_add_cancel _ _⟩
      · change P *ᵥ (x - P *ᵥ x) = 0
        rw [mulVec_sub, mulVec_mulVec, hp.idem, sub_self]
      · rwa [← mulVec_mulVec] at hx
    · refine sup_le (fun x hx => ?_) (fun x hx => ?_)
      · change P *ᵥ x = 0 at hx
        change (L * P) *ᵥ x = 0
        rw [← mulVec_mulVec, hx, mulVec_zero]
      · change (L * P) *ᵥ x = 0
        rw [← mulVec_mulVec, fixed x hx]
        exact hx
  have hlr : L.rank = N.rank := rank_mul_eq_left_of_isUnit_det _ _ (W.isUnit_nonsing_inv_det hu)
  have h := rk (L * P)
  rw [hk, dim_sup hd] at h
  rw [hr]
  change (L * P).rank + finrank ℂ (nul N) = P.rank
  have := rk P
  have := rk L
  have := rk N
  omega

lemma compressed_orth {P W : Matrix n n ℂ} (hp : Half P) (hw : W.IsHermitian)
    (ht : Wᵀ = W) (hu : IsUnit W.det) {v z : n → ℂ}
    (hv : v ∈ img (P * cay W * P) ⊔ img (P * cay W * P)ᵀ)
    (hz : z ∈ nul (W - (P + P))) :
    (W *ᵥ v) ⬝ᵥ realVec (fun i => (z i).re) = 0 := by
  let R := P * cay W * P
  have hh : R.IsHermitian := by
    simp only [R, cay, IsHermitian, conjTranspose_mul, hp.herm.eq, conjTranspose_sub,
      conjTranspose_one, conjTranspose_add, hw.inv.eq, Matrix.mul_assoc]
  change (W - (P + P)) *ᵥ z = 0 at hz
  rw [sub_mulVec, sub_eq_zero, add_mulVec] at hz
  have hpz : P *ᵥ W *ᵥ z = W *ᵥ z := by
    rw [hz, mulVec_add, mulVec_mulVec, hp.idem]
  have hr : R *ᵥ W *ᵥ z = 0 := by
    unfold R cay
    rw [← mulVec_mulVec, hpz, ← mulVec_mulVec, sub_mulVec, one_mulVec, add_mulVec,
      mulVec_mulVec z W⁻¹ W, nonsing_inv_mul W hu, one_mulVec, mulVec_sub, hpz, hz,
      mulVec_add, sub_self]
  have hrt : Rᵀ *ᵥ W *ᵥ z = 0 := by
    have h : Pᵀ *ᵥ W *ᵥ z = 0 := by rw [hp.tr, sub_mulVec, one_mulVec, hpz, sub_self]
    unfold R
    rw [transpose_mul, transpose_mul, ← mulVec_mulVec, ← mulVec_mulVec, h,
      mulVec_zero, mulVec_zero]
  have hz₁ (w : n → ℂ) (h : w ∈ img R ⊔ img Rᵀ) : (W *ᵥ w) ⬝ᵥ z = 0 := by
    rw [dotProduct_comm, ← ht, dotProduct_transpose_mulVec W]
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩ := Submodule.mem_sup.mp h
    simp only [mulVecLin_apply, add_dotProduct]
    rw [dotProduct_comm (R *ᵥ x), ← transpose_transpose R, dotProduct_transpose_mulVec Rᵀ,
      transpose_transpose, hrt, dotProduct_zero, zero_add, dotProduct_comm,
      dotProduct_transpose_mulVec, hr, dotProduct_zero]
  have hstar : star v ∈ img R ⊔ img Rᵀ := by
    change v ∈ img R ⊔ img Rᵀ at hv
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hv
    simp only [mulVecLin_apply, star_add, star_mulVec, hh.eq, hh.transpose.eq,
      ← mulVec_transpose, transpose_transpose]
    exact Submodule.mem_sup.mpr ⟨_, ⟨star y, rfl⟩, _, ⟨star x, rfl⟩, add_comm _ _⟩
  have hz₂ : (W *ᵥ v) ⬝ᵥ star z = 0 := by
    rw [dotProduct_star, star_mulVec, hw.eq, ← mulVec_transpose, ht, dotProduct_comm,
      hz₁ _ hstar, star_zero]
  have he : realVec (fun i => (z i).re) = (1 / 2 : ℂ) • (z + star z) := by
    funext i
    simp only [realVec, Pi.smul_apply, Pi.add_apply, Pi.star_apply, smul_eq_mul,
      Complex.re_eq_add_conj, Complex.star_def]
    ring
  rw [he, dotProduct_smul, dotProduct_add, hz₁ _ hv, hz₂, add_zero, smul_zero]

lemma split_compressions {P Q W : Matrix n n ℂ} (hp : Half P) (hq : Half Q)
    (hw : W.IsHermitian) (ht : Wᵀ = W) (hu : IsUnit W.det)
    (hspan : Submodule.span ℝ ((fun z : n → ℂ => fun i => (z i).re) ''
        ((nul (W - (P + P)) : Set (n → ℂ)) ∪ (nul (W - (Q + Q)) : Set (n → ℂ)))) = ⊤) :
    Disjoint (img (P * cay W * P) ⊔ img (P * cay W * P)ᵀ)
      (img (Q * cay W * Q) ⊔ img (Q * cay W * Q)ᵀ) := by
  rw [Submodule.disjoint_def]
  intro v hv hv'
  have hall (x : n → ℝ) : (W *ᵥ v) ⬝ᵥ realVec x = 0 := by
    have hx := (show x ∈ (⊤ : Submodule ℝ (n → ℝ)) from trivial)
    rw [← hspan] at hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨z, hz | hz, rfl⟩ := h
      · exact compressed_orth hp hw ht hu hv hz
      · exact compressed_orth hq hw ht hu hv' hz
    | zero => simp [realVec, dotProduct]
    | add x y _ _ h₁ h₂ =>
      have he : realVec (x + y) = realVec x + realVec y := by ext; simp [realVec]
      rw [he, dotProduct_add, h₁, h₂, add_zero]
    | smul a x _ h =>
      have he : realVec (a • x) = (a : ℂ) • realVec x := by ext; simp [realVec]
      rw [he, dotProduct_smul, h, smul_zero]
  apply mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det W).mpr hu)
  rw [mulVec_zero]
  funext i
  have he : realVec (Pi.single i 1) = Pi.single i 1 := by
    funext j; by_cases h : j = i <;> simp [realVec, h]
  simpa only [he, dotProduct_single_one, Pi.zero_apply] using hall (Pi.single i 1)

lemma ranks {P Q W : Matrix n n ℂ} (hp : Half P) (hq : Half Q) (hc : P * Q = Q * P)
    (hw : W.IsHermitian) (ht : Wᵀ = W) (hu : IsUnit W.det)
    (hn : (W - (P + P)).PosSemidef) (hn' : (W - (Q + Q)).PosSemidef)
    (hspan : Submodule.span ℝ ((fun z : n → ℂ => fun i => (z i).re) ''
        ((nul (W - (P + P)) : Set (n → ℂ)) ∪ (nul (W - (Q + Q)) : Set (n → ℂ)))) = ⊤) :
    (P * cay W * P).rank = (Q * cay W * Q).rank ∧ Even (P * cay W * P).rank := by
  let a := P * Q
  let b := P * Qᵀ
  have hc' : P * Qᵀ = Qᵀ * P := by rw [hq.tr, mul_sub, sub_mul, one_mul, mul_one, hc]
  have ha : a.IsHermitian := by
    rw [IsHermitian, show a = P * Q from rfl, conjTranspose_mul, hp.herm.eq, hq.herm.eq, hc]
  have hb : b.IsHermitian := by
    rw [IsHermitian, show b = P * Qᵀ from rfl, conjTranspose_mul, hp.herm.eq, hq.herm.transpose.eq, hc']
  have hab : a + b = P := by
    unfold a b
    rw [hq.tr, mul_sub, mul_one, add_sub_cancel]
  have hab' : a + bᵀ = Q := by
    unfold a b
    rw [transpose_mul, transpose_transpose, hp.tr, mul_sub, mul_one, hc, add_sub_cancel]
  have ap : a * P = a := by unfold a; rw [hc, Matrix.mul_assoc, hp.idem]
  have aq : a * Q = a := by unfold a; rw [Matrix.mul_assoc, hq.idem]
  have bp : b * P = b := by unfold b; rw [hc', Matrix.mul_assoc, hp.idem]
  have bq : b * Qᵀ = b := by unfold b; rw [Matrix.mul_assoc, ← transpose_mul, hq.idem]
  have comp (X Y : Matrix n n ℂ) (hx : X.IsHermitian) (hy : Y.IsHermitian)
      (h : X * Y = X) : X * (Y * cay W * Y) * X = X * cay W * X := by
    have h' := congrArg Matrix.conjTranspose h
    rw [conjTranspose_mul, hx.eq, hy.eq] at h'
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.mul_assoc _ Y X, h']
  have left (Y : Matrix n n ℂ) (h : Half Y) : Y * (Y * cay W * Y) = Y * cay W * Y := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.idem]
  have right (Y : Matrix n n ℂ) (h : Half Y) : Y * cay W * Y * Y = Y * cay W * Y := by
    rw [Matrix.mul_assoc _ Y Y, h.idem]
  refine four_blocks _ _ a b (compressed_psd hp hw hu hn) (compressed_psd hq hw hu hn') ha hb
    (by rw [hab, left _ hp]) (by rw [hab', left _ hq]) ?_ ?_
    (split_compressions hp hq hw ht hu hspan)
    (half_disjoint hp (left _ hp) (right _ hp)) (half_disjoint hq (left _ hq) (right _ hq))
  · rw [comp _ _ ha hp.herm ap, comp _ _ ha hq.herm aq]
  · have hcay : (cay W)ᵀ = cay W := by
      rw [cay, transpose_sub, transpose_one, transpose_add, transpose_nonsing_inv, ht]
    rw [transpose_mul, transpose_mul, hcay, ← Matrix.mul_assoc Qᵀ,
      comp _ _ hb hp.herm bp, comp _ _ hb hq.herm.transpose bq]

noncomputable def proj (J : Matrix n n ℝ) := (1 / 2 : ℂ) • (1 - Complex.I • toC J)

omit [Fintype n] in
lemma residual (V J : Matrix n n ℝ) :
    toC V + 1 - (proj J + proj J) = toC V + Complex.I • toC J := by
  unfold proj
  module

lemma proj_comm {J K : Matrix n n ℝ} (h : J * K = K * J) : proj J * proj K = proj K * proj J := by
  have hc : toC J * toC K = toC K * toC J := by
    change J.map Complex.ofRealHom * K.map Complex.ofRealHom =
      K.map Complex.ofRealHom * J.map Complex.ofRealHom
    rw [← Matrix.map_mul, ← Matrix.map_mul, h]
  unfold proj
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm]
  simp only [sub_mul, one_mul, mul_sub, mul_one, smul_mul_assoc, mul_smul_comm, hc]
  module

lemma nullities (m : ℕ) (hcard : Fintype.card n = 2 * m) (J K V : Matrix n n ℝ)
    (hp : Half (proj J)) (hq : Half (proj K)) (hc : J * K = K * J)
    (hv : IsMinRealMajorant (-(Complex.I • toC J)) (-(Complex.I • toC K)) V) :
    finrank ℂ (nul (toC V + Complex.I • toC J)) =
      finrank ℂ (nul (toC V + Complex.I • toC K)) ∧
    finrank ℂ (nul (toC V + Complex.I • toC J)) ≤ m ∧
    Even (m - finrank ℂ (nul (toC V + Complex.I • toC J))) := by
  have ht : (toC V)ᵀ = toC V := hv.1.1.map _
  have hh : (toC V).IsHermitian := by
    rw [IsHermitian, ← ht, transpose_conjTranspose]
    ext i j
    simp [toC, hv.1.1.apply]
  have hn := hv.1.2.1
  have hn' := hv.1.2.2
  have hd := thm_direct _ _ (by simpa using hh.sub hn.1) (by simpa using hh.sub hn'.1) V hv.1
  have hspan := hd.2.mp (hd.1.mp hv)
  rw [sub_neg_eq_add, sub_neg_eq_add, ← residual, ← residual V K] at hspan
  rw [sub_neg_eq_add, ← residual] at hn hn'
  have hu : IsUnit (toC V + 1).det := by
    have h := (hn.add hn.transpose).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [transpose_sub, transpose_add, transpose_one, ht, transpose_add, hp.tr] at h
    have he : toC V + 1 - (proj J + proj J) +
        (toC V + 1 - (1 - proj J + (1 - proj J))) = toC V + toC V := by abel
    rw [he, ← two_smul ℝ (toC V), smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
      one_smul] at h
    exact (isUnit_iff_isUnit_det _).mp (PosDef.posSemidef_add h PosDef.one).isUnit
  have hr := ranks hp hq (proj_comm hc) (hh.add isHermitian_one)
    (by rw [transpose_add, ht, transpose_one]) hu hn hn' hspan
  have h₁ := compressed_rank hp hu
  have h₂ := compressed_rank hq hu
  rw [residual] at h₁ h₂
  have h₃ := half_rank hp
  have h₄ := half_rank hq
  obtain ⟨h, he⟩ := hr
  refine ⟨by omega, by omega, ?_⟩
  rw [show m - finrank ℂ (nul (toC V + Complex.I • toC J)) =
    (proj J * cay (toC V + 1) * proj J).rank by omega]
  exact he

end KernelProof

open KernelProof

theorem solution (mA mB : ℕ) (hmA : 1 ≤ mA) (hmB : 1 ≤ mB)
    (V : Matrix (Idx mA mB) (Idx mA mB) ℝ) (hV : IsMinPPT mA mB V) :
    Module.finrank ℂ (LinearMap.ker (toC V + Complex.I • toC (OmegaAB mA mB)).mulVecLin) =
      Module.finrank ℂ (LinearMap.ker (toC V + Complex.I • toC (OmegaTilde mA mB)).mulVecLin) ∧
    Module.finrank ℂ (LinearMap.ker (toC V + Complex.I • toC (OmegaAB mA mB)).mulVecLin) ≤ mA + mB ∧
    Even (mA + mB -
      Module.finrank ℂ (LinearMap.ker (toC V + Complex.I • toC (OmegaAB mA mB)).mulVecLin)) := by
  -- The argument also applies when a subsystem has no modes.
  clear hmA hmB
  obtain ⟨ha, ha'⟩ := omega_props mA
  obtain ⟨hb, hb'⟩ := omega_props mB
  refine nullities (mA + mB) (by simp [Idx, Nat.mul_add]) (OmegaAB mA mB)
    (OmegaTilde mA mB) V (half_of_J _ ?_ ?_) (half_of_J _ ?_ ?_) ?_ ?_
  · simp [OmegaAB, fromBlocks_transpose, fromBlocks_neg, ha, hb]
  · rw [OmegaAB, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]
    simp [ha', hb']
  · simp [OmegaTilde, fromBlocks_transpose, fromBlocks_neg, ha, hb]
  · rw [OmegaTilde, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]
    simp [ha', hb']
  · simp [OmegaAB, OmegaTilde, fromBlocks_multiply]
  · simpa only [IsMinRealMajorant, IsRealMajorant, sub_neg_eq_add, IsMinPPT, IsPPTCov] using hV
