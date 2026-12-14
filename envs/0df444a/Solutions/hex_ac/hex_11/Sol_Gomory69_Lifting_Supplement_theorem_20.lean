-- Prove2me | solution 1 for Gomory69.Lifting.Supplement.theorem_20
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:51:54.570503+00:00
-- url     : https://prove2.me/submissions/b8f5c6fa-e456-43f0-8266-07e193a4bd7e

import Mathlib
import Definitions.hex_60.hex_96.Def_Gomory69_Lifting_GroupPolyhedron
import Definitions.hex_58.hex_6f.Def_Gomory69_Lifting_Lift

open Gomory69.Lifting

universe u

namespace P2M_ac118980

/-- linear functional `x ↦ w ⬝ᵥ x` -/
def dotL {ι : Type*} [Fintype ι] (w : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun x := w ⬝ᵥ x
  map_add' x y := dotProduct_add w x y
  map_smul' c x := by simp [dotProduct_smul]

lemma affineSpan_level {V : Type*} [AddCommGroup V] [Module ℝ V] (ℓ : V →ₗ[ℝ] ℝ) (c : ℝ)
    (S : Set V) (hS : ∀ x ∈ S, ℓ x = c) : ∀ x ∈ affineSpan ℝ S, ℓ x = c := by
  intro x hx
  have h1 : ℓ.toAffineMap x ∈ (affineSpan ℝ S).map ℓ.toAffineMap :=
    AffineSubspace.mem_map.2 ⟨x, hx, rfl⟩
  rw [AffineSubspace.map_span] at h1
  have h2 : ℓ.toAffineMap '' S ⊆ {c} := by
    rintro _ ⟨y, hy, rfl⟩
    simp [hS y hy]
  have h3 := affineSpan_mono ℝ h2 h1
  simpa using h3

lemma castVec_add {G : Type*} [AddCommGroup G] (a b : Plus G → ℕ) :
    castVec (a + b) = castVec a + castVec b := by
  funext x; simp [castVec]

lemma castVec_single {G : Type*} [AddCommGroup G] [DecidableEq G] (h : Plus G) (n : ℕ) :
    castVec (Pi.single h n) = Pi.single h (n : ℝ) := by
  funext x
  by_cases hx : x = h
  · subst hx; simp [castVec]
  · simp [castVec, hx]

lemma sum_single_smul {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (h : Plus G)
    (n : ℕ) : ∑ x : Plus G, (Pi.single h n : Plus G → ℕ) x • (x : G) = n • (h : G) := by
  rw [Fintype.sum_eq_single h]
  · simp
  · intro x hx; simp [hx]

lemma ext_of_ne {G : Type*} [AddCommGroup G] [DecidableEq G] (π : Plus G → ℝ) (x : G)
    (hx : x ≠ 0) : ext π x = π ⟨x, hx⟩ := by
  simp [Gomory69.Lifting.ext, hx]

lemma ext_coe {G : Type*} [AddCommGroup G] [DecidableEq G] (π : Plus G → ℝ) (x : Plus G) :
    ext π (x : G) = π x := by
  simp [Gomory69.Lifting.ext, x.2]

lemma ext_zero' {G : Type*} [AddCommGroup G] [DecidableEq G] (π : Plus G → ℝ) :
    ext π 0 = 0 := by
  simp [Gomory69.Lifting.ext]

lemma sum_plus_ite {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H] {M : Type*}
    [AddCommMonoid M] (a : H) (F : H → M) (hF : F 0 = 0) :
    ∑ h : Plus H, (if a = (h : H) then F h else 0) = F a := by
  by_cases ha : a = 0
  · subst ha
    rw [hF]
    apply Finset.sum_eq_zero
    intro h _
    rw [if_neg (fun e => h.2 e.symm)]
  · rw [Fintype.sum_eq_single ⟨a, ha⟩]
    · simp
    · intro h hh
      rw [if_neg]
      intro e
      apply hh
      exact Subtype.ext e.symm

lemma sum_reindex {α β S M : Type*} [Fintype α] [Fintype β] [DecidableEq β] [Semiring S]
    [AddCommMonoid M] [Module S M] (φ' : α → β) (a : α → S) (X : β → M) :
    ∑ x : β, (∑ h : α, if φ' h = x then a h else 0) • X x = ∑ h : α, a h • X (φ' h) := by
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.sum_eq_single (φ' h)]
  · simp
  · intro b _ hb
    rw [if_neg (Ne.symm hb), zero_smul]
  · simp

section faces

variable {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {g₀ : G} {π : Plus G → ℝ} {π₀ : ℝ}

lemma tight_pos (hπ₀ : 0 < π₀) (hface : IsFace G g₀ π π₀) (z : Plus G) :
    ∃ t ∈ T G g₀, π ⬝ᵥ castVec t = π₀ ∧ 1 ≤ t z := by
  by_contra hcon
  push Not at hcon
  have hS : ∀ x ∈ castVec '' {t | t ∈ T G g₀ ∧ π ⬝ᵥ castVec t = π₀},
      (LinearMap.proj z : (Plus G → ℝ) →ₗ[ℝ] ℝ) x = 0 := by
    rintro _ ⟨t, ⟨htT, htπ⟩, rfl⟩
    have := hcon t htT htπ
    have h0 : t z = 0 := by omega
    simp [castVec, h0]
  have hall : ∀ x : Plus G → ℝ, π ⬝ᵥ x = π₀ → x z = 0 := by
    intro x hx
    have hx' : x ∈ (affineSpan ℝ (castVec '' {t | t ∈ T G g₀ ∧ π ⬝ᵥ castVec t = π₀}) :
        Set (Plus G → ℝ)) := by
      rw [hface.2.2]; exact hx
    exact affineSpan_level _ 0 _ hS x hx'
  obtain ⟨w, hw⟩ : ∃ w, π w ≠ 0 := by
    by_contra h
    push Not at h
    exact hface.1 (funext h)
  by_cases hz : π z = 0
  · have hwz : z ≠ w := fun e => hw (e ▸ hz)
    have := hall (Pi.single w (π₀ / π w) + Pi.single z 1) (by
      rw [dotProduct_add, dotProduct_single, dotProduct_single, hz]
      field_simp
      ring)
    simp [Pi.single_apply, hwz] at this
  · have := hall (Pi.single z (π₀ / π z)) (by rw [dotProduct_single]; field_simp)
    rw [Pi.single_eq_same] at this
    exact absurd this (div_ne_zero hπ₀.ne' hz)

lemma face_nonneg (hπ₀ : 0 < π₀) (hface : IsFace G g₀ π π₀) (h : Plus G) : 0 ≤ π h := by
  obtain ⟨t, htT, htπ, -⟩ := tight_pos hπ₀ hface h
  obtain ⟨htsum, -⟩ := htT
  set n := addOrderOf (h : G)
  have hn : 0 < n := addOrderOf_pos _
  have hT : t + Pi.single h n ∈ T G g₀ := by
    refine ⟨?_, ?_⟩
    · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, sum_single_smul, n,
        addOrderOf_nsmul_eq_zero, add_zero]
      exact htsum
    · intro h0
      have := congrFun h0 h
      simp at this
      omega
  have := hface.2.1 _ hT
  rw [castVec_add, castVec_single, dotProduct_add, dotProduct_single, htπ] at this
  by_contra hneg
  push Not at hneg
  have : π h * (n : ℝ) < 0 := mul_neg_of_neg_of_pos hneg (by exact_mod_cast hn)
  linarith

lemma ext_nonneg (hπ₀ : 0 < π₀) (hface : IsFace G g₀ π π₀) (z : G) : 0 ≤ ext π z := by
  by_cases hz : z = 0
  · simp [Gomory69.Lifting.ext, hz]
  · rw [ext_of_ne π z hz]; exact face_nonneg hπ₀ hface _

lemma face_subadd (hπ₀ : 0 < π₀) (hface : IsFace G g₀ π π₀) (x y : G) :
    ext π (x + y) ≤ ext π x + ext π y := by
  have hnn := ext_nonneg hπ₀ hface
  by_cases hx : x = 0
  · subst hx; simp [Gomory69.Lifting.ext]
  by_cases hy : y = 0
  · subst hy; simp [Gomory69.Lifting.ext]
  by_cases hxy : x + y = 0
  · rw [hxy, ext_zero']
    linarith [hnn x, hnn y]
  rw [ext_of_ne π _ hxy, ext_of_ne π _ hx, ext_of_ne π _ hy]
  set z : Plus G := ⟨x + y, hxy⟩ with hzdef
  set px : Plus G := ⟨x, hx⟩ with hpxdef
  set py : Plus G := ⟨y, hy⟩ with hpydef
  obtain ⟨t, htT, htπ, htz⟩ := tight_pos hπ₀ hface z
  set t₀ := t - Pi.single z 1 with ht₀
  have hdecomp : t = t₀ + Pi.single z 1 := by
    funext a
    by_cases ha : a = z
    · subst ha; simp [t₀]; omega
    · simp [t₀, ha]
  set t' := t₀ + Pi.single px 1 + Pi.single py 1 with ht'
  have hT : t' ∈ T G g₀ := by
    obtain ⟨hsum, -⟩ := htT
    refine ⟨?_, ?_⟩
    · rw [hdecomp] at hsum
      simp only [t', Pi.add_apply, add_smul, Finset.sum_add_distrib, sum_single_smul,
        one_smul] at hsum ⊢
      rw [← hsum, hzdef, hpxdef, hpydef]
      abel
    · intro h0
      have := congrFun h0 px
      simp [t'] at this
  have h1 := hface.2.1 _ hT
  rw [hdecomp] at htπ
  simp only [t', castVec_add, castVec_single, dotProduct_add, dotProduct_single, Nat.cast_one,
    mul_one] at h1 htπ
  linarith

end faces

section lift

variable {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {g₀ : G} {π : Plus G → ℝ} {π₀ : ℝ}

lemma ext_lift {H : Type*} [AddCommGroup H] [DecidableEq H] (ψ : G →+ H) (π' : Plus H → ℝ)
    (x : G) : ext (liftCoeff ψ π') x = ext π' (ψ x) := by
  by_cases hx : x = 0
  · subst hx; simp [Gomory69.Lifting.ext]
  · rw [ext_of_ne _ x hx]; rfl

lemma face_of_lift {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (ψ : G →+ H) (hψ : Function.Surjective ψ) (π' : Plus H → ℝ)
    (hlift : π = liftCoeff ψ π') (hπ₀ : 0 < π₀) (hface : IsFace G g₀ π π₀) :
    IsFace H (ψ g₀) π' π₀ := by
  set φ : H → G := Function.surjInv hψ with hφdef
  have hφ : ∀ h, ψ (φ h) = h := Function.surjInv_eq hψ
  have hφne : ∀ h : Plus H, φ h ≠ 0 := by
    intro h e; apply h.2; rw [← hφ h, e, map_zero]
  let φ' : Plus H → Plus G := fun h => ⟨φ h, hφne h⟩
  have hφ'inj : Function.Injective φ' := by
    intro a b e
    apply Subtype.ext
    have := congrArg (fun x : Plus G => ψ (x : G)) e
    simpa [φ', hφ] using this
  have hπφ : ∀ h : Plus H, π (φ' h) = π' h := by
    intro h
    rw [hlift]
    show ext π' (ψ (φ h)) = π' h
    rw [hφ]; exact ext_coe π' h
  have hextπ : ∀ x : G, ext π x = ext π' (ψ x) := by
    intro x; rw [hlift]; exact ext_lift ψ π' x
  refine ⟨?_, ?_, ?_⟩
  · -- π' ≠ 0
    intro h0
    apply hface.1
    rw [hlift, h0]
    funext x
    simp [liftCoeff, Gomory69.Lifting.ext]
  · -- lower bound
    intro τ hτ
    obtain ⟨hτsum, hτne⟩ := hτ
    let base : Plus G → ℕ := fun x => ∑ h : Plus H, if φ' h = x then τ h else 0
    have hsum_base : ∑ x, base x • (x : G) = ∑ h, τ h • φ h :=
      sum_reindex φ' τ (fun x => (x : G))
    set c : G := g₀ - ∑ x, base x • (x : G) with hc
    let extra : Plus G → ℕ := fun x => if (x : G) = c then 1 else 0
    have hsum_extra : ∑ x, extra x • (x : G) = c := by
      have := sum_plus_ite c (fun x => x) rfl
      rw [← this]
      apply Finset.sum_congr rfl
      intro x _
      by_cases e : (x : G) = c
      · simp [extra, e]
      · simp [extra, e, Ne.symm e]
    have hψc : ψ c = 0 := by
      rw [hc, map_sub, hsum_base, map_sum]
      simp only [map_nsmul, hφ]
      rw [hτsum, sub_self]
    have hT : base + extra ∈ T G g₀ := by
      refine ⟨?_, ?_⟩
      · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hsum_extra]
        rw [hc]; abel
      · intro h0
        obtain ⟨h1, hh1⟩ : ∃ h, τ h ≠ 0 := by
          by_contra hh
          push Not at hh
          exact hτne (funext hh)
        have := congrFun h0 (φ' h1)
        simp only [Pi.add_apply, Pi.zero_apply] at this
        have hb : base (φ' h1) = τ h1 := by
          simp only [base]
          rw [Finset.sum_eq_single h1]
          · simp
          · intro b _ hb
            rw [if_neg]
            intro e
            exact hb (hφ'inj e)
          · simp
        omega
    have hle := hface.2.1 _ hT
    have e1 : π ⬝ᵥ castVec base = π' ⬝ᵥ castVec τ := by
      have := sum_reindex φ' (fun h => (τ h : ℝ)) (fun x => π x)
      simp only [smul_eq_mul] at this
      simp only [dotProduct, castVec, base, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
      calc ∑ x, π x * ∑ h : Plus H, (if φ' h = x then (τ h : ℝ) else 0)
          = ∑ x, (∑ h : Plus H, (if φ' h = x then (τ h : ℝ) else 0)) * π x := by
            apply Finset.sum_congr rfl; intro x _; ring
        _ = ∑ h, (τ h : ℝ) * π (φ' h) := this
        _ = ∑ h, π' h * (τ h : ℝ) := by
            apply Finset.sum_congr rfl; intro h _; rw [hπφ]; ring
    have e2 : π ⬝ᵥ castVec extra = 0 := by
      simp only [dotProduct, castVec, extra, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite,
        mul_one, mul_zero]
      have := sum_plus_ite c (ext π) (ext_zero' π)
      rw [hextπ c, hψc, ext_zero'] at this
      refine Eq.trans (Finset.sum_congr rfl ?_) this
      intro x _
      by_cases e : (x : G) = c
      · rw [if_pos e, if_pos e.symm, ext_coe]
      · rw [if_neg e, if_neg (Ne.symm e)]
    rw [castVec_add, dotProduct_add, e1, e2, add_zero] at hle
    exact hle
  · -- affine span
    apply Set.Subset.antisymm
    · intro x hx
      exact affineSpan_level (dotL π') π₀ _
        (by rintro _ ⟨τ, ⟨-, hτπ⟩, rfl⟩; exact hτπ) x hx
    · intro y hy
      simp only [Set.mem_ofPred_eq] at hy
      let x : Plus G → ℝ := fun g' => ∑ h : Plus H, if φ' h = g' then y h else 0
      have hx : π ⬝ᵥ x = π₀ := by
        have := sum_reindex φ' y (fun x => π x)
        simp only [smul_eq_mul] at this
        rw [← hy]
        simp only [dotProduct, x]
        calc ∑ g', π g' * ∑ h : Plus H, (if φ' h = g' then y h else 0)
            = ∑ g', (∑ h : Plus H, (if φ' h = g' then y h else 0)) * π g' := by
              apply Finset.sum_congr rfl; intro g' _; ring
          _ = ∑ h, y h * π (φ' h) := this
          _ = ∑ h, π' h * y h := by
              apply Finset.sum_congr rfl; intro h _; rw [hπφ]; ring
      have hxspan : x ∈ (affineSpan ℝ (castVec '' {t | t ∈ T G g₀ ∧ π ⬝ᵥ castVec t = π₀}) :
          Set (Plus G → ℝ)) := by
        rw [hface.2.2]; exact hx
      let M : Matrix (Plus H) (Plus G) ℝ := fun h g' => if ψ (g' : G) = (h : H) then 1 else 0
      let L : (Plus G → ℝ) →ₗ[ℝ] (Plus H → ℝ) := Matrix.mulVecLin M
      have hLapply : ∀ z : Plus G → ℝ, ∀ h, L z h = ∑ g', M h g' * z g' := by
        intro z h
        simp [L, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      have hLx : L x = y := by
        funext h
        rw [hLapply]
        have := sum_reindex φ' y (fun g' => M h g')
        simp only [smul_eq_mul] at this
        calc ∑ g', M h g' * x g' = ∑ g', x g' * M h g' := by
              apply Finset.sum_congr rfl; intro g' _; ring
          _ = ∑ h', y h' * M h (φ' h') := this
          _ = y h := by
              rw [Finset.sum_eq_single h]
              · simp [M, φ', hφ]
              · intro b _ hb
                simp only [M, φ', hφ]
                rw [if_neg (fun e => hb (Subtype.ext e)), mul_zero]
              · simp
      have hLS : L.toAffineMap '' (castVec '' {t | t ∈ T G g₀ ∧ π ⬝ᵥ castVec t = π₀}) ⊆
          castVec '' {τ | τ ∈ T H (ψ g₀) ∧ π' ⬝ᵥ castVec τ = π₀} := by
        rintro _ ⟨_, ⟨t, ⟨htT, htπ⟩, rfl⟩, rfl⟩
        obtain ⟨htsum, -⟩ := htT
        let τ : Plus H → ℕ := fun h => ∑ g' : Plus G, if ψ (g' : G) = (h : H) then t g' else 0
        have hLt : L (castVec t) = castVec τ := by
          funext h
          rw [hLapply]
          simp only [M, castVec, τ, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, ite_mul, one_mul,
            zero_mul]
        have hτsum : ∑ h, τ h • (h : H) = ψ g₀ := by
          rw [← htsum, map_sum]
          simp only [τ, Finset.sum_smul, ite_smul, zero_smul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro g' _
          rw [map_nsmul]
          exact sum_plus_ite (ψ (g' : G)) (fun h => t g' • h) (smul_zero _)
        have hτπ : π' ⬝ᵥ castVec τ = π₀ := by
          rw [← htπ]
          simp only [dotProduct, castVec, τ, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero,
            Finset.mul_sum, mul_ite, mul_zero]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro g' _
          have := sum_plus_ite (ψ (g' : G)) (fun h => ext π' h * (t g' : ℝ)) (by simp [Gomory69.Lifting.ext])
          rw [← hextπ, ext_coe] at this
          rw [← this]
          apply Finset.sum_congr rfl
          intro h _
          by_cases e : ψ (g' : G) = (h : H)
          · rw [if_pos e, if_pos e, ext_coe]
          · rw [if_neg e, if_neg e]
        refine ⟨τ, ⟨⟨hτsum, ?_⟩, hτπ⟩, ?_⟩
        · intro h0
          have hc0 : castVec τ = 0 := by
            funext h
            have := congrFun h0 h
            simp only [Pi.zero_apply] at this
            simp only [castVec, Pi.zero_apply, this, Nat.cast_zero]
          rw [hc0, dotProduct_zero] at hτπ
          linarith
        · simp only [LinearMap.coe_toAffineMap]
          exact hLt.symm
      have h1 : L.toAffineMap x ∈ (affineSpan ℝ (castVec '' {t | t ∈ T G g₀ ∧
          π ⬝ᵥ castVec t = π₀})).map L.toAffineMap := AffineSubspace.mem_map.2 ⟨x, hxspan, rfl⟩
      rw [AffineSubspace.map_span] at h1
      have h2 := affineSpan_mono ℝ hLS h1
      simp only [LinearMap.coe_toAffineMap] at h2
      rw [hLx] at h2
      exact h2

end lift

end P2M_ac118980

open P2M_ac118980 in
theorem solution {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (g₀ : G) (π : Plus G → ℝ) (π₀ : ℝ) (hπ₀ : 0 < π₀)
    (hface : IsFace G g₀ π π₀) (g : Plus G) (hg : π g = 0) :
    ∃ (H : Type u) (_ : AddCommGroup H) (_ : Fintype H) (_ : DecidableEq H)
      (ψ : G →+ H) (π' : Plus H → ℝ),
      Function.Surjective ψ ∧ ψ (g : G) = 0 ∧ IsFace H (ψ g₀) π' π₀ ∧
        π = liftCoeff ψ π' := by
  set K := AddSubgroup.zmultiples (g : G) with hKdef
  have hnn := ext_nonneg hπ₀ hface
  have hsub := face_subadd hπ₀ hface
  have hKn : ∀ n : ℕ, ext π (n • (g : G)) = 0 := by
    intro n
    induction n with
    | zero => simp [Gomory69.Lifting.ext]
    | succ n ih =>
      apply le_antisymm _ (hnn _)
      rw [succ_nsmul]
      calc ext π (n • (g : G) + g) ≤ ext π (n • (g : G)) + ext π g := hsub _ _
        _ = 0 := by rw [ih, ext_coe, hg]; simp
  have hK0 : ∀ z ∈ K, ext π z = 0 := by
    intro z hz
    rw [hKdef, ← mem_multiples_iff_mem_zmultiples] at hz
    obtain ⟨n, rfl⟩ := hz
    exact hKn n
  have hKinv : ∀ x, ∀ z ∈ K, ext π (x + z) = ext π x := by
    intro x z hz
    apply le_antisymm
    · calc ext π (x + z) ≤ ext π x + ext π z := hsub _ _
        _ = ext π x := by rw [hK0 z hz, add_zero]
    · calc ext π x = ext π ((x + z) + -z) := by rw [add_neg_cancel_right]
        _ ≤ ext π (x + z) + ext π (-z) := hsub _ _
        _ = ext π (x + z) := by rw [hK0 (-z) (K.neg_mem hz), add_zero]
  let ψ : G →+ G ⧸ K := QuotientAddGroup.mk' K
  have hψ : Function.Surjective ψ := QuotientAddGroup.mk'_surjective K
  let φ : G ⧸ K → G := Function.surjInv hψ
  have hφ : ∀ h, ψ (φ h) = h := Function.surjInv_eq hψ
  let instF : Fintype (G ⧸ K) := Fintype.ofFinite _
  let instD : DecidableEq (G ⧸ K) := Classical.decEq _
  let π' : Plus (G ⧸ K) → ℝ := fun h => ext π (φ h)
  have hlift : π = liftCoeff ψ π' := by
    funext x
    show π x = ext π' (ψ x)
    by_cases hx : ψ (x : G) = 0
    · rw [show ext π' (ψ x) = 0 by simp [Gomory69.Lifting.ext, hx]]
      have : (x : G) ∈ K := (QuotientAddGroup.eq_zero_iff _).1 hx
      rw [← ext_coe π x]
      exact hK0 _ this
    · rw [ext_of_ne π' _ hx]
      show π x = ext π (φ (ψ x))
      have hz : -(x : G) + φ (ψ x) ∈ K := by
        have := hφ (ψ x)
        exact (QuotientAddGroup.eq).1 this.symm
      have : φ (ψ x) = (x : G) + (-(x : G) + φ (ψ x)) := by abel
      rw [this, hKinv _ _ hz, ext_coe]
  refine ⟨G ⧸ K, inferInstance, instF, instD, ψ, π', hψ, ?_, ?_, hlift⟩
  · exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples _)
  · exact face_of_lift ψ hψ π' hlift hπ₀ hface
