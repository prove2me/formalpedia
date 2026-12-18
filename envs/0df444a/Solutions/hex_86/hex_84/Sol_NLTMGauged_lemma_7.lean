-- Prove2me | solution 1 for NLTMGauged.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:33:09.646636+00:00
-- url     : https://prove2.me/submissions/9e8e3331-0eeb-4f47-8209-8dca9e8db400

import Mathlib
import Definitions.hex_d2.hex_0a.Def_NLTMGauged_Code

open Matrix
open scoped ComplexOrder

namespace NLTMGauged.Aux7

open NLTMGauged

variable {V : Type} [Fintype V] [DecidableEq V]

/-- An elementwise form of "supported within `R`". -/
def Loc (O : QOp V) (R : Finset V) : Prop :=
  (∀ x y : V → Fin 2, (∃ v, v ∉ R ∧ x v ≠ y v) → O x y = 0) ∧
  (∀ x y x' y' : V → Fin 2, (∀ v ∈ R, x v = x' v) → (∀ v ∈ R, y v = y' v) →
     (∀ v, v ∉ R → x v = y v) → (∀ v, v ∉ R → x' v = y' v) → O x y = O x' y')

theorem supp_iff (O : QOp V) (R : Finset V) :
    SupportedOn (d := fun _ : V => 2) O R ↔ Loc O R := by
  constructor
  · rintro ⟨A, rfl⟩
    constructor
    · rintro x y ⟨v, hv, hne⟩
      simp only [embedOp, Matrix.of_apply]
      rw [if_neg]
      intro h
      exact hne (h v hv)
    · intro x y x' y' hx hy h1 h2
      simp only [embedOp, Matrix.of_apply]
      rw [if_pos h1, if_pos h2]
      congr 1
      · funext ⟨v, hv⟩; exact hx v hv
      · funext ⟨v, hv⟩; exact hy v hv
  · rintro ⟨h1, h2⟩
    let ext : (∀ v : R, Fin ((fun _ : V => 2) v)) → V → Fin 2 :=
      fun a v => if h : v ∈ R then a ⟨v, h⟩ else 0
    refine ⟨fun a b => O (ext a) (ext b), ?_⟩
    ext x y
    simp only [embedOp, Matrix.of_apply]
    split_ifs with h
    · apply h2
      · intro v hv; simp [ext, hv]
      · intro v hv; simp [ext, hv]
      · exact h
      · intro v hv; simp [ext, hv]
    · push_neg at h
      obtain ⟨v, hv, hne⟩ := h
      exact h1 x y ⟨v, hv, hne⟩

theorem loc_univ (O : QOp V) : Loc O Finset.univ := by
  constructor
  · rintro x y ⟨v, hv, _⟩
    exact absurd (Finset.mem_univ v) hv
  · intro x y x' y' hx hy _ _
    have e1 : x = x' := funext fun v => hx v (Finset.mem_univ v)
    have e2 : y = y' := funext fun v => hy v (Finset.mem_univ v)
    rw [e1, e2]

theorem loc_mono {O : QOp V} {R R' : Finset V} (h : Loc O R) (hRR : R ⊆ R') : Loc O R' := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · rintro x y ⟨v, hv, hne⟩
    exact h1 x y ⟨v, fun hvR => hv (hRR hvR), hne⟩
  · intro x y x' y' hx hy hxy hxy'
    by_cases hc : ∃ v, v ∉ R ∧ x v ≠ y v
    · obtain ⟨v, hv, hne⟩ := hc
      have hvR' : v ∈ R' := by
        by_contra hvR'
        exact hne (hxy v hvR')
      rw [h1 x y ⟨v, hv, hne⟩, h1 x' y' ⟨v, hv, by rw [← hx v hvR', ← hy v hvR']; exact hne⟩]
    · push_neg at hc
      apply h2 x y x' y' (fun v hv => hx v (hRR hv)) (fun v hv => hy v (hRR hv)) hc
      intro v hv
      by_cases hvR' : v ∈ R'
      · rw [← hx v hvR', ← hy v hvR']; exact hc v hv
      · exact hxy' v hvR'

theorem loc_inter {O : QOp V} {R₁ R₂ : Finset V} (h₁ : Loc O R₁) (h₂ : Loc O R₂) :
    Loc O (R₁ ∩ R₂) := by
  constructor
  · rintro x y ⟨v, hv, hne⟩
    rw [Finset.mem_inter, not_and_or] at hv
    rcases hv with hv | hv
    · exact h₁.1 x y ⟨v, hv, hne⟩
    · exact h₂.1 x y ⟨v, hv, hne⟩
  · intro x y x' y' hx hy hxy hxy'
    -- intermediate pair: agree with `(x, y)` on `R₂`, with `(x', y')` off `R₂`
    let x'' : V → Fin 2 := fun v => if v ∈ R₂ then x v else x' v
    let y'' : V → Fin 2 := fun v => if v ∈ R₂ then y v else y' v
    have hxy2 : ∀ v, v ∉ R₂ → x v = y v := fun v hv =>
      hxy v (fun h => hv (Finset.mem_inter.mp h).2)
    have hxy2' : ∀ v, v ∉ R₂ → x' v = y' v := fun v hv =>
      hxy' v (fun h => hv (Finset.mem_inter.mp h).2)
    have hxy1' : ∀ v, v ∉ R₁ → x' v = y' v := fun v hv =>
      hxy' v (fun h => hv (Finset.mem_inter.mp h).1)
    have e1 : O x y = O x'' y'' := by
      apply h₂.2 x y x'' y''
      · intro v hv; simp [x'', hv]
      · intro v hv; simp [y'', hv]
      · exact hxy2
      · intro v hv; simp [x'', y'', hv, hxy2' v hv]
    have e2 : O x'' y'' = O x' y' := by
      apply h₁.2 x'' y'' x' y'
      · intro v hv
        by_cases hv2 : v ∈ R₂
        · simp only [x'', hv2, if_true]; exact hx v (Finset.mem_inter.mpr ⟨hv, hv2⟩)
        · simp [x'', hv2]
      · intro v hv
        by_cases hv2 : v ∈ R₂
        · simp only [y'', hv2, if_true]; exact hy v (Finset.mem_inter.mpr ⟨hv, hv2⟩)
        · simp [y'', hv2]
      · intro v hv
        by_cases hv2 : v ∈ R₂
        · simp only [x'', y'', hv2, if_true]
          exact hxy v (fun h => hv (Finset.mem_inter.mp h).1)
        · simp only [x'', y'', hv2, if_false]; exact hxy2' v hv2
      · exact hxy1'
    rw [e1, e2]

theorem loc_conjTranspose {O : QOp V} {R : Finset V} (h : Loc O R) : Loc Oᴴ R := by
  constructor
  · rintro x y ⟨v, hv, hne⟩
    rw [Matrix.conjTranspose_apply, h.1 y x ⟨v, hv, Ne.symm hne⟩, star_zero]
  · intro x y x' y' hx hy hxy hxy'
    rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
      h.2 y x y' x' hy hx (fun v hv => (hxy v hv).symm) (fun v hv => (hxy' v hv).symm)]

theorem loc_eq {E : QOp V} {R : Finset V} (h : Loc E R) {x z x' z' : V → Fin 2}
    (hx : ∀ v ∈ R, x v = x' v) (hz : ∀ v ∈ R, z v = z' v)
    (hiff : ∀ v, v ∉ R → (x v = z v ↔ x' v = z' v)) : E x z = E x' z' := by
  by_cases hc : ∃ v, v ∉ R ∧ x v ≠ z v
  · obtain ⟨v, hv, hne⟩ := hc
    rw [h.1 x z ⟨v, hv, hne⟩, h.1 x' z' ⟨v, hv, fun he => hne ((hiff v hv).mpr he)⟩]
  · push_neg at hc
    exact h.2 x z x' z' hx hz hc (fun v hv => (hiff v hv).mp (hc v hv))

theorem loc_mul {E F : QOp V} {R R' : Finset V} (hE : Loc E R) (hF : Loc F R') :
    Loc (E * F) (R ∪ R') := by
  constructor
  · rintro x y ⟨v, hv, hne⟩
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro z _
    rw [Finset.mem_union, not_or] at hv
    by_cases hxz : x v = z v
    · have : z v ≠ y v := by rw [← hxz]; exact hne
      rw [hF.1 z y ⟨v, hv.2, this⟩, mul_zero]
    · rw [hE.1 x z ⟨v, hv.1, hxz⟩, zero_mul]
  · intro x y x' y' hx hy hxy hxy'
    rw [Matrix.mul_apply, Matrix.mul_apply]
    set U := R ∪ R' with hU
    let φ : (V → Fin 2) → (V → Fin 2) := fun z v =>
      if v ∈ U then z v else Equiv.swap (x v) (x' v) (z v)
    have hinv : Function.Involutive φ := by
      intro z
      funext v
      by_cases hv : v ∈ U
      · simp [φ, hv]
      · simp [φ, hv, Equiv.swap_apply_self]
    have hterm : ∀ z, E x z * F z y = E x' (φ z) * F (φ z) y' := by
      intro z
      have hswap : ∀ v, v ∉ U → (x v = z v ↔ x' v = φ z v) := by
        intro v hv
        simp only [φ, hv, if_false]
        constructor
        · intro h; rw [← h, Equiv.swap_apply_left]
        · intro h
          have := congrArg (Equiv.swap (x v) (x' v)) h
          rw [Equiv.swap_apply_right, Equiv.swap_apply_self] at this
          exact this
      congr 1
      · apply loc_eq hE
        · intro v hv; exact hx v (Finset.mem_union_left _ hv)
        · intro v hv
          have hvU : v ∈ U := Finset.mem_union_left R' hv
          simp [φ, hvU]
        · intro v hv
          by_cases hvU : v ∈ U
          · simp only [φ, hvU, if_true]
            rw [hx v hvU]
          · exact hswap v hvU
      · apply loc_eq hF
        · intro v hv
          have hvU : v ∈ U := Finset.mem_union_right R hv
          simp [φ, hvU]
        · intro v hv; exact hy v (Finset.mem_union_right _ hv)
        · intro v hv
          by_cases hvU : v ∈ U
          · simp only [φ, hvU, if_true]
            rw [hy v hvU]
          · rw [← hxy v hvU, ← hxy' v hvU]
            constructor
            · intro h; exact ((hswap v hvU).mp h.symm).symm
            · intro h; exact ((hswap v hvU).mpr h.symm).symm
    rw [Finset.sum_congr rfl (fun z _ => hterm z)]
    exact Equiv.sum_comp (hinv.toPerm φ) (fun z => E x' z * F z y')

/-- An operator is supported on its support. -/
theorem loc_opSupport (O : QOp V) : Loc O (opSupport (d := fun _ : V => 2) O) := by
  classical
  have key : ∀ T : Finset V, T ⊆ Finset.univ \ opSupport (d := fun _ : V => 2) O →
      Loc O (Finset.univ \ T) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simpa using loc_univ O
    | insert v T hv ih =>
      intro hsub
      have hT : T ⊆ Finset.univ \ opSupport (d := fun _ : V => 2) O :=
        (Finset.subset_insert v T).trans hsub
      have hvS : v ∉ opSupport (d := fun _ : V => 2) O := by
        have := hsub (Finset.mem_insert_self v T)
        rw [Finset.mem_sdiff] at this
        exact this.2
      have hloc : Loc O (Finset.univ.erase v) := by
        rw [← supp_iff]
        by_contra hns
        apply hvS
        simp only [opSupport, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hns
      have := loc_inter (ih hT) hloc
      convert this using 1
      ext w
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or,
        Finset.mem_inter, Finset.mem_erase, and_true]
      tauto
  have := key (Finset.univ \ opSupport (d := fun _ : V => 2) O) le_rfl
  simpa using this

theorem opSupport_subset {O : QOp V} {R : Finset V} (h : Loc O R) :
    opSupport (d := fun _ : V => 2) O ⊆ R := by
  intro v hv
  by_contra hvR
  simp only [opSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  apply hv
  rw [supp_iff]
  apply loc_mono h
  intro w hw
  rw [Finset.mem_erase]
  exact ⟨fun h' => hvR (h' ▸ hw), Finset.mem_univ w⟩

/-- Support of a sandwiched product. -/
theorem card_opSupport_sandwich (E O F : QOp V) :
    (opSupport (d := fun _ : V => 2) (Eᴴ * O * F)).card ≤
      (opSupport (d := fun _ : V => 2) E).card + (opSupport (d := fun _ : V => 2) O).card +
        (opSupport (d := fun _ : V => 2) F).card := by
  have h := loc_mul (loc_mul (loc_conjTranspose (loc_opSupport E)) (loc_opSupport O))
    (loc_opSupport F)
  have hs := opSupport_subset h
  calc _ ≤ ((opSupport (d := fun _ : V => 2) E ∪ opSupport (d := fun _ : V => 2) O) ∪
        opSupport (d := fun _ : V => 2) F).card := Finset.card_le_card hs
    _ ≤ (opSupport (d := fun _ : V => 2) E ∪ opSupport (d := fun _ : V => 2) O).card +
        (opSupport (d := fun _ : V => 2) F).card := Finset.card_union_le _ _
    _ ≤ _ := by
        have := Finset.card_union_le (opSupport (d := fun _ : V => 2) E)
          (opSupport (d := fun _ : V => 2) O)
        omega

theorem dot_adj' {m k : Type} [Fintype m] [Fintype k] (A : Matrix m k ℂ) (u : k → ℂ)
    (v : m → ℂ) : star (A *ᵥ u) ⬝ᵥ v = star u ⬝ᵥ (Aᴴ *ᵥ v) := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]

/-- Small support forces a compressed scalar. -/
theorem ics_of_small (C : Submodule ℂ ((V → Fin 2) → ℂ)) (A : QOp V)
    (h : (((opSupport (d := fun _ : V => 2) A).card : ℕ) : ℕ∞) < codeDistance C) :
    IsCompressedScalar C A := by
  by_contra hns
  have := iInf₂_le (f := fun (O : QOp V) (_ : ¬ IsCompressedScalar C O) =>
    (((opSupport (d := fun _ : V => 2) O).card : ℕ) : ℕ∞)) A hns
  exact absurd (lt_of_le_of_lt this h) (lt_irrefl _)

theorem ics_add {C : Submodule ℂ ((V → Fin 2) → ℂ)} {A B : QOp V}
    (hA : IsCompressedScalar C A) (hB : IsCompressedScalar C B) : IsCompressedScalar C (A + B) := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  exact ⟨a + b, by rw [Matrix.mul_add, Matrix.add_mul, ha, hb, add_smul]⟩

theorem ics_smul {C : Submodule ℂ ((V → Fin 2) → ℂ)} {A : QOp V} (c : ℂ)
    (hA : IsCompressedScalar C A) : IsCompressedScalar C (c • A) := by
  obtain ⟨a, ha⟩ := hA
  exact ⟨c * a, by rw [Matrix.mul_smul, Matrix.smul_mul, ha, smul_smul]⟩

theorem ics_zero (C : Submodule ℂ ((V → Fin 2) → ℂ)) : IsCompressedScalar C (0 : QOp V) :=
  ⟨0, by simp⟩

/-- The projector onto `C` fixes `C` and is Hermitian. -/
theorem projOnto_fix (C : Submodule ℂ ((V → Fin 2) → ℂ)) (c : (V → Fin 2) → ℂ) (hc : c ∈ C) :
    projOnto C *ᵥ c = c := by
  set L : ((V → Fin 2) → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (V → Fin 2) :=
    (WithLp.linearEquiv 2 ℂ ((V → Fin 2) → ℂ)).symm.toLinearMap with hL
  set K := C.map L with hK
  have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (projOnto C) = K.starProjection := by
    simp only [projOnto]
    exact StarAlgEquiv.apply_symm_apply _ _
  have h2 : K.starProjection (WithLp.toLp 2 c) = WithLp.toLp 2 c := by
    rw [Submodule.starProjection_eq_self_iff, hK, Submodule.mem_map]
    exact ⟨c, hc, rfl⟩
  have h3 := congrArg WithLp.ofLp h2
  rw [← h1, Matrix.ofLp_toEuclideanCLM] at h3
  exact h3

theorem projOnto_herm (C : Submodule ℂ ((V → Fin 2) → ℂ)) : (projOnto C)ᴴ = projOnto C := by
  set L : ((V → Fin 2) → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (V → Fin 2) :=
    (WithLp.linearEquiv 2 ℂ ((V → Fin 2) → ℂ)).symm.toLinearMap with hL
  set K := C.map L with hK
  have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (projOnto C) = K.starProjection := by
    simp only [projOnto]
    exact StarAlgEquiv.apply_symm_apply _ _
  have h2 : Matrix.toEuclideanCLM (𝕜 := ℂ) (projOnto C)ᴴ =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (projOnto C) := by
    rw [← Matrix.star_eq_conjTranspose, map_star, h1]
    exact isSelfAdjoint_starProjection K
  exact (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := V → Fin 2)).injective h2

/-- Matrix elements of a compressed scalar between vectors of `C`. -/
theorem ics_inner {C : Submodule ℂ ((V → Fin 2) → ℂ)} {A : QOp V} (hA : IsCompressedScalar C A) :
    ∃ β : ℂ, (∀ u' ∈ C, ∀ v' ∈ C, star u' ⬝ᵥ (A *ᵥ v') = β * (star u' ⬝ᵥ v')) := by
  obtain ⟨β, hβ⟩ := hA
  refine ⟨β, fun u' hu' v' hv' => ?_⟩
  have e1 : A *ᵥ v' = A *ᵥ (projOnto C *ᵥ v') := by rw [projOnto_fix C v' hv']
  have e2 : star u' ⬝ᵥ (A *ᵥ (projOnto C *ᵥ v')) =
      star u' ⬝ᵥ (projOnto C *ᵥ (A *ᵥ (projOnto C *ᵥ v'))) := by
    rw [← projOnto_herm C, ← dot_adj', projOnto_herm C, projOnto_fix C u' hu']
  rw [e1, e2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hβ,
    Matrix.smul_mulVec, projOnto_fix C v' hv', dotProduct_smul, smul_eq_mul]

/-- A dot-orthonormal basis of a subspace, indexed by `Fin (finrank C)`. -/
theorem exists_onb (C : Submodule ℂ ((V → Fin 2) → ℂ)) :
    ∃ c : Fin (Module.finrank ℂ C) → (V → Fin 2) → ℂ,
      (∀ i, c i ∈ C) ∧ (∀ i j, star (c i) ⬝ᵥ c j = if i = j then 1 else 0) ∧
      (∀ ψ ∈ C, ψ = ∑ i, (star (c i) ⬝ᵥ ψ) • c i) := by
  set L := (WithLp.linearEquiv 2 ℂ ((V → Fin 2) → ℂ)).symm with hL
  set K := C.map L.toLinearMap with hK
  have hdim : Module.finrank ℂ K = Module.finrank ℂ C := LinearEquiv.finrank_map_eq L C
  set b := stdOrthonormalBasis ℂ K with hb
  have hinner : ∀ (u : K) (w : EuclideanSpace ℂ (V → Fin 2)),
      inner ℂ (u : EuclideanSpace ℂ (V → Fin 2)) w = star (u : EuclideanSpace ℂ (V → Fin 2)).ofLp ⬝ᵥ w.ofLp := by
    intro u w
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  refine ⟨fun i => ((b (Fin.cast hdim.symm i) : K) : EuclideanSpace ℂ (V → Fin 2)).ofLp, ?_, ?_, ?_⟩
  · intro i
    have hm := (b (Fin.cast hdim.symm i)).2
    obtain ⟨y, hy, hy'⟩ := Submodule.mem_map.mp hm
    have : ((b (Fin.cast hdim.symm i) : K) : EuclideanSpace ℂ (V → Fin 2)).ofLp = y := by
      rw [← hy']; rfl
    simp only
    rw [this]
    exact hy
  · intro i j
    have h := (orthonormal_iff_ite.mp b.orthonormal) (Fin.cast hdim.symm i) (Fin.cast hdim.symm j)
    rw [Submodule.coe_inner, hinner] at h
    simp only [Fin.cast_inj] at h
    exact h
  · intro ψ hψ
    have hmem : L ψ ∈ K := Submodule.mem_map_of_mem hψ
    have h1 := b.sum_repr' ⟨L ψ, hmem⟩
    have h2 := congrArg (fun u : K => (u : EuclideanSpace ℂ (V → Fin 2)).ofLp) h1
    simp only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, WithLp.ofLp_smul] at h2
    have h3 : (L ψ).ofLp = ψ := rfl
    rw [h3] at h2
    conv_lhs => rw [← h2]
    rw [← (finCongr hdim.symm).sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    simp only [finCongr_apply]
    congr 1
    rw [Submodule.coe_inner, hinner]
    rfl

theorem opSupport_one_card : (opSupport (d := fun _ : V => 2) (1 : QOp V)).card = 0 := by
  have h : Loc (1 : QOp V) ∅ := by
    constructor
    · rintro x y ⟨v, _, hne⟩
      rw [Matrix.one_apply, if_neg]
      intro h; exact hne (h ▸ rfl)
    · intro x y x' y' _ _ hxy hxy'
      have e1 : x = y := funext fun v => hxy v (Finset.notMem_empty v)
      have e2 : x' = y' := funext fun v => hxy' v (Finset.notMem_empty v)
      rw [e1, e2, Matrix.one_apply_eq, Matrix.one_apply_eq]
  have := opSupport_subset h
  rw [Finset.subset_empty] at this
  rw [this, Finset.card_empty]

theorem errorOp_mem (C : Submodule ℂ ((V → Fin 2) → ℂ)) (t : ℕ) {Y : QOp V}
    (hY : Y ∈ Submodule.span ℂ {E : QOp V | (opSupport (d := fun _ : V => 2) E).card ≤ t})
    {ψ : (V → Fin 2) → ℂ} (hψ : ψ ∈ C) : Y *ᵥ ψ ∈ errorSpace C t := by
  induction hY using Submodule.span_induction with
  | mem E hE => exact Submodule.subset_span ⟨E, ψ, hψ, hE, rfl⟩
  | zero => rw [Matrix.zero_mulVec]; exact Submodule.zero_mem _
  | add Y Y' _ _ h1 h2 => rw [Matrix.add_mulVec]; exact Submodule.add_mem _ h1 h2
  | smul a Y _ h => rw [Matrix.smul_mulVec]; exact Submodule.smul_mem _ a h

theorem KL_ics (C : Submodule ℂ ((V → Fin 2) → ℂ)) (t : ℕ) (O : QOp V)
    (hO : ((2 * t + (opSupport (d := fun _ : V => 2) O).card : ℕ) : ℕ∞) < codeDistance C)
    {Y Z : QOp V}
    (hY : Y ∈ Submodule.span ℂ {E : QOp V | (opSupport (d := fun _ : V => 2) E).card ≤ t})
    (hZ : Z ∈ Submodule.span ℂ {E : QOp V | (opSupport (d := fun _ : V => 2) E).card ≤ t}) :
    IsCompressedScalar C (Yᴴ * O * Z) := by
  induction hY using Submodule.span_induction with
  | mem E hE =>
    induction hZ using Submodule.span_induction with
    | mem F hF =>
      apply ics_of_small
      refine lt_of_le_of_lt ?_ hO
      have h1 := card_opSupport_sandwich E O F
      have hE' : (opSupport (d := fun _ : V => 2) E).card ≤ t := hE
      have hF' : (opSupport (d := fun _ : V => 2) F).card ≤ t := hF
      exact_mod_cast (show (opSupport (d := fun _ : V => 2) (Eᴴ * O * F)).card ≤
        2 * t + (opSupport (d := fun _ : V => 2) O).card by omega)
    | zero => rw [Matrix.mul_zero]; exact ics_zero C
    | add F F' _ _ h1 h2 => rw [Matrix.mul_add]; exact ics_add h1 h2
    | smul a F _ h => rw [Matrix.mul_smul]; exact ics_smul a h
  | zero => rw [Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul]; exact ics_zero C
  | add Y Y' _ _ h1 h2 =>
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.add_mul]; exact ics_add h1 h2
  | smul a Y _ h =>
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul]; exact ics_smul _ h

theorem dot_expand {X J : Type} [Fintype X] [Fintype J] (a a' : ℂ) (x y : J → ℂ)
    (v v' : J → X → ℂ) (A : Matrix X X ℂ) :
    star (a • ∑ k, x k • v k) ⬝ᵥ (A *ᵥ (a' • ∑ l, y l • v' l)) =
      star a * a' * ∑ k, ∑ l, star (x k) * y l * (star (v k) ⬝ᵥ (A *ᵥ v' l)) := by
  simp only [star_smul, star_sum, Matrix.mulVec_smul, Matrix.mulVec_sum, smul_dotProduct,
    dotProduct_smul, sum_dotProduct, dotProduct_sum, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem entry_sandwich {X P : Type} [Fintype X] [Fintype P] (w : P → X → ℂ) (A : Matrix X X ℂ)
    (p q : P) :
    ((Matrix.of fun x p => w p x)ᴴ * A * (Matrix.of fun x p => w p x)) p q =
      star (w p) ⬝ᵥ (A *ᵥ w q) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem dot_self_zero {X : Type} [Fintype X] (v : X → ℂ) (h : star v ⬝ᵥ v = 0) : v = 0 := by
  have h1 : (star v ⬝ᵥ v).re = ∑ x, ‖v x‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [h, Complex.zero_re] at h1
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp h1.symm
  funext x
  have hx := this x (Finset.mem_univ x)
  simpa using hx

theorem main7 (n : ℕ) (C : Submodule ℂ ((Fin n → Fin 2) → ℂ)) (hC : C ≠ ⊥) (t : ℕ)
    (hd : ((2 * t : ℕ) : ℕ∞) < codeDistance C) :
    ∃ g : ℕ, ∃ W : Matrix (Fin n → Fin 2) (Fin (Module.finrank ℂ C) × Fin g) ℂ,
      Wᴴ * W = 1 ∧ matRange W = errorSpace C t ∧
      ∀ O : QOp (Fin n),
        ((2 * t + (opSupport (d := fun _ : Fin n => 2) O).card : ℕ) : ℕ∞) < codeDistance C →
        ∃ B : Matrix (Fin g) (Fin g) ℂ,
          Wᴴ * O * W =
            Matrix.kronecker (1 : Matrix (Fin (Module.finrank ℂ C)) (Fin (Module.finrank ℂ C)) ℂ)
              B := by
  classical
  obtain ⟨c, hcC, hcorth, hcspan⟩ := exists_onb C
  have hdpos : 0 < Module.finrank ℂ C :=
    Nat.pos_of_ne_zero (fun h => hC (Submodule.finrank_eq_zero.mp h))
  set i₀ : Fin (Module.finrank ℂ C) := ⟨0, hdpos⟩ with hi₀
  set c₀ := c i₀ with hc₀
  set β : QOp (Fin n) → ℂ := fun A => star c₀ ⬝ᵥ (A *ᵥ c₀) with hβdef
  have hβ : ∀ A, IsCompressedScalar C A → ∀ i j,
      star (c i) ⬝ᵥ (A *ᵥ c j) = (if i = j then 1 else 0) * β A := by
    intro A hA i j
    obtain ⟨b, hb⟩ := ics_inner hA
    have h0 := hb _ (hcC i₀) _ (hcC i₀)
    rw [hcorth i₀ i₀, if_pos rfl, mul_one] at h0
    rw [hb _ (hcC i) _ (hcC j), hcorth i j, hβdef]
    simp only
    rw [h0]
    ring
  set 𝓔 : Submodule ℂ (QOp (Fin n)) :=
    Submodule.span ℂ {E : QOp (Fin n) | (opSupport (d := fun _ : Fin n => 2) E).card ≤ t} with h𝓔
  set bO := Module.finBasis ℂ 𝓔 with hbO
  set E : Fin (Module.finrank ℂ 𝓔) → QOp (Fin n) := fun k => (bO k : QOp (Fin n)) with hE
  have hEmem : ∀ k, E k ∈ 𝓔 := fun k => (bO k).2
  have hKL : ∀ O : QOp (Fin n),
      ((2 * t + (opSupport (d := fun _ : Fin n => 2) O).card : ℕ) : ℕ∞) < codeDistance C →
      ∀ k l, IsCompressedScalar C ((E k)ᴴ * O * E l) :=
    fun O hO k l => KL_ics C t O hO (hEmem k) (hEmem l)
  have hKL1 : ∀ k l, IsCompressedScalar C ((E k)ᴴ * 1 * E l) := by
    apply hKL
    rw [opSupport_one_card, add_zero]
    exact hd
  -- the Gram matrix of the vectors `E_k c₀`
  set G : Matrix (Fin n → Fin 2) (Fin (Module.finrank ℂ 𝓔)) ℂ :=
    Matrix.of fun x k => (E k *ᵥ c₀) x with hG
  set γ := Gᴴ * G with hγdef
  have hγpsd : γ.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self G
  have hγH : γ.IsHermitian := hγpsd.1
  have hγent : ∀ k l, γ k l = β ((E k)ᴴ * 1 * E l) := by
    intro k l
    rw [hγdef, Matrix.mul_apply, hβdef]
    simp only [Matrix.mul_one]
    rw [← Matrix.mulVec_mulVec, ← dot_adj']
    simp [dotProduct, hG, Matrix.conjTranspose_apply]
  set μ := hγH.eigenvalues with hμ
  set u : Fin (Module.finrank ℂ 𝓔) → Fin (Module.finrank ℂ 𝓔) → ℂ :=
    fun r => (hγH.eigenvectorBasis r).ofLp with hu
  have hμ0 : ∀ r, 0 ≤ μ r := hγpsd.eigenvalues_nonneg
  have hueig : ∀ r, γ *ᵥ u r = (μ r : ℂ) • u r := by
    intro r
    have := hγH.mulVec_eigenvectorBasis r
    simp only [hu]
    rw [this]
    ext k
    simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    rfl
  have huorth : ∀ r r', star (u r) ⬝ᵥ u r' = if r = r' then 1 else 0 := by
    intro r r'
    have h := (orthonormal_iff_ite.mp hγH.eigenvectorBasis.orthonormal) r r'
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    exact h
  have hucomp : ∀ k l, ∑ r, star (u r k) * u r l = if k = l then 1 else 0 := by
    intro k l
    have h := hγH.eigenvectorBasis.sum_repr' (EuclideanSpace.single k 1)
    have h2 := congrArg (fun v : EuclideanSpace ℂ (Fin (Module.finrank ℂ 𝓔)) => v.ofLp l) h
    simp only [EuclideanSpace.inner_single_right, one_mul, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, EuclideanSpace.ofLp_single] at h2
    rw [Pi.single_apply] at h2
    simp only [hu]
    rw [show (if k = l then (1 : ℂ) else 0) = if l = k then 1 else 0 by
      by_cases hkl : k = l <;> simp [hkl, eq_comm]]
    rw [← h2]
    apply Finset.sum_congr rfl
    intro r _
    rw [Complex.star_def]
  -- the positive spectrum
  set Pos := {r : Fin (Module.finrank ℂ 𝓔) // 0 < μ r} with hPos
  set g := Fintype.card Pos with hg
  set e : Fin g ≃ Pos := (Fintype.equivFin Pos).symm with he
  set R : Fin g → Fin (Module.finrank ℂ 𝓔) := fun s => (e s).1 with hR
  have hRpos : ∀ s, 0 < μ (R s) := fun s => (e s).2
  have hRinj : Function.Injective R := fun s s' h => e.injective (Subtype.ext h)
  set sc : Fin g → ℝ := fun s => (Real.sqrt (μ (R s)))⁻¹ with hsc
  set w : Fin (Module.finrank ℂ C) × Fin g → (Fin n → Fin 2) → ℂ :=
    fun p => ((sc p.2 : ℝ) : ℂ) • ∑ k, u (R p.2) k • (E k *ᵥ c p.1) with hw
  set W : Matrix (Fin n → Fin 2) (Fin (Module.finrank ℂ C) × Fin g) ℂ :=
    Matrix.of fun x p => w p x with hW
  -- the key matrix-element formula
  have hinner : ∀ A : QOp (Fin n), (∀ k l, IsCompressedScalar C ((E k)ᴴ * A * E l)) →
      ∀ p q, star (w p) ⬝ᵥ (A *ᵥ w q) = (if p.1 = q.1 then 1 else 0) *
        (((sc p.2 * sc q.2 : ℝ) : ℂ) *
          ∑ k, ∑ l, star (u (R p.2) k) * u (R q.2) l * β ((E k)ᴴ * A * E l)) := by
    intro A hA p q
    simp only [hw]
    rw [dot_expand]
    have h1 : ∀ k l, star (E k *ᵥ c p.1) ⬝ᵥ (A *ᵥ (E l *ᵥ c q.1)) =
        (if p.1 = q.1 then 1 else 0) * β ((E k)ᴴ * A * E l) := by
      intro k l
      rw [dot_adj', Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hβ _ (hA k l)]
    simp only [h1]
    rw [Complex.star_def, Complex.conj_ofReal]
    push_cast
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  -- the Gram identity
  have hgram : ∀ r r', ∑ k, ∑ l, star (u r k) * u r' l * β ((E k)ᴴ * 1 * E l) =
      (μ r' : ℂ) * (if r = r' then 1 else 0) := by
    intro r r'
    have h1 : ∑ k, ∑ l, star (u r k) * u r' l * β ((E k)ᴴ * 1 * E l) =
        star (u r) ⬝ᵥ (γ *ᵥ u r') := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, hγent, Pi.star_apply]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring
    rw [h1, hueig, dotProduct_smul, huorth, smul_eq_mul]
  have hsc2 : ∀ s, ((sc s * sc s : ℝ) : ℂ) * (μ (R s) : ℂ) = 1 := by
    intro s
    have hpos := hRpos s
    have : sc s * sc s * μ (R s) = 1 := by
      simp only [hsc]
      rw [← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    exact_mod_cast this
  refine ⟨g, W, ?_, ?_, ?_⟩
  · -- `W` is an isometry
    ext p q
    rw [show Wᴴ * W = Wᴴ * (1 : QOp (Fin n)) * W by rw [Matrix.mul_one], hW, entry_sandwich,
      hinner 1 hKL1 p q, hgram, Matrix.one_apply]
    by_cases hpq : p = q
    · subst hpq
      simp only [if_true, mul_one, one_mul]
      exact hsc2 p.2
    · rw [if_neg hpq]
      by_cases h1 : p.1 = q.1
      · have h2 : R p.2 ≠ R q.2 := by
          intro h
          apply hpq
          exact Prod.ext h1 (hRinj h)
        simp [h2]
      · simp [h1]
  · -- the range is the error space
    apply le_antisymm
    · rintro y ⟨a, rfl⟩
      rw [Matrix.toLin'_apply]
      have hcol : ∀ p, w p ∈ errorSpace C t := by
        intro p
        simp only [hw]
        apply Submodule.smul_mem
        apply Submodule.sum_mem
        intro k _
        apply Submodule.smul_mem
        exact errorOp_mem C t (hEmem k) (hcC p.1)
      have : W *ᵥ a = ∑ p, a p • w p := by
        ext x
        simp only [Matrix.mulVec, dotProduct, hW, Matrix.of_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        apply Finset.sum_congr rfl
        intro p _
        ring
      rw [this]
      exact Submodule.sum_mem _ (fun p _ => Submodule.smul_mem _ _ (hcol p))
    · apply Submodule.span_le.mpr
      rintro φ ⟨F, ψ, hψ, hF, rfl⟩
      have hcolR : ∀ p, w p ∈ matRange W := by
        intro p
        refine ⟨Pi.single p 1, ?_⟩
        rw [Matrix.toLin'_apply]
        ext x
        simp [hW, Matrix.mulVec_single]
      have hEc : ∀ k i, E k *ᵥ c i ∈ matRange W := by
        intro k i
        have hexp : E k *ᵥ c i = ∑ r, star (u r k) • ∑ l, u r l • (E l *ᵥ c i) := by
          simp only [Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          simp only [← Finset.sum_smul, hucomp]
          simp
        rw [hexp]
        apply Submodule.sum_mem
        intro r _
        apply Submodule.smul_mem
        by_cases hr : 0 < μ r
        · set s := e.symm ⟨r, hr⟩ with hs
          have hRs : R s = r := by simp [hR, hs]
          have hsq : 0 < Real.sqrt (μ r) := Real.sqrt_pos.mpr hr
          have : ∑ l, u r l • (E l *ᵥ c i) = ((Real.sqrt (μ r) : ℝ) : ℂ) • w (i, s) := by
            simp only [hw, smul_smul, hsc]
            rw [hRs, ← Complex.ofReal_mul, mul_inv_cancel₀ hsq.ne', Complex.ofReal_one, one_smul]
          rw [this]
          exact Submodule.smul_mem _ _ (hcolR _)
        · have hμr : μ r = 0 := le_antisymm (not_lt.mp hr) (hμ0 r)
          have hv : ∑ l, u r l • (E l *ᵥ c i) = 0 := by
            apply dot_self_zero
            have h0 := dot_expand 1 1 (u r) (u r) (fun l => E l *ᵥ c i) (fun l => E l *ᵥ c i) 1
            simp only [one_smul, Matrix.one_mulVec, star_one, one_mul] at h0
            rw [h0]
            have h1 : ∀ k l, star (E k *ᵥ c i) ⬝ᵥ (E l *ᵥ c i) = β ((E k)ᴴ * 1 * E l) := by
              intro k l
              rw [dot_adj', Matrix.mulVec_mulVec,
                show (E k)ᴴ * E l = (E k)ᴴ * 1 * E l by rw [Matrix.mul_one],
                hβ _ (hKL1 k l), if_pos rfl, one_mul]
            simp only [h1]
            rw [hgram r r, hμr]
            simp
          rw [hv]
          exact Submodule.zero_mem _
      have hF𝓔 : F ∈ 𝓔 := Submodule.subset_span hF
      have hFexp : F = ∑ k, (bO.repr ⟨F, hF𝓔⟩ k) • E k := by
        have := bO.sum_repr ⟨F, hF𝓔⟩
        have h2 := congrArg Subtype.val this
        simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
        exact h2.symm
      rw [hFexp, hcspan ψ hψ]
      simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sum, Matrix.mulVec_smul]
      apply Submodule.sum_mem
      intro a _
      apply Submodule.smul_mem
      apply Submodule.sum_mem
      intro b _
      apply Submodule.smul_mem
      first
        | exact hEc a b
        | exact hEc b a
  · intro O hO
    set B' : Matrix (Fin g) (Fin g) ℂ := Matrix.of fun s s' => ((sc s * sc s' : ℝ) : ℂ) *
      ∑ k, ∑ l, star (u (R s) k) * u (R s') l * β ((E k)ᴴ * O * E l) with hB'
    refine ⟨B', ?_⟩
    ext ⟨i, s⟩ ⟨j, s'⟩
    have e : Matrix.kronecker (1 : Matrix (Fin (Module.finrank ℂ C)) (Fin (Module.finrank ℂ C)) ℂ)
        B' (i, s) (j, s') =
        (1 : Matrix (Fin (Module.finrank ℂ C)) (Fin (Module.finrank ℂ C)) ℂ) i j * B' s s' :=
      Matrix.kronecker_apply _ _ _ _ _ _
    rw [e, hW, entry_sandwich, hinner O (hKL O hO) (i, s) (j, s'), Matrix.one_apply, hB',
      Matrix.of_apply]

end NLTMGauged.Aux7

open NLTMGauged

theorem solution (n : ℕ) (C : Submodule ℂ ((Fin n → Fin 2) → ℂ)) (hC : C ≠ ⊥) (t : ℕ)
    (ht : t ≤ n) (hd : ((2 * t : ℕ) : ℕ∞) < codeDistance C) :
    ∃ g : ℕ, ∃ W : Matrix (Fin n → Fin 2) (Fin (Module.finrank ℂ C) × Fin g) ℂ,
      Wᴴ * W = 1 ∧ matRange W = errorSpace C t ∧
      ∀ O : QOp (Fin n),
        ((2 * t + (opSupport (d := fun _ : Fin n => 2) O).card : ℕ) : ℕ∞) < codeDistance C →
        ∃ B : Matrix (Fin g) (Fin g) ℂ,
          Wᴴ * O * W =
            Matrix.kronecker (1 : Matrix (Fin (Module.finrank ℂ C)) (Fin (Module.finrank ℂ C)) ℂ)
              B :=
  NLTMGauged.Aux7.main7 n C hC t hd
