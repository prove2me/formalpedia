-- Prove2me | solution 1 for HaagEntropic.theorem_2_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:40:04.393485+00:00
-- url     : https://prove2.me/submissions/a9d23569-af61-4dd7-8ee0-03609be7ced1
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_18.hex_c8.Def_HaagEntropic_Spin
import Definitions.hex_7e.hex_9c.Def_HaagEntropic_Chain
import Theorems.hex_5f.hex_86.Thm_HaagEntropic_theorem_2_1
import Theorems.hex_75.hex_e6.Thm_HaagEntropic_eq_19
import Theorems.hex_2f.hex_00.Thm_HaagEntropic_eq_20

open HaagEntropic
open scoped InnerProductSpace Matrix ComplexOrder

namespace W63T22

noncomputable section

attribute [local instance] Classical.propDecidable

section Transport

variable {Ξ Ξ' : Type*} (e : Ξ ≃ Ξ') {d : ℕ}

/-- The region `e⁻¹(S')`. -/
def pre (S' : Finset Ξ') : Finset Ξ := S'.map e.symm.toEmbedding

theorem mem_pre {S' : Finset Ξ'} {x : Ξ} : x ∈ pre e S' ↔ e x ∈ S' := by
  unfold pre
  rw [Finset.mem_map_equiv, Equiv.symm_symm]

/-- Configurations on `e⁻¹(S')` versus configurations on `S'`. -/
def phi (S' : Finset Ξ') : (pre e S' → Fin d) ≃ (S' → Fin d) where
  toFun σ := fun y => σ ⟨e.symm y.1, (mem_pre e).2 (by simpa using y.2)⟩
  invFun σ' := fun x => σ' ⟨e x.1, (mem_pre e).1 x.2⟩
  left_inv σ := by
    funext x
    simp only
    congr 1
    exact Subtype.ext (by simp)
  right_inv σ' := by
    funext y
    simp only
    congr 1
    exact Subtype.ext (by simp)

/-- The pulled-back local algebra element. -/
def pull (S' : Finset Ξ') (X : LocalAlg d S') : LocalAlg d (pre e S') :=
  X.submatrix (phi e S') (phi e S')

/-- `pull` as a unital `*`-algebra homomorphism. -/
def pullStar (S' : Finset Ξ') : LocalAlg d S' →⋆ₐ[ℂ] LocalAlg d (pre e S') where
  toFun := pull e S'
  map_one' := Matrix.submatrix_one_equiv _
  map_mul' X Y := (Matrix.submatrix_mul_equiv X Y _ _ _).symm
  map_zero' := by ext; simp [pull]
  map_add' X Y := by ext; simp [pull]
  commutes' r := by
    ext σ τ
    simp only [pull, Matrix.submatrix_apply, Matrix.algebraMap_matrix_apply]
    by_cases h : σ = τ
    · subst h; simp
    · rw [if_neg h, if_neg (fun h' => h ((phi e S').injective h'))]
  map_star' X := by
    show (star X).submatrix _ _ = star (X.submatrix _ _)
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix]

theorem pullStar_apply (S' : Finset Ξ') (X : LocalAlg d S') : pullStar e S' X = pull e S' X := rfl

theorem pre_mono {S' T' : Finset Ξ'} (h : S' ⊆ T') : pre e S' ⊆ pre e T' := by
  intro x hx
  rw [mem_pre] at hx ⊢
  exact h hx

theorem pull_embed {S' T' : Finset Ξ'} (h : S' ⊆ T') (X : LocalAlg d S') :
    pull e T' (embed h X) = embed (pre_mono e h) (pull e S' X) := by
  ext σ τ
  simp only [pull, Matrix.submatrix_apply, embed]
  have hσ : (fun x : S' => (phi e T' σ) ⟨x.1, h x.2⟩) =
      phi e S' (fun x : pre e S' => σ ⟨x.1, pre_mono e h x.2⟩) := rfl
  have hτ : (fun x : S' => (phi e T' τ) ⟨x.1, h x.2⟩) =
      phi e S' (fun x : pre e S' => τ ⟨x.1, pre_mono e h x.2⟩) := rfl
  rw [hσ, hτ]
  congr 1
  apply if_congr _ rfl rfl
  constructor
  · intro H x hx
    have hy : e x.1 ∈ T' := (mem_pre e).1 x.2
    have hny : e x.1 ∉ S' := fun h' => hx ((mem_pre e).2 h')
    have := H ⟨e x.1, hy⟩ hny
    simp only [phi, Equiv.coe_fn_mk] at this
    have e1 : (⟨e.symm (e x.1), (mem_pre e).2 (by simpa using hy)⟩ : pre e T') = x :=
      Subtype.ext (by simp)
    rwa [e1] at this
  · intro H y hy
    simp only [phi, Equiv.coe_fn_mk]
    apply H
    intro h'
    apply hy
    have := (mem_pre e).1 h'
    simpa using this

/-- The transported state `ω ∘ e⁻¹`. -/
def mapState (ω : QLState Ξ d) : QLState Ξ' d where
  val S' := (ω.val (pre e S')).comp (pullStar e S').toLinearMap
  pos S' X := by
    have h := ω.pos (pre e S') (pull e S' X)
    have hm : pull e S' (Xᴴ * X) = (pull e S' X)ᴴ * pull e S' X := by
      simp only [pull]
      rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
    show 0 ≤ ω.val (pre e S') (pullStar e S' (Xᴴ * X))
    rw [pullStar_apply, hm]
    convert h
  unital S' := by
    show ω.val (pre e S') (pullStar e S' 1) = 1
    rw [map_one]
    exact ω.unital _
  compat S' T' h X := by
    show ω.val (pre e T') (pullStar e T' (embed h X)) = ω.val (pre e S') (pullStar e S' X)
    rw [pullStar_apply, pullStar_apply, pull_embed, ω.compat]

theorem mapState_val (ω : QLState Ξ d) (S' : Finset Ξ') (X : LocalAlg d S') :
    (mapState e ω).val S' X = ω.val (pre e S') (pull e S' X) := rfl

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- The transported representation `π ∘ e⁻¹`. -/
def mapRep (π : QLRep Ξ d ℋ) : QLRep Ξ' d ℋ where
  rep S' := (π.rep (pre e S')).comp (pullStar e S')
  compat S' T' h X := by
    show π.rep (pre e T') (pullStar e T' (embed h X)) = π.rep (pre e S') (pullStar e S' X)
    rw [pullStar_apply, pullStar_apply, pull_embed, π.compat]

theorem mapRep_rep (π : QLRep Ξ d ℋ) (S' : Finset Ξ') (X : LocalAlg d S') :
    (mapRep e π).rep S' X = π.rep (pre e S') (pull e S' X) := rfl

end Transport

section Transport2

variable {Ξ Ξ' : Type*} (e : Ξ ≃ Ξ') {d : ℕ}

theorem subset_pre_pre (S : Finset Ξ) : S ⊆ pre e (pre e.symm S) := by
  intro x hx
  rw [mem_pre, mem_pre]
  simpa using hx

theorem pre_pre_subset (S : Finset Ξ) : pre e (pre e.symm S) ⊆ S := by
  intro x hx
  rw [mem_pre, mem_pre] at hx
  simpa using hx

theorem pull_pull (S : Finset Ξ) (X : LocalAlg d S) :
    pull e (pre e.symm S) (pull e.symm S X) = embed (subset_pre_pre e S) X := by
  ext σ τ
  simp only [pull, Matrix.submatrix_apply, embed]
  have hc : (∀ y : pre e (pre e.symm S), y.1 ∉ S → σ y = τ y) := by
    intro y hy
    exact absurd (pre_pre_subset e S y.2) hy
  rw [if_pos hc, mul_one]
  congr 1
  · funext x
    simp only [phi, Equiv.coe_fn_mk]
    congr 1
    exact Subtype.ext (by simp)
  · funext x
    simp only [phi, Equiv.coe_fn_mk]
    congr 1
    exact Subtype.ext (by simp)

theorem mapState_mapState (η : QLState Ξ d) (S : Finset Ξ) (X : LocalAlg d S) :
    (mapState e.symm (mapState e η)).val S X = η.val S X := by
  rw [mapState_val, mapState_val, pull_pull, η.compat]

/-- Unpulling: every element of `A_{e⁻¹ S'}` is a pulled element. -/
theorem pull_surj (S' : Finset Ξ') (Y : LocalAlg d (pre e S')) :
    pull e S' (Y.submatrix (phi e S').symm (phi e S').symm) = Y := by
  ext σ τ
  simp [pull]

theorem mapState_isPure (ω : QLState Ξ d) (hω : ω.IsPure) : (mapState e ω).IsPure := by
  intro ω₁ ω₂ t ht0 ht1 hdec S' X'
  -- transport the components back
  have hback : ∀ S X, ω.val S X = (t : ℂ) * (mapState e.symm ω₁).val S X +
      ((1 - t : ℝ) : ℂ) * (mapState e.symm ω₂).val S X := by
    intro S X
    rw [mapState_val, mapState_val, ← hdec, ← mapState_mapState e ω S X]
    rfl
  have hpure := hω (mapState e.symm ω₁) (mapState e.symm ω₂) t ht0 ht1 hback
  constructor
  · have h1 := (hpure (pre e S') (pull e S' X')).1
    rw [mapState_val] at h1
    have h2 : (mapState e.symm.symm (mapState e.symm ω₁)).val S' X' = ω₁.val S' X' :=
      mapState_mapState e.symm ω₁ S' X'
    rw [← h2]
    exact h1
  · have h1 := (hpure (pre e S') (pull e S' X')).2
    rw [mapState_val] at h1
    have h2 : (mapState e.symm.symm (mapState e.symm ω₂)).val S' X' = ω₂.val S' X' :=
      mapState_mapState e.symm ω₂ S' X'
    rw [← h2]
    exact h1

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

theorem rep_eq_mapRep (π : QLRep Ξ d ℋ) (S : Finset Ξ) (Y : LocalAlg d S) :
    π.rep S Y = (mapRep e π).rep (S.map e.toEmbedding)
      ((embed (S := S) (T := pre e (S.map e.toEmbedding)) (fun x hx => by
        rw [mem_pre]; exact Finset.mem_map_of_mem _ hx) Y).submatrix
        (phi e _).symm (phi e _).symm) := by
  rw [mapRep_rep, pull_surj, π.compat]

theorem mapState_isGNS (ω : QLState Ξ d) (π : QLRep Ξ d ℋ) (Ω : ℋ) (h : IsGNS ω π Ω) :
    IsGNS (mapState e ω) (mapRep e π) Ω := by
  refine ⟨fun S' X => ?_, ?_⟩
  · rw [mapState_val, mapRep_rep]
    exact h.1 _ _
  · refine h.2.mono ?_
    rintro v ⟨S, Y, rfl⟩
    exact ⟨_, _, by rw [← rep_eq_mapRep]⟩

theorem localImage_mapRep (π : QLRep Ξ d ℋ) (X' : Set Ξ') :
    localImage (mapRep e π) X' = localImage π (e ⁻¹' X') := by
  ext T
  constructor
  · rintro ⟨S', hS', Y, rfl⟩
    refine ⟨pre e S', ?_, pull e S' Y, rfl⟩
    intro x hx
    exact hS' ((mem_pre e).1 hx)
  · rintro ⟨S, hS, Y, rfl⟩
    refine ⟨S.map e.toEmbedding, ?_, _, rep_eq_mapRep e π S Y⟩
    intro y hy
    rw [Finset.coe_map, Set.mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hS hx

theorem haag_mapRep (π : QLRep Ξ d ℋ) (X : Set Ξ) :
    HaagDualityRegion (mapRep e π) (e '' X) ↔ HaagDualityRegion π X := by
  unfold HaagDualityRegion regionVN
  rw [localImage_mapRep, localImage_mapRep, Set.preimage_compl, Set.preimage_image_eq _ e.injective]

theorem densityMatrix_mapState (ω : QLState Ξ d) (S' : Finset Ξ') :
    densityMatrix (mapState e ω) S' =
      (densityMatrix ω (pre e S')).submatrix (phi e S').symm (phi e S').symm := by
  ext σ τ
  simp only [densityMatrix, Matrix.submatrix_apply]
  rw [mapState_val]
  congr 1
  unfold pull
  rw [Matrix.submatrix_single_equiv]

end Transport2

section Chain1D

variable {d : ℕ}

theorem sum_eigenvalues_eq_roots {k : Type*} {fk : Fintype k} {ik : DecidableEq k}
    {C : Matrix k k ℂ} (hC : C.IsHermitian) (f : ℝ → ℝ) :
    ∑ i, f (hC.eigenvalues i) = ((C.charpoly.roots.map RCLike.re).map f).sum := by
  rw [hC.roots_charpoly_eq_eigenvalues]
  simp only [Multiset.map_map, Function.comp_def, RCLike.ofReal_re]
  rfl

theorem matrixEntropy_submatrix {m n : Type*} {fm : Fintype m} {fn : Fintype n}
    {im : DecidableEq m} {inn : DecidableEq n} (A : Matrix n n ℂ) (e : m ≃ n) :
    @matrixEntropy m fm im (A.submatrix e e) = @matrixEntropy n fn inn A := by
  unfold matrixEntropy
  by_cases hA : A.IsHermitian
  · have hB : (A.submatrix e e).IsHermitian := hA.submatrix e
    rw [dif_pos hB, dif_pos hA, sum_eigenvalues_eq_roots hB, sum_eigenvalues_eq_roots hA]
    have := Matrix.charpoly_reindex e.symm A
    simp only [Matrix.reindex_apply, Equiv.symm_symm] at this
    rw [this]
  · have hB : ¬ (A.submatrix e e).IsHermitian := by rwa [Matrix.isHermitian_submatrix_equiv]
    rw [dif_neg hB, dif_neg hA]

/-- The chain `ℤ ⊂ ℝ¹`. -/
def ι (n : ℤ) : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (n : ℝ)

theorem ι_injective : Function.Injective ι := by
  intro a b h
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h
  simpa [ι] using this

/-- The lattice `Λ = ℤ ⊂ ℝ¹`. -/
def Λ : Set (EuclideanSpace ℝ (Fin 1)) := Set.range ι

/-- The identification `ℤ ≃ Λ`. -/
def eΛ : ℤ ≃ Λ := Equiv.ofInjective ι ι_injective

/-- The centre `x₀ = 1/2` of the balls `D_m = (−m, m]`. -/
def x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)

theorem dist_x₀ (x : Λ) : dist (x : EuclideanSpace ℝ (Fin 1)) x₀ = |((eΛ.symm x : ℤ) : ℝ) - 1 / 2| := by
  have hx : (x : EuclideanSpace ℝ (Fin 1)) = ι (eΛ.symm x) := by
    have := congrArg Subtype.val (eΛ.apply_symm_apply x)
    rw [← this]
    rfl
  rw [hx, ι, x₀, EuclideanSpace.dist_single_same, Real.dist_eq]

theorem ball_iff (n : ℤ) (r : ℝ) : |(n : ℝ) - 1 / 2| ≤ r ↔ (-⌊r + 1 / 2⌋ < n ∧ n ≤ ⌊r + 1 / 2⌋) := by
  rw [abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, Int.le_floor.mpr (by linarith)⟩
    have : (1 - n : ℤ) ≤ ⌊r + 1 / 2⌋ := Int.le_floor.mpr (by push_cast; linarith)
    omega
  · rintro ⟨h1, h2⟩
    have h3 := Int.le_floor.mp h2
    have h4 : (1 - n : ℤ) ≤ ⌊r + 1 / 2⌋ := by omega
    have h5 := Int.le_floor.mp h4
    push_cast at h5
    constructor <;> linarith

theorem image_eΛ_iff (Z : Set ℤ) (x : Λ) : x ∈ eΛ '' Z ↔ eΛ.symm x ∈ Z := by
  constructor
  · rintro ⟨n, hn, rfl⟩
    simpa using hn
  · intro h
    exact ⟨eΛ.symm x, h, by simp⟩

theorem set_eq_image (P : ℤ → Prop) : {x : Λ | P (eΛ.symm x)} = eΛ '' {n | P n} := by
  ext x
  rw [image_eΛ_iff]
  rfl

theorem ballRegion_eq (r : ℝ) :
    ballRegion Λ x₀ r = eΛ '' ↑(Finset.Ioc (-⌊r + 1 / 2⌋) ⌊r + 1 / 2⌋) := by
  ext x
  rw [image_eΛ_iff]
  simp only [ballRegion, Set.mem_ofPred_eq, dist_x₀, ball_iff, Finset.coe_Ioc, Set.mem_Ioc]

theorem hfin (r : ℝ) : (ballRegion Λ x₀ r).Finite := by
  rw [ballRegion_eq]
  exact (Finset.finite_toSet _).image _

/-- The half-chain `(−∞, 0]` inside `Λ`. -/
def Aℓ : Set Λ := eΛ '' Set.Iic 0

theorem localEntropy_mapState {Ξ Ξ' : Type*} (e : Ξ ≃ Ξ') (ω : QLState Ξ d) (S' : Finset Ξ') :
    localEntropy (mapState e ω) S' = localEntropy ω (pre e S') := by
  unfold localEntropy
  rw [densityMatrix_mapState]
  exact matrixEntropy_submatrix _ _

theorem regionEntropy_image (ω : QLState ℤ d) (F : Finset ℤ) :
    regionEntropy (mapState eΛ ω) (eΛ '' ↑F) = localEntropy ω F := by
  have hf : (eΛ '' (↑F : Set ℤ)).Finite := (Finset.finite_toSet _).image _
  unfold regionEntropy
  rw [dif_pos hf]
  have hpre : pre eΛ hf.toFinset = F := by
    ext n
    rw [mem_pre, Set.Finite.mem_toFinset, image_eΛ_iff]
    simp
  rw [localEntropy_mapState, hpre]

theorem cmiBall_eq (ω : QLState ℤ d) (r R : ℝ) (hr : 0 ≤ r) (hrR : r ≤ R) :
    cmiBall (mapState eΛ ω) Aℓ x₀ r R = cmiChain ω ⌊r + 1 / 2⌋₊ ⌊R + 1 / 2⌋₊ := by
  have hm : ((⌊r + 1 / 2⌋₊ : ℕ) : ℤ) = ⌊r + 1 / 2⌋ := Int.natCast_floor_eq_floor (by linarith)
  have hM : ((⌊R + 1 / 2⌋₊ : ℕ) : ℤ) = ⌊R + 1 / 2⌋ := Int.natCast_floor_eq_floor (by linarith)
  have hmM : ⌊r + 1 / 2⌋ ≤ ⌊R + 1 / 2⌋ := Int.floor_le_floor (by linarith)
  have hm0 : 0 ≤ ⌊r + 1 / 2⌋ := Int.floor_nonneg.mpr (by linarith)
  set m := ⌊r + 1 / 2⌋ with hm_def
  set M := ⌊R + 1 / 2⌋ with hM_def
  have hAc : (Aℓ)ᶜ = eΛ '' (Set.Iic 0)ᶜ := by
    rw [Aℓ, Set.image_compl_eq eΛ.bijective]
  have r1 : ballRegion Λ x₀ r ∪ shellRegion Aℓ x₀ r R = eΛ '' ↑(Finset.Ioc (-m) m ∪ Finset.Ioc (-M) (-m)) := by
    ext x
    rw [image_eΛ_iff]
    simp only [ballRegion, shellRegion, Set.mem_union, Set.mem_ofPred_eq, dist_x₀, Aℓ, image_eΛ_iff,
      Set.mem_Iic, Finset.coe_union, Finset.coe_Ioc, Set.mem_Ioc, ← not_le, ball_iff]
    rw [← hm_def, ← hM_def]
    omega
  have r2 : ballRegion Λ x₀ r ∪ shellRegion Aℓᶜ x₀ r R = eΛ '' ↑(Finset.Ioc (-m) m ∪ Finset.Ioc m M) := by
    ext x
    rw [image_eΛ_iff]
    simp only [ballRegion, shellRegion, Set.mem_union, Set.mem_ofPred_eq, dist_x₀, hAc, image_eΛ_iff,
      Set.mem_compl_iff, Set.mem_Iic, Finset.coe_union, Finset.coe_Ioc, Set.mem_Ioc, ← not_le, ball_iff]
    rw [← hm_def, ← hM_def]
    omega
  have r3 : shellRegion Aℓ x₀ r R = eΛ '' ↑(Finset.Ioc (-M) (-m)) := by
    ext x
    rw [image_eΛ_iff]
    simp only [shellRegion, Set.mem_ofPred_eq, dist_x₀, Aℓ, image_eΛ_iff, Set.mem_Iic, Finset.coe_Ioc,
      Set.mem_Ioc, ← not_le, ball_iff]
    rw [← hm_def, ← hM_def]
    omega
  have r4 : shellRegion Aℓᶜ x₀ r R = eΛ '' ↑(Finset.Ioc m M) := by
    ext x
    rw [image_eΛ_iff]
    simp only [shellRegion, Set.mem_ofPred_eq, dist_x₀, hAc, image_eΛ_iff, Set.mem_compl_iff, Set.mem_Iic,
      Finset.coe_Ioc, Set.mem_Ioc, ← not_le, ball_iff]
    rw [← hm_def, ← hM_def]
    omega
  unfold cmiBall
  rw [r1, r2, r3, r4, regionEntropy_image, regionEntropy_image, regionEntropy_image,
    regionEntropy_image]
  unfold cmiChain
  rw [hm, hM]

end Chain1D

section Limits

open Filter Topology

variable {d : ℕ}

theorem cmiBall_tendsto (ω : QLState ℤ d) (hpure : ω.IsPure) (hti : IsTranslationInvariant ω)
    (s : ℝ) (hs : ∀ m : ℕ, Tendsto (fun n : ℕ => chainEntropy ω (n + m) - chainEntropy ω (n - m))
      atTop (𝓝 (2 * m * s)))
    (r : ℝ) (hr : 0 < r) :
    Tendsto (fun R => cmiBall (mapState eΛ ω) Aℓ x₀ r R) atTop
      (𝓝 (2 * (2 * ((⌊r + 1 / 2⌋₊ : ℕ) : ℝ) * s))) := by
  set m := ⌊r + 1 / 2⌋₊ with hm_def
  have hM : Tendsto (fun R : ℝ => ⌊R + 1 / 2⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have h1 : Tendsto (fun R : ℝ => 2 * (chainEntropy ω (⌊R + 1 / 2⌋₊ + m) -
      chainEntropy ω (⌊R + 1 / 2⌋₊ - m))) atTop (𝓝 (2 * (2 * (m : ℝ) * s))) :=
    ((hs m).comp hM).const_mul 2
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop r] with R hR
  rw [cmiBall_eq ω r R hr.le hR]
  have hmM : m ≤ ⌊R + 1 / 2⌋₊ := Nat.floor_le_floor (by linarith)
  rw [(eq_19 ω hpure hti m _ hmM).2]

theorem cond3_iff (ω : QLState ℤ d) (hpure : ω.IsPure) (hti : IsTranslationInvariant ω) :
    (∀ r : ℝ, 0 < r → Tendsto (fun R => cmiBall (mapState eΛ ω) Aℓ x₀ r R) atTop (𝓝 0)) ↔
      ZeroEntropyDensity ω := by
  obtain ⟨s, hs1, hs2⟩ := eq_20 ω hti
  constructor
  · intro h
    have h1 := cmiBall_tendsto ω hpure hti s hs2 1 one_pos
    have h2 := h 1 one_pos
    have hm1 : ⌊(1 : ℝ) + 1 / 2⌋₊ = 1 := by
      rw [Nat.floor_eq_iff (by norm_num)]
      norm_num
    rw [hm1] at h1
    have h3 : 2 * (2 * ((1 : ℕ) : ℝ) * s) = 0 := tendsto_nhds_unique h1 h2
    have hs0 : s = 0 := by push_cast at h3; linarith
    unfold ZeroEntropyDensity
    rw [← hs0]
    exact hs1
  · intro h r hr
    have hs0 : s = 0 := tendsto_nhds_unique hs1 h
    have h1 := cmiBall_tendsto ω hpure hti s hs2 r hr
    rw [hs0] at h1
    simpa using h1

end Limits

section SmallD

open Filter Topology

theorem no_state_d0 (ω : QLState ℤ 0) : False := by
  have h1 := ω.unital {0}
  have h0 : (1 : LocalAlg 0 ({0} : Finset ℤ)) = 0 := by
    ext σ τ
    exact (σ ⟨0, Finset.mem_singleton_self 0⟩).elim0
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

theorem matrixEntropy_unique {n : Type} [Fintype n] [DecidableEq n] [Unique n]
    (M : Matrix n n ℂ) (hM : M default default = 1) : matrixEntropy M = 0 := by
  unfold matrixEntropy
  split_ifs with h
  · rw [Fintype.sum_unique]
    have htr := h.trace_eq_sum_eigenvalues
    rw [Fintype.sum_unique, Matrix.trace, Fintype.sum_unique] at htr
    simp only [Matrix.diag] at htr
    rw [hM] at htr
    have hev : h.eigenvalues default = 1 := by
      have := congrArg Complex.re htr
      simpa using this.symm
    rw [hev, Real.negMulLog_one]
  · rfl

theorem zeroEntropy_d1 (ω : QLState ℤ 1) : ZeroEntropyDensity ω := by
  have h0 : ∀ n : ℕ, chainEntropy ω n = 0 := by
    intro n
    unfold chainEntropy localEntropy
    refine (matrixEntropy_submatrix (densityMatrix ω (Finset.Ico (0 : ℤ) n)) (Equiv.refl _)).symm.trans
      (matrixEntropy_unique _ ?_)
    simp only [Matrix.submatrix_apply, Equiv.coe_refl, id]
    unfold densityMatrix
    convert ω.unital (Finset.Ico (0 : ℤ) n) using 2
    ext a b
    have ha : a = default := Subsingleton.elim _ _
    have hb : b = default := Subsingleton.elim _ _
    subst ha hb
    simp
  unfold ZeroEntropyDensity
  simp only [h0, zero_div]
  exact tendsto_const_nhds

theorem haag_d1 {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (ω : QLState ℤ 1) (π : QLRep ℤ 1 ℋ) (Ω : ℋ) (hGNS : IsGNS ω π Ω) (X : Set ℤ) :
    HaagDualityRegion π X := by
  have hrep : ∀ (S : Finset ℤ) (Y : LocalAlg 1 S), π.rep S Y = (Y default default) • 1 := by
    intro S Y
    letI inst : Fintype (↥S → Fin 1) := @Pi.instFintype ↥S (fun _ => Fin 1)
      (fun a b => @Subtype.instDecidableEq ℤ (· ∈ S) (fun a b => Classical.propDecidable (a = b)) a b)
      (Finset.Subtype.fintype S) (fun _ => Fin.fintype 1)
    have hc := (π.rep S).commutes' (Y default default)
    refine Eq.trans ?_ (hc.trans (Algebra.algebraMap_eq_smul_one _))
    show (π.rep S) Y = (π.rep S) _
    congr 1
    ext a b
    have ha : a = default := Subsingleton.elim _ _
    have hb : b = default := Subsingleton.elim _ _
    subst ha hb
    rw [Matrix.algebraMap_matrix_apply, if_pos rfl]
    rfl
  have hspan : ∀ v : ℋ, ∃ c : ℂ, v = c • Ω := by
    intro v
    have hsub : {v : ℋ | ∃ (S : Finset ℤ) (Y : LocalAlg 1 S), v = π.rep S Y Ω} ⊆
        ((ℂ ∙ Ω : Submodule ℂ ℋ) : Set ℋ) := by
      rintro _ ⟨S, Y, rfl⟩
      rw [hrep]
      exact Submodule.mem_span_singleton.mpr ⟨Y default default, by simp⟩
    have hclosed : IsClosed ((ℂ ∙ Ω : Submodule ℂ ℋ) : Set ℋ) :=
      Submodule.closed_of_finiteDimensional _
    have hv : v ∈ closure {v : ℋ | ∃ (S : Finset ℤ) (Y : LocalAlg 1 S), v = π.rep S Y Ω} := by
      rw [hGNS.2.closure_eq]
      trivial
    have hv' := closure_minimal hsub hclosed hv
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv'
    exact ⟨c, hc.symm⟩
  have hscalar : ∀ T : ℋ →L[ℂ] ℋ, ∃ a : ℂ, T = a • 1 := by
    intro T
    obtain ⟨a, ha⟩ := hspan (T Ω)
    refine ⟨a, ?_⟩
    ext v
    obtain ⟨c, rfl⟩ := hspan v
    simp only [map_smul, ha, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
      smul_smul, mul_comm]
  have huniv : ∀ s : Set (ℋ →L[ℂ] ℋ),
      ((HollandsSanders.CFTBound.commutantOf s : VonNeumannAlgebra ℋ) : Set (ℋ →L[ℂ] ℋ)) =
        Set.univ := by
    intro s
    ext T
    simp only [Set.mem_univ, iff_true]
    show T ∈ (StarSubalgebra.centralizer ℂ s : Set (ℋ →L[ℂ] ℋ))
    rw [StarSubalgebra.coe_centralizer, Set.mem_centralizer_iff]
    intro x _
    obtain ⟨a, rfl⟩ := hscalar T
    rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  unfold HaagDualityRegion regionVN gen
  rw [huniv, huniv]

end SmallD

end

end W63T22

open W63T22 Filter Topology in
/-- Theorem 2.2 (p. 8): for a translation-invariant pure state `ω` on `A_ℤ` with GNS triple
`(ℋ, π, Ω)`, half-chain Haag duality `M_{(−∞,0]} = M_{(0,∞)}′` holds if and only if the entropy
density `s = lim_n S_n / n` is zero. -/
theorem solution {d : ℕ} (ω : QLState ℤ d) (hpure : ω.IsPure) (hti : IsTranslationInvariant ω)
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (π : QLRep ℤ d ℋ) (Ω : ℋ) (hGNS : IsGNS ω π Ω) :
    HaagDualityRegion π (Set.Iic (0 : ℤ)) ↔ ZeroEntropyDensity ω := by
  rcases (show d = 0 ∨ d = 1 ∨ 2 ≤ d by omega) with hd | hd | hd
  · subst hd
    exact (no_state_d0 ω).elim
  · subst hd
    exact ⟨fun _ => zeroEntropy_d1 ω, fun _ => haag_d1 ω π Ω hGNS _⟩
  · have h21 := theorem_2_1 (k := 1) le_rfl hd Λ x₀ hfin Aℓ (mapState eΛ ω)
      (mapState_isPure eΛ ω hpure) (mapRep eΛ π) Ω (mapState_isGNS eΛ ω π Ω hGNS)
    rw [← haag_mapRep eΛ π (Set.Iic 0)]
    exact (h21.out 0 2).trans (cond3_iff ω hpure hti)
