-- Prove2me | solution 1 for EmbSelfTest.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:16:28.061188+00:00
-- url     : https://prove2.me/submissions/c55c4195-2a51-4ae4-a581-b757e64b51a2

import Mathlib
import Definitions.hex_f9.hex_8e.Def_EmbSelfTest_POVMAlg

open EmbSelfTest

universe u

namespace P2M_b4dbbc97

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma comm_of_inv (K : Submodule ℂ H) [K.HasOrthogonalProjection] (y : H →L[ℂ] H)
    (hy : ∀ w ∈ K, y w ∈ K) (hys : ∀ w ∈ K, (star y) w ∈ K) :
    y * K.starProjection = K.starProjection * y := by
  have hPsa : star K.starProjection = K.starProjection := isSelfAdjoint_starProjection K
  have h1 : K.starProjection * y * K.starProjection = y * K.starProjection := by
    ext w
    simp only [mul_apply_eq_comp]
    exact (Submodule.starProjection_eq_self_iff).mpr (hy _ (K.starProjection_apply_mem w))
  have h2 : K.starProjection * star y * K.starProjection = star y * K.starProjection := by
    ext w
    simp only [mul_apply_eq_comp]
    exact (Submodule.starProjection_eq_self_iff).mpr (hys _ (K.starProjection_apply_mem w))
  have h3 : K.starProjection * y * K.starProjection = K.starProjection * y := by
    have := congrArg star h2
    simpa [star_mul, hPsa, mul_assoc] using this
  rw [← h1, h3]

lemma unitary_of_proj (P : H →L[ℂ] H) (hP : IsStarProjection P) :
    (1 - (2 : ℂ) • P) ∈ unitary (H →L[ℂ] H) := by
  have hsa : star P = P := hP.isSelfAdjoint
  have hid : P * P = P := hP.isIdempotentElem
  have hs : star (1 - (2 : ℂ) • P) = 1 - (2 : ℂ) • P := by
    rw [star_sub, star_one, star_smul, hsa]
    simp
  have hsq : (1 - (2 : ℂ) • P) * (1 - (2 : ℂ) • P) = 1 := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, smul_mul_smul_comm, hid]
    module
  rw [Unitary.mem_iff, hs]
  exact ⟨hsq, hsq⟩

lemma dense_side {A₁ A₂ C : Type*} [CStarAlgebra A₁] [CStarAlgebra A₂] [CStarAlgebra C]
    (ι₁ : A₁ →⋆ₐ[ℂ] C) (ι₂ : A₂ →⋆ₐ[ℂ] C)
    (hcomm : ∀ a b, ι₁ a * ι₂ b = ι₂ b * ι₁ a)
    (π : C →⋆ₐ[ℂ] (H →L[ℂ] H))
    (huniq : ∀ π' : C →⋆ₐ[ℂ] (H →L[ℂ] H), π'.comp ι₁ = π.comp ι₁ → π'.comp ι₂ = π.comp ι₂ →
      π' = π)
    (v : H) (hcyc : Dense (Set.range fun c => π c v))
    (S₁ : Set (H →L[ℂ] H)) (hS₁sa : ∀ a ∈ S₁, IsSelfAdjoint a)
    (hS₁ : cstar S₁ = (π.comp ι₁).range)
    (h₁₂ : ∀ a ∈ S₁, ∃ b ∈ (π.comp ι₂).range, a v = b v) :
    Dense {w : H | ∃ x ∈ (π.comp ι₂).range, w = x v} := by
  set M₁ := (π.comp ι₁).range with hM₁
  set M₂ := (π.comp ι₂).range with hM₂
  have hMcomm : ∀ a ∈ M₁, ∀ x ∈ M₂, a * x = x * a := by
    rintro _ ⟨a, rfl⟩ _ ⟨x, rfl⟩
    show π (ι₁ a) * π (ι₂ x) = π (ι₂ x) * π (ι₁ a)
    rw [← map_mul, ← map_mul, hcomm]
  have hS₁M₁ : ∀ a ∈ S₁, a ∈ M₁ := by
    intro a ha
    rw [← hS₁]
    exact StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ S₁ ha)
  let W : Submodule ℂ H :=
    { carrier := {w | ∃ x ∈ M₂, w = x v}
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, M₂.add_mem hx hy, by simp⟩
      zero_mem' := ⟨0, M₂.zero_mem, by simp⟩
      smul_mem' := by
        rintro c _ ⟨x, hx, rfl⟩
        exact ⟨c • x, M₂.smul_mem hx c, by simp⟩ }
  have hWset : (W : Set H) = {w | ∃ x ∈ M₂, w = x v} := rfl
  let K : Submodule ℂ H := W.topologicalClosure
  have hKset : (K : Set H) = closure (W : Set H) := Submodule.topologicalClosure_coe W
  have hinv : ∀ y : H →L[ℂ] H, (∀ w ∈ W, y w ∈ W) → ∀ w ∈ K, y w ∈ K := by
    intro y hy w hw
    have hw' : w ∈ closure (W : Set H) := by rw [← hKset]; exact hw
    have : y w ∈ closure (W : Set H) := map_mem_closure y.continuous hw' (fun z hz => hy z hz)
    rw [← hKset] at this
    exact this
  have hinvM₂ : ∀ y ∈ M₂, ∀ w ∈ W, y w ∈ W := by
    rintro y hy _ ⟨x, hx, rfl⟩
    exact ⟨y * x, M₂.mul_mem hy hx, rfl⟩
  have hinvS₁ : ∀ a ∈ S₁, ∀ w ∈ W, a w ∈ W := by
    rintro a ha _ ⟨x, hx, rfl⟩
    obtain ⟨b, hb, hab⟩ := h₁₂ a ha
    refine ⟨x * b, M₂.mul_mem hx hb, ?_⟩
    show a (x v) = x (b v)
    rw [← hab, ← mul_apply_eq_comp, hMcomm a (hS₁M₁ a ha) x hx,
      mul_apply_eq_comp]
  have hvW : v ∈ W := ⟨1, M₂.one_mem, rfl⟩
  have hvK : v ∈ K := W.le_topologicalClosure hvW
  set P := K.starProjection with hP
  have hPsa : star P = P := isSelfAdjoint_starProjection K
  have hPM₂ : ∀ y ∈ M₂, y * P = P * y := fun y hy =>
    comm_of_inv K y (hinv y (hinvM₂ y hy)) (hinv (star y) (hinvM₂ (star y) (star_mem hy)))
  have hPS₁ : ∀ a ∈ S₁, a * P = P * a := by
    intro a ha
    refine comm_of_inv K a (hinv a (hinvS₁ a ha)) ?_
    rw [(hS₁sa a ha).star_eq]
    exact hinv a (hinvS₁ a ha)
  have hle : cstar S₁ ≤ StarSubalgebra.centralizer ℂ {P} := by
    apply StarSubalgebra.topologicalClosure_minimal
    · apply StarAlgebra.adjoin_le
      intro a ha
      rw [SetLike.mem_coe, StarSubalgebra.mem_centralizer_iff]
      intro g hg
      rw [Set.mem_singleton_iff] at hg
      subst hg
      rw [hPsa]
      exact ⟨(hPS₁ a ha).symm, (hPS₁ a ha).symm⟩
    · rw [StarSubalgebra.coe_centralizer]
      exact Set.isClosed_centralizer _
  have hPM₁ : ∀ a ∈ M₁, a * P = P * a := by
    intro a ha
    rw [← hS₁] at ha
    have := hle ha
    rw [StarSubalgebra.mem_centralizer_iff] at this
    exact (this P (Set.mem_singleton P)).1.symm
  let U : unitary (H →L[ℂ] H) := ⟨1 - (2 : ℂ) • P, unitary_of_proj P isStarProjection_starProjection⟩
  have hUval : (U : H →L[ℂ] H) = 1 - (2 : ℂ) • P := rfl
  have hUcomm : ∀ y : H →L[ℂ] H, y * P = P * y → (U : H →L[ℂ] H) * y = y * U := by
    intro y hy
    rw [hUval, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hy]
  let π' : C →⋆ₐ[ℂ] (H →L[ℂ] H) :=
    (Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) U).toStarAlgHom.comp π
  have hπ'apply : ∀ c, π' c = (U : H →L[ℂ] H) * π c * star (U : H →L[ℂ] H) := fun c => rfl
  have hfix : ∀ y : H →L[ℂ] H, y * P = P * y →
      (U : H →L[ℂ] H) * y * star (U : H →L[ℂ] H) = y := by
    intro y hy
    rw [hUcomm y hy, mul_assoc, Unitary.mul_star_self_of_mem U.2, mul_one]
  have h1 : π'.comp ι₁ = π.comp ι₁ := by
    refine StarAlgHom.ext (fun a => ?_)
    show π' (ι₁ a) = π (ι₁ a)
    rw [hπ'apply]
    exact hfix _ (hPM₁ _ ⟨a, rfl⟩)
  have h2 : π'.comp ι₂ = π.comp ι₂ := by
    refine StarAlgHom.ext (fun a => ?_)
    show π' (ι₂ a) = π (ι₂ a)
    rw [hπ'apply]
    exact hfix _ (hPM₂ _ ⟨a, rfl⟩)
  have hπeq := huniq π' h1 h2
  have hπP : ∀ c, π c * P = P * π c := by
    intro c
    have hc : (U : H →L[ℂ] H) * π c * star (U : H →L[ℂ] H) = π c := by
      rw [← hπ'apply, hπeq]
    have hUc : (U : H →L[ℂ] H) * π c = π c * U := by
      calc (U : H →L[ℂ] H) * π c
          = (U : H →L[ℂ] H) * π c * (star (U : H →L[ℂ] H) * U) := by
            rw [Unitary.star_mul_self_of_mem U.2, mul_one]
        _ = ((U : H →L[ℂ] H) * π c * star (U : H →L[ℂ] H)) * U := by
            simp only [mul_assoc]
        _ = π c * U := by rw [hc]
    rw [hUval, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm] at hUc
    have h2' : (2 : ℂ) • (P * π c) = (2 : ℂ) • (π c * P) := by
      have := congrArg (fun z => π c - z) hUc
      simpa using this
    exact (smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0) h2').symm
  have hrange : Set.range (fun c => π c v) ⊆ (K : Set H) := by
    rintro _ ⟨c, rfl⟩
    have hPv : P v = v := (Submodule.starProjection_eq_self_iff).mpr hvK
    show π c v ∈ K
    rw [← hPv, ← mul_apply_eq_comp, hπP c, mul_apply_eq_comp]
    exact K.starProjection_apply_mem _
  have hKuniv : (K : Set H) = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← hcyc.closure_eq]
    exact closure_minimal hrange (Submodule.isClosed_topologicalClosure W)
  rw [← hWset, dense_iff_closure_eq, ← hKset, hKuniv]

lemma sep_side {A₁ A₂ C : Type*} [CStarAlgebra A₁] [CStarAlgebra A₂] [CStarAlgebra C]
    (ι₁ : A₁ →⋆ₐ[ℂ] C) (ι₂ : A₂ →⋆ₐ[ℂ] C)
    (hcomm : ∀ a b, ι₁ a * ι₂ b = ι₂ b * ι₁ a)
    (π : C →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H)
    (hdense : Dense {w : H | ∃ x ∈ (π.comp ι₂).range, w = x v}) :
    ∀ x ∈ (π.comp ι₁).range, x v = 0 → x = 0 := by
  rintro _ ⟨a, rfl⟩ hx
  have hzero : Set.EqOn (⇑((π.comp ι₁) a)) (⇑(0 : H →L[ℂ] H))
      {w : H | ∃ x ∈ (π.comp ι₂).range, w = x v} := by
    rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
    show π (ι₁ a) (π (ι₂ b) v) = 0
    rw [← mul_apply_eq_comp, ← map_mul, hcomm, map_mul,
      mul_apply_eq_comp]
    have hx' : π (ι₁ a) v = 0 := hx
    rw [hx', map_zero]
  have := Continuous.ext_on hdense ((π.comp ι₁) a).continuous
    (0 : H →L[ℂ] H).continuous hzero
  exact ContinuousLinearMap.coe_injective (DFunLike.coe_injective this)

end P2M_b4dbbc97

theorem solution {A₁ A₂ C : Type u} [CStarAlgebra A₁] [CStarAlgebra A₂] [CStarAlgebra C]
    (ι₁ : A₁ →⋆ₐ[ℂ] C) (ι₂ : A₂ →⋆ₐ[ℂ] C) (hC : IsMaxTensor ι₁ ι₂)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : C →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H) (hcyc : Dense (Set.range fun c => π c v))
    (S₁ S₂ : Set (H →L[ℂ] H)) (hS₁sa : ∀ a ∈ S₁, IsSelfAdjoint a)
    (hS₂sa : ∀ a ∈ S₂, IsSelfAdjoint a)
    (hS₁ : cstar S₁ = (π.comp ι₁).range) (hS₂ : cstar S₂ = (π.comp ι₂).range)
    (h₁₂ : ∀ a ∈ S₁, ∃ b ∈ (π.comp ι₂).range, a v = b v)
    (h₂₁ : ∀ a ∈ S₂, ∃ b ∈ (π.comp ι₁).range, a v = b v) :
    Dense {w : H | ∃ x ∈ (π.comp ι₁).range, w = x v} ∧
    Dense {w : H | ∃ x ∈ (π.comp ι₂).range, w = x v} ∧
    (∀ x ∈ (π.comp ι₁).range, x v = 0 → x = 0) ∧
    (∀ x ∈ (π.comp ι₂).range, x v = 0 → x = 0) := by
  have hcomm : ∀ a b, ι₁ a * ι₂ b = ι₂ b * ι₁ a := hC.1
  have hcomm' : ∀ a b, ι₂ a * ι₁ b = ι₁ b * ι₂ a := fun a b => (hC.1 b a).symm
  have hπcomm : ∀ a b, (π.comp ι₁) a * (π.comp ι₂) b = (π.comp ι₂) b * (π.comp ι₁) a := by
    intro a b
    show π (ι₁ a) * π (ι₂ b) = π (ι₂ b) * π (ι₁ a)
    rw [← map_mul, ← map_mul, hcomm]
  obtain ⟨π₀, hπ₀, huniq₀⟩ := hC.2 (H →L[ℂ] H) (π.comp ι₁) (π.comp ι₂) hπcomm
  have huniq : ∀ π' : C →⋆ₐ[ℂ] (H →L[ℂ] H), π'.comp ι₁ = π.comp ι₁ →
      π'.comp ι₂ = π.comp ι₂ → π' = π := by
    intro π' h1 h2
    rw [huniq₀ π' ⟨h1, h2⟩, huniq₀ π ⟨rfl, rfl⟩]
  have huniq' : ∀ π' : C →⋆ₐ[ℂ] (H →L[ℂ] H), π'.comp ι₂ = π.comp ι₂ →
      π'.comp ι₁ = π.comp ι₁ → π' = π := fun π' h2 h1 => huniq π' h1 h2
  have hd₂ := P2M_b4dbbc97.dense_side ι₁ ι₂ hcomm π huniq v hcyc S₁ hS₁sa hS₁ h₁₂
  have hd₁ := P2M_b4dbbc97.dense_side ι₂ ι₁ hcomm' π huniq' v hcyc S₂ hS₂sa hS₂ h₂₁
  exact ⟨hd₁, hd₂, P2M_b4dbbc97.sep_side ι₁ ι₂ hcomm π v hd₂,
    P2M_b4dbbc97.sep_side ι₂ ι₁ hcomm' π v hd₁⟩
