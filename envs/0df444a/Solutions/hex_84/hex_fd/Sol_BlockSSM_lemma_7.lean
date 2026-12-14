-- Prove2me | solution 1 for BlockSSM.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:22:53.6151+00:00
-- url     : https://prove2.me/submissions/d3d3b062-8199-4c59-8496-27c60fec0209

import Mathlib
import Definitions.hex_35.hex_9e.Def_BlockSSM_Tracker
import Definitions.hex_11.hex_0e.Def_BlockSSM_IrrepDegreesLE

open BlockSSM

namespace P2M_84fd55c4

/-- Schur-type bound: if a representation embeds (via jointly injective maps with invariant
kernels) into a family of spaces of dimension at most `b`, then all irreducible subrepresentations
have dimension at most `b`. -/
theorem irrepDegreesLE_of_proj {H X : Type*} [Group H] [AddCommGroup X] [Module ℂ X]
    (ρ : Representation ℂ H X) (b : ℕ∞) {ι : Type*} {Y : ι → Type*} [∀ i, AddCommGroup (Y i)]
    [∀ i, Module ℂ (Y i)] [∀ i, FiniteDimensional ℂ (Y i)]
    (q : ∀ i, X →ₗ[ℂ] Y i) (hq : ∀ x, (∀ i, q i x = 0) → x = 0)
    (hinv : ∀ i (h : H) x, q i x = 0 → q i (ρ h x) = 0)
    (hdim : ∀ i, (Module.finrank ℂ (Y i) : ℕ∞) ≤ b) : IrrepDegreesLE ρ b := by
  intro U hU
  have hne : ∃ v : U.toSubmodule, v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply (bot_ne_top : (⊥ : Subrepresentation U.toRepresentation) ≠ ⊤)
    apply Subrepresentation.toSubmodule_injective
    ext v
    simp [hcon v]
  obtain ⟨v, hv⟩ := hne
  have hvX : (v : X) ≠ 0 := by
    intro h0
    apply hv
    exact Subtype.ext h0
  obtain ⟨i, hi⟩ : ∃ i, q i v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hvX (hq _ hcon)
  let K : Subrepresentation U.toRepresentation :=
    { toSubmodule := LinearMap.ker ((q i).comp U.toSubmodule.subtype)
      apply_mem_toSubmodule := by
        intro g w hw
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype] at hw ⊢
        exact hinv i g w hw }
  rcases hU.eq_bot_or_eq_top K with hK | hK
  · have hker : LinearMap.ker ((q i).comp U.toSubmodule.subtype) = ⊥ := by
      have := congrArg Subrepresentation.toSubmodule hK
      exact this
    have hinj : Function.Injective ((q i).comp U.toSubmodule.subtype) :=
      LinearMap.ker_eq_bot.mp hker
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    exact le_trans (by exact_mod_cast hle) (hdim i)
  · exfalso
    have hvK : v ∈ K.toSubmodule := by
      rw [hK]
      trivial
    simp only [K, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype] at hvK
    exact hi hvK

/-- The block-diagonal linear map `x ↦ (A i x_i)_i`. -/
def blockLin {m : ℕ} {n : Fin m → ℕ} (A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) :
    State n →ₗ[ℂ] State n :=
  LinearMap.pi (fun i => (Matrix.mulVecLin (A i)).comp (LinearMap.proj i))

lemma blockLin_apply {m : ℕ} {n : Fin m → ℕ} (A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ)
    (x : State n) (i : Fin m) : blockLin A x i = (A i).mulVec (x i) := rfl

end P2M_84fd55c4

theorem solution {H : Type*} [Group H] [Finite H] {m : ℕ} (n : Fin m → ℕ) (b : ℕ∞)
    (hn : ∀ i, (n i : ℕ∞) ≤ b) (W : AffineSubspace ℂ (State n))
    (α : H →* Equiv.Perm W) (hα : Function.Injective α)
    (hext : ∀ h : H, ∃ (A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) (c : State n),
      ∀ x : W, ((α h x : W) : State n) = fun i => (A i).mulVec ((x : State n) i) + c i) :
    ∃ d : ℕ, d ≤ ∑ i, n i ∧ ∃ ρ : Representation ℂ H (Fin d → ℂ),
      Function.Injective ρ ∧ IrrepDegreesLE ρ b := by
  classical
  choose A c hAc using hext
  set V : Submodule ℂ (State n) := W.direction with hV
  let B : H → Module.End ℂ (State n) := fun h => P2M_84fd55c4.blockLin (A h)
  have key : ∀ h (x y : W), B h ((x : State n) - y) = (α h x : State n) - (α h y) := by
    intro h x y
    funext i
    simp only [B, P2M_84fd55c4.blockLin_apply, hAc, Pi.sub_apply, Matrix.mulVec_sub]
    abel
  have hspan : V = Submodule.span ℂ ((W : Set (State n)) -ᵥ (W : Set (State n))) := by
    rw [hV, AffineSubspace.direction_eq_vectorSpan, vectorSpan_def]
  have hgen : ∀ (P : Submodule ℂ (State n)), (∀ x y : W, ((x : State n) - y) ∈ P) → V ≤ P := by
    intro P hP
    rw [hspan, Submodule.span_le]
    rintro v ⟨x, hx, y, hy, rfl⟩
    exact hP ⟨x, hx⟩ ⟨y, hy⟩
  have hmaps : ∀ h, ∀ v ∈ V, B h v ∈ V := by
    intro h
    have : V ≤ V.comap (B h) := hgen _ (fun x y => by
      rw [Submodule.mem_comap, key]
      exact AffineSubspace.vsub_mem_direction (α h x).2 (α h y).2)
    exact fun v hv => this hv
  let ℓ : H →* Module.End ℂ V :=
    { toFun := fun h => (B h).restrict (hmaps h)
      map_one' := by
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        rw [LinearMap.coe_restrict_apply]
        have : V ≤ LinearMap.ker (B 1 - 1) := hgen _ (fun x y => by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, key]; simp)
        have := this v.2
        rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at this
        exact this
      map_mul' := by
        intro g h
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        rw [Module.End.mul_apply, LinearMap.coe_restrict_apply, LinearMap.coe_restrict_apply,
          LinearMap.coe_restrict_apply]
        have : V ≤ LinearMap.ker (B (g * h) - B g * B h) := hgen _ (fun x y => by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.mul_apply, key, key, key]
          simp [Equiv.Perm.mul_apply])
        have := this v.2
        rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at this
        exact this }
  have hℓ : ∀ h (v : V), ((ℓ h v : V) : State n) = B h v := fun h v => rfl
  have hfaith : ∀ g, ℓ g = 1 → g = 1 := by
    intro g hg
    have hB : ∀ v ∈ V, B g v = v := by
      intro v hv
      have := congrArg (fun f => ((f ⟨v, hv⟩ : V) : State n)) hg
      simpa [hℓ] using this
    have hdiff : ∀ x y : W, (α g x : State n) - α g y = (x : State n) - y := by
      intro x y
      rw [← key]
      exact hB _ (AffineSubspace.vsub_mem_direction x.2 y.2)
    apply hα
    rw [map_one]
    apply Equiv.ext
    intro x₀
    apply Subtype.ext
    set t : State n := (α g x₀ : State n) - x₀ with ht
    have htrans : ∀ y : W, (α g y : State n) = y + t := by
      intro y
      have := hdiff y x₀
      rw [ht]
      rw [sub_eq_sub_iff_sub_eq_sub] at this
      rw [← this]
      abel
    have hpow : ∀ k : ℕ, ∀ y : W, (α (g ^ k) y : State n) = y + (k : ℂ) • t := by
      intro k
      induction k with
      | zero => intro y; simp
      | succ k ih =>
        intro y
        rw [pow_succ', map_mul, Equiv.Perm.mul_apply, htrans, ih]
        push_cast
        rw [add_smul, one_smul]
        abel
    have hN := hpow (Nat.card H) x₀
    rw [pow_card_eq_one', map_one, Equiv.Perm.one_apply] at hN
    have ht0 : t = 0 := by
      have h1 : ((Nat.card H : ℕ) : ℂ) • t = 0 := by
        have h2 := congrArg (fun z => z - (x₀ : State n)) hN
        simpa using h2.symm
      rcases smul_eq_zero.mp h1 with h | h
      · exfalso
        exact (Nat.cast_ne_zero.mpr Nat.card_pos.ne') h
      · exact h
    rw [htrans, ht0, add_zero, Equiv.Perm.one_apply]
  let e : V ≃ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ) := (Module.finBasis ℂ V).equivFun
  let ρ : Representation ℂ H (Fin (Module.finrank ℂ V) → ℂ) :=
    (e.conjRingEquiv.toMonoidHom).comp ℓ
  have hρ : ∀ h y, ρ h y = e (ℓ h (e.symm y)) := fun h y => rfl
  refine ⟨Module.finrank ℂ V, ?_, ρ, ?_, ?_⟩
  · calc Module.finrank ℂ V ≤ Module.finrank ℂ (State n) := Submodule.finrank_le V
      _ = ∑ i, n i := by simp [Module.finrank_pi_fintype]
  · intro g g' hgg'
    have h1 : ℓ g = ℓ g' := e.conjRingEquiv.injective hgg'
    have h2 : ℓ (g⁻¹ * g') = 1 := by
      rw [map_mul, ← h1, ← map_mul, inv_mul_cancel, map_one]
    exact inv_mul_eq_one.mp (hfaith _ h2)
  · apply P2M_84fd55c4.irrepDegreesLE_of_proj ρ b (Y := fun i => Fin (n i) → ℂ)
      (fun i => (LinearMap.proj i).comp (V.subtype.comp e.symm.toLinearMap))
    · intro y hy
      have h1 : ((e.symm y : V) : State n) = 0 := funext hy
      have h2 : e.symm y = 0 := Subtype.ext h1
      simpa using h2
    · intro i h y hy
      simp only [LinearMap.comp_apply, LinearMap.proj_apply, Submodule.coe_subtype,
        LinearEquiv.coe_coe] at hy ⊢
      rw [hρ, LinearEquiv.symm_apply_apply, hℓ]
      simp only [B, P2M_84fd55c4.blockLin_apply, hy, Matrix.mulVec_zero]
    · intro i
      simpa using hn i
