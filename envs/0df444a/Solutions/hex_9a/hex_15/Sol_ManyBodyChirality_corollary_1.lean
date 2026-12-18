-- Prove2me | solution 1 for ManyBodyChirality.corollary_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:08:00.251721+00:00
-- url     : https://prove2.me/submissions/4bd0be12-725d-44fe-bda8-b60634ba73b9

import Mathlib
import Definitions.hex_5f.hex_eb.Def_ManyBodyChirality_LocalCircuit
import Definitions.hex_9a.hex_bf.Def_ManyBodyChirality_Purification

open Matrix

open ManyBodyChirality

namespace Cor1Aux

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Entrywise complex conjugation of square matrices as a continuous `ℝ`-star-algebra map. -/
noncomputable def conjStarAlgHom : Matrix n n ℂ →⋆ₐ[ℝ] Matrix n n ℂ :=
  { (Complex.conjAe.mapMatrix (m := n)).toAlgHom with
    map_star' := fun M => by
      ext i j
      simp [Matrix.star_apply, AlgEquiv.mapMatrix_apply] }

theorem conjStarAlgHom_apply (M : Matrix n n ℂ) : conjStarAlgHom M = conjM M := by
  ext i j
  simp [conjStarAlgHom, conjM, AlgEquiv.mapMatrix_apply]

theorem conjM_isSelfAdjoint_iff (ρ : Matrix n n ℂ) : IsSelfAdjoint (conjM ρ) ↔ IsSelfAdjoint ρ := by
  constructor
  · intro h
    show star ρ = ρ
    ext i j
    have := congrFun (congrFun h i) j
    simp only [conjM, Matrix.star_apply, Matrix.map_apply, star_star] at this
    simp only [Matrix.star_apply]
    rw [this, star_star]
  · intro h
    show star (conjM ρ) = conjM ρ
    rw [← conjStarAlgHom_apply, ← map_star, h]

theorem cfc_sqrt_conjM (ρ : Matrix n n ℂ) :
    cfc Real.sqrt (conjM ρ) = conjM (cfc Real.sqrt ρ) := by
  by_cases h : IsSelfAdjoint ρ
  · have h' : IsSelfAdjoint (conjM ρ) := (conjM_isSelfAdjoint_iff ρ).mpr h
    have hc : Continuous (conjStarAlgHom : Matrix n n ℂ → Matrix n n ℂ) := by
      have : (conjStarAlgHom : Matrix n n ℂ → Matrix n n ℂ) = fun M => M.map star := by
        funext M; rw [conjStarAlgHom_apply]; rfl
      rw [this]
      exact continuous_id.matrix_map continuous_star
    have := StarAlgHom.map_cfc (conjStarAlgHom (n := n)) Real.sqrt ρ (hφ := hc) (ha := h)
      (hφa := by rw [conjStarAlgHom_apply]; exact h')
    rw [conjStarAlgHom_apply, conjStarAlgHom_apply] at this
    exact this.symm
  · have h' : ¬ IsSelfAdjoint (conjM ρ) := fun h2 => h ((conjM_isSelfAdjoint_iff ρ).mp h2)
    rw [cfc_apply_of_not_predicate ρ h, cfc_apply_of_not_predicate _ h']
    ext i j
    simp [conjM]

theorem conjM_sqrt_apply (ρ : Matrix n n ℂ) (a b : n) :
    conjM (cfc Real.sqrt ρ) a b = cfc Real.sqrt ρ b a := by
  have hH : (cfc Real.sqrt ρ)ᴴ = cfc Real.sqrt ρ := (cfc_predicate Real.sqrt ρ : IsSelfAdjoint _)
  conv_rhs => rw [← hH]
  simp [conjM, Matrix.conjTranspose_apply]

end Cor1Aux

theorem solution (d : ℕ) [NeZero d] (hchiral : LOChiral d (rho d 1)) :
    ¬ LOEquiv d (rho d 1) (fun m => conjM (rho d 1 m)) ∧
    ∃ r s : ℕ, ∀ m : ℕ, ∃ U : Matrix (Vert m × Bool → ZMod d) (Vert m × Bool → ZMod d) ℂ,
      IsCircuit (fun x y : Vert m × Bool => hdist x.1 y.1) r s U ∧
      U *ᵥ canonPurif (rho d 1 m) = canonPurif (conjM (rho d 1 m)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨r, s, D, h⟩
    obtain ⟨m₀, hm₀⟩ := hchiral r s D
    obtain ⟨m, hm, U₁, U₂, hU₁, _, h1, _⟩ := h m₀
    exact hm₀ m hm U₁ hU₁ h1
  · refine ⟨1, 0, fun m => ?_⟩
    -- the layer swap `(v, b) ↦ (v, !b)`, a single layer of two-site gates on `{(v,0), (v,1)}`
    let blk : Vert m × Bool → Vert m × Bool := fun x => (x.1, false)
    let sw : Vert m × Bool → Vert m × Bool := fun x => (x.1, !x.2)
    have hsw : ∀ x, blk (sw x) = blk x := fun x => rfl
    have hswsw : ∀ x, sw (sw x) = x := fun x => by simp [sw]
    let T : ∀ b : Vert m × Bool, ({v // blk v = b} → ZMod d) → ({v // blk v = b} → ZMod d) :=
      fun b z w => z ⟨sw w.1, (hsw w.1).trans w.2⟩
    have hTT : ∀ b z, T b (T b z) = z := fun b z => by
      funext w
      simp only [T]
      congr 1
      exact Subtype.ext (hswsw w.1)
    let u : ∀ b : Vert m × Bool, Matrix ({v // blk v = b} → ZMod d) ({v // blk v = b} → ZMod d) ℂ :=
      fun b => Matrix.of fun x y => if x = T b y then 1 else 0
    let U : Matrix (Vert m × Bool → ZMod d) (Vert m × Bool → ZMod d) ℂ :=
      Matrix.of fun x y => ∏ b, u b (fun v => x v.1) (fun v => y v.1)
    have hU : ∀ x y, U x y = if y = x ∘ sw then 1 else 0 := by
      intro x y
      simp only [U, u, Matrix.of_apply]
      rw [Fintype.prod_boole]
      congr 1
      apply propext
      constructor
      · intro h
        funext v
        have := congrFun (h (blk (sw v))) ⟨sw v, rfl⟩
        simp only [T, Function.comp] at this ⊢
        rw [this]
        congr 1
        exact (hswsw v).symm
      · intro h b
        funext w
        simp only [T]
        rw [h]
        show x w = x (sw (sw w))
        rw [hswsw]
    refine ⟨U, ⟨fun _ => U, fun _ => ⟨blk, ?_, u, ?_, rfl⟩, ?_⟩, ?_⟩
    · intro v w hvw
      have : v.1 = w.1 := by
        have h1 := congrArg Prod.fst hvw
        simpa [blk] using h1
      show hdist v.1 w.1 ≤ 0
      rw [this]
      simp [hdist]
    · intro b
      rw [Matrix.mem_unitaryGroup_iff]
      ext x y
      simp only [Matrix.mul_apply, Matrix.star_apply, u, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (T b x)]
      · simp only [hTT]
        by_cases hxy : x = y
        · simp [hxy]
        · have hyx : ¬ y = x := fun h => hxy h.symm
          simp [hxy, hyx]
      · intro z _ hz
        have : ¬ x = T b z := fun h => hz (by rw [h, hTT])
        simp [this]
      · simp
    · simp
    · funext x
      simp only [Matrix.mulVec, dotProduct, hU, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      simp only [canonPurif, Function.comp]
      rw [Cor1Aux.cfc_sqrt_conjM, Cor1Aux.conjM_sqrt_apply]
      rfl
