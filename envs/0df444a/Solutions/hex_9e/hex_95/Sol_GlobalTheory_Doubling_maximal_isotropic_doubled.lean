-- Prove2me | solution 1 for GlobalTheory.Doubling.maximal_isotropic_doubled
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:04:58.557894+00:00
-- url     : https://prove2.me/submissions/25812aa8-39bb-4b64-b767-e1587dd17a5f

import Mathlib
import Definitions.hex_b0.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaximalIsotropicDoubled
import Theorems.hex_5f.hex_b0.Thm_GlobalTheory_Doubling_mem_orth
import Theorems.hex_af.hex_96.Thm_GlobalTheory_Doubling_finrank_orth
import Theorems.hex_6f.hex_b8.Thm_GlobalTheory_Doubling_finrank_map_fst
import Theorems.hex_c8.hex_85.Thm_GlobalTheory_Doubling_finrank_map_snd
import Theorems.hex_34.hex_a8.Thm_GlobalTheory_Doubling_isometry_matrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.Doubling
variable {E : Type} [Field E] {r : ℕ}
namespace GlobalTheory.Doubling
theorem _root_.solution (E : Type) [Field E] (c : E ≃+* E) (r : ℕ)
    (J : Matrix (Fin r) (Fin r) E) (hc : ∀ x, c (c x) = x) (hJ : J.det ≠ 0)
    (_hJh : J.transpose.map c = J) (Y : Submodule E ((Fin r → E) × (Fin r → E)))
    (hY : Module.finrank E Y = r)
    (hiso : ∀ y ∈ Y, ∀ y' ∈ Y, (fun i => c (y.1 i)) ⬝ᵥ J.mulVec y'.1 =
      (fun i => c (y.2 i)) ⬝ᵥ J.mulVec y'.2) :
    (Module.finrank E (Y.comap (LinearMap.inl E _ _)) =
        Module.finrank E (Y.comap (LinearMap.inr E _ _))) ∧
      Y.map (LinearMap.fst E _ _) = ⨅ x ∈ Y.comap (LinearMap.inl E _ _),
        LinearMap.ker ((Matrix.toLin' (Matrix.of fun (_ : Unit) j => ∑ i, c (x i) * J i j))) ∧
      (Y.comap (LinearMap.inl E _ _) = ⊥ ↔ ∃ g : GL (Fin r) E,
        ((g : Matrix (Fin r) (Fin r) E).map c).transpose * J * (g : Matrix (Fin r) (Fin r) E) = J ∧
          ∀ y, y ∈ Y ↔ y.2 = (g : Matrix (Fin r) (Fin r) E).mulVec y.1) := by
  classical
  set A := Y.comap (LinearMap.inl E (Fin r → E) (Fin r → E)) with hA
  set B := Y.comap (LinearMap.inr E (Fin r → E) (Fin r → E)) with hB
  have memA : ∀ a, a ∈ A ↔ ((a, 0) : (Fin r → E) × (Fin r → E)) ∈ Y := fun a => by
    rw [hA, Submodule.mem_comap, LinearMap.inl_apply]
  have memB : ∀ b, b ∈ B ↔ (((0 : Fin r → E), b) : (Fin r → E) × (Fin r → E)) ∈ Y := fun b => by
    rw [hB, Submodule.mem_comap, LinearMap.inr_apply]
  have hfst := finrank_map_fst Y
  have hsnd := finrank_map_snd Y
  rw [← hB, hY] at hfst
  rw [← hA, hY] at hsnd
  have hoA := finrank_orth c hc J hJ A
  have hoB := finrank_orth c hc J hJ B
  have le1 : Y.map (LinearMap.fst E (Fin r → E) (Fin r → E)) ≤ ⨅ x ∈ A,
      LinearMap.ker (Matrix.toLin' (Matrix.of fun (_ : Unit) j => ∑ i, c (x i) * J i j)) := by
    rintro v ⟨y, hy, rfl⟩
    rw [mem_orth]
    intro a ha
    have := hiso _ ((memA a).1 ha) y hy
    simpa using this
  have le2 : Y.map (LinearMap.snd E (Fin r → E) (Fin r → E)) ≤ ⨅ x ∈ B,
      LinearMap.ker (Matrix.toLin' (Matrix.of fun (_ : Unit) j => ∑ i, c (x i) * J i j)) := by
    rintro v ⟨y, hy, rfl⟩
    rw [mem_orth]
    intro b hb
    have := hiso _ ((memB b).1 hb) y hy
    simpa using this.symm
  have d1 := Submodule.finrank_mono le1
  have d2 := Submodule.finrank_mono le2
  have hAB : Module.finrank E A = Module.finrank E B := by omega
  refine ⟨hAB, Submodule.eq_of_le_of_finrank_eq le1 (by omega), ?_⟩
  constructor
  · intro hA0
    have hA0' : Module.finrank E A = 0 := by rw [hA0]; exact finrank_bot E (Fin r → E)
    have hB0 : B = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have hP1 : Y.map (LinearMap.fst E (Fin r → E) (Fin r → E)) = ⊤ :=
      Submodule.eq_of_le_of_finrank_eq le_top (by rw [finrank_top, Module.finrank_fin_fun]; omega)
    let f : Y →ₗ[E] (Fin r → E) := (LinearMap.fst E (Fin r → E) (Fin r → E)).comp Y.subtype
    have hf : ∀ y : Y, f y = (y : (Fin r → E) × (Fin r → E)).1 := fun y => rfl
    have finj : Function.Injective f := by
      intro y y' hyy
      rw [hf, hf] at hyy
      have hd : (y : (Fin r → E) × (Fin r → E)) - y' ∈ Y := Y.sub_mem y.2 y'.2
      have h2 : ((y : (Fin r → E) × (Fin r → E)) - y').2 ∈ B := by
        rw [memB]
        convert hd using 1
        exact Prod.ext (by simp [hyy]) rfl
      rw [hB0, Submodule.mem_bot, Prod.snd_sub, sub_eq_zero] at h2
      exact Subtype.ext (Prod.ext hyy h2)
    have fsurj : Function.Surjective f := by
      intro v
      have hv : v ∈ Y.map (LinearMap.fst E (Fin r → E) (Fin r → E)) := hP1 ▸ Submodule.mem_top
      obtain ⟨y, hy, rfl⟩ := hv
      exact ⟨⟨y, hy⟩, rfl⟩
    let e := LinearEquiv.ofBijective f ⟨finj, fsurj⟩
    let T : (Fin r → E) →ₗ[E] (Fin r → E) :=
      (LinearMap.snd E (Fin r → E) (Fin r → E)).comp (Y.subtype.comp e.symm.toLinearMap)
    have hT : ∀ v, T v = ((e.symm v : Y) : (Fin r → E) × (Fin r → E)).2 := fun v => rfl
    have he1 : ∀ v, ((e.symm v : Y) : (Fin r → E) × (Fin r → E)).1 = v := fun v => by
      rw [← hf]
      exact e.apply_symm_apply v
    have hgraph : ∀ y : (Fin r → E) × (Fin r → E), y ∈ Y ↔ y.2 = T y.1 := by
      intro y
      constructor
      · intro hy
        have hyy : (⟨y, hy⟩ : Y) = e.symm y.1 := finj (by rw [hf, hf, he1])
        rw [hT, ← hyy]
      · intro h
        have hy : y = ((e.symm y.1 : Y) : (Fin r → E) × (Fin r → E)) :=
          Prod.ext (he1 _).symm (h.trans (hT _))
        rw [hy]
        exact (e.symm y.1).2
    set M := LinearMap.toMatrix' T with hMdef
    have hM : ∀ v, M.mulVec v = T v := fun v => LinearMap.toMatrix'_mulVec T v
    have hdet : M.det ≠ 0 := by
      intro h0
      obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      apply hv
      have hv0 : (v, (0 : Fin r → E)) ∈ Y := by
        rw [hgraph, ← hM, hMv]
      have hvA : v ∈ A := (memA v).2 hv0
      rw [hA0, Submodule.mem_bot] at hvA
      exact hvA
    refine ⟨Matrix.nonsingInvUnit M (isUnit_iff_ne_zero.mpr hdet), ?_, ?_⟩
    · show (M.map c).transpose * J * M = J
      apply isometry_matrix
      intro x x'
      have hx := (hgraph (x, T x)).2 rfl
      have hx' := (hgraph (x', T x')).2 rfl
      have := hiso _ hx _ hx'
      rw [hM, hM]
      exact this
    · intro y
      show y ∈ Y ↔ y.2 = M.mulVec y.1
      rw [hM]
      exact hgraph y
  · rintro ⟨g, -, hg⟩
    rw [eq_bot_iff]
    intro a ha
    rw [memA, hg] at ha
    have hinv : ((g⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).mulVec
        ((g : Matrix (Fin r) (Fin r) E).mulVec a) = a := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    rw [← ha, Matrix.mulVec_zero] at hinv
    rw [Submodule.mem_bot, ← hinv]
end GlobalTheory.Doubling
