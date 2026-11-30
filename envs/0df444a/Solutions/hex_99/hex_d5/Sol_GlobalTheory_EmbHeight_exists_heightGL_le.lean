-- Prove2me | solution 1 for GlobalTheory.EmbHeight.exists_heightGL_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:51:25.741731+00:00
-- url     : https://prove2.me/submissions/51459a62-7621-45a4-87c1-56ae559e7167

import Mathlib
import Definitions.hex_6d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VsizeNonneg
import Definitions.hex_02.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAdelicHeightOrthogonalEmbeddingLePow
import Theorems.hex_25.hex_8a.Thm_GlobalTheory_EmbHeight_htOf_le
import Theorems.hex_dc.hex_02.Thm_GlobalTheory_EmbHeight_exists_normInf_le
import Theorems.hex_20.hex_f6.Thm_GlobalTheory_EmbHeight_normFin_le
import Theorems.hex_66.hex_dd.Thm_GlobalTheory_EmbHeight_eventually_normFin_le
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_5f.hex_75.Thm_GlobalTheory_AdelicU_finite_mulSupport_htFin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.EmbHeight
open scoped NNReal TensorProduct
open NumberField IsDedekindDomain GlobalTheory.AdelicU Formalism.UG
variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
private lemma matrix_map_eq_of_eq {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') {p q : Type} [Fintype p]
    [Fintype q] (J : Matrix q p R) (P : Matrix p q R) (K : Matrix q q R) (X : Matrix q q R) (x : Matrix p p R)
    (h : X = J * x * P + K) : X.map φ = J.map φ * x.map φ * P.map φ + K.map φ := by
  rw [h, Matrix.map_add _ (map_add φ), Matrix.map_mul, Matrix.map_mul]
end GlobalTheory.EmbHeight
end
end

set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.EmbHeight
open scoped NNReal TensorProduct
open NumberField IsDedekindDomain GlobalTheory.AdelicU Formalism.UG
variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.EmbHeight
theorem _root_.solution (J : Matrix n m (AF F ⊗[F] E)) (P : Matrix m n (AF F ⊗[F] E))
    (K : Matrix n n (AF F ⊗[F] E)) :
    ∃ C : ℝ≥0, ∀ (X : GL n (AF F ⊗[F] E)) (x : GL m (AF F ⊗[F] E)),
      (X : Matrix n n (AF F ⊗[F] E)) = J * (x : Matrix m m (AF F ⊗[F] E)) * P + K →
      ((X⁻¹ : GL n (AF F ⊗[F] E)) : Matrix n n (AF F ⊗[F] E)) =
        J * ((x⁻¹ : GL m (AF F ⊗[F] E)) : Matrix m m (AF F ⊗[F] E)) * P + K →
      heightGL F X ≤ C * heightGL F x := by
  classical
  have hinf : ∀ w : InfinitePlace F, ∃ c : ℝ≥0, 1 ≤ c ∧ ∀ (x : Matrix m m (w.Completion ⊗[F] E)) (h : ℝ≥0),
      1 ≤ h → normInf F w x ≤ h →
        normInf F w (J.map (compInf F E w) * x * P.map (compInf F E w) + K.map (compInf F E w)) ≤ c * h :=
    fun w => GlobalTheory.EmbHeight.exists_normInf_le F w _ _ _
  choose c hc1 hc using hinf
  let M : HeightOneSpectrum (𝓞 F) → ℝ≥0 := fun v =>
    max 1 (max (normFin F v (J.map (compFin F E v)) * normFin F v (P.map (compFin F E v)))
      (normFin F v (K.map (compFin F E v))))
  have hM1 : ∀ v, 1 ≤ M v := fun v => le_max_left _ _
  have hMfin : (Function.mulSupport M).Finite := by
    have h3 := (GlobalTheory.EmbHeight.eventually_normFin_le F J).and
      ((GlobalTheory.EmbHeight.eventually_normFin_le F P).and (GlobalTheory.EmbHeight.eventually_normFin_le F K))
    refine (Filter.eventually_cofinite.1 h3).subset ?_
    intro v hv hv3
    exact hv (max_eq_left (max_le (mul_le_one' hv3.1 hv3.2.1) hv3.2.2))
  refine ⟨(∏ w, c w) * ∏ᶠ v, M v, fun X x hX hXi => ?_⟩
  have key_inf : ∀ w, htInf F w (Formalism.UG.bc (compInf F E w) X) ≤ c w * htInf F w (Formalism.UG.bc (compInf F E w) x) :=
    fun w => GlobalTheory.EmbHeight.htOf_le (hc1 w) (hc w) _ _ (matrix_map_eq_of_eq _ _ _ _ _ _ hX) (matrix_map_eq_of_eq _ _ _ _ _ _ hXi)
  have key_fin : ∀ v, htFin F v (Formalism.UG.bc (compFin F E v) X) ≤ M v * htFin F v (Formalism.UG.bc (compFin F E v) x) :=
    fun v => GlobalTheory.EmbHeight.htOf_le (hM1 v) (fun y h h1 hy => GlobalTheory.EmbHeight.normFin_le F v _ _ _ y h h1 hy) _ _
      (matrix_map_eq_of_eq _ _ _ _ _ _ hX) (matrix_map_eq_of_eq _ _ _ _ _ _ hXi)
  have hfinX := finite_mulSupport_htFin F X
  have hfinx := finite_mulSupport_htFin F x
  have hI : ∏ w, htInf F w (Formalism.UG.bc (compInf F E w) X) ≤
      (∏ w, c w) * ∏ w, htInf F w (Formalism.UG.bc (compInf F E w) x) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod' fun w _ => key_inf w
  have hF : ∏ᶠ v, htFin F v (Formalism.UG.bc (compFin F E v) X) ≤
      (∏ᶠ v, M v) * ∏ᶠ v, htFin F v (Formalism.UG.bc (compFin F E v) x) := by
    rw [← finprod_mul_distrib hMfin hfinx]
    exact finprod_le_finprod' hfinX ((hMfin.union hfinx).subset (Function.mulSupport_mul _ _)) fun v => key_fin v
  unfold heightGL
  calc _ ≤ ((∏ w, c w) * ∏ w, htInf F w (Formalism.UG.bc (compInf F E w) x)) *
        ((∏ᶠ v, M v) * ∏ᶠ v, htFin F v (Formalism.UG.bc (compFin F E v) x)) := mul_le_mul' hI hF
    _ = _ := by ring
end GlobalTheory.EmbHeight
