-- Prove2me | solution 1 for SheetDecomposition.periods_li
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:19:35.326789+00:00
-- url     : https://prove2.me/submissions/9ee5d153-34dd-4597-bf53-7897d0bbc9d0

import Definitions.hex_73.hex_89.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsFundSet
import Definitions.hex_a3.hex_45.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ContinuousHermitianMatrixFamily
import Definitions.hex_fa.hex_58.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsometryPreservesHermitianAndAction
import Definitions.hex_53.hex_50.Def_Development_WeilBound_CoreStatements_VolumeEquality_LocInjA
import Theorems.hex_8b.hex_92.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_HmCont_gram_det_ne_zero
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open SheetDecomposition
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
namespace SheetDecomposition
theorem _root_.solution (R : RiemLat E g Λ) {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ Λ) :
    LinearIndependent ℝ fun i => R.P (b i) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha
  let Wz : Matrix ι ι ℤ := Matrix.of fun i j => R.form (b i) (b j)
  let Wr : Matrix ι ι ℝ := Wz.map (Int.castRingHom ℝ)
  have hWz : Wz.det ≠ 0 := HmCont.gram_det_ne_zero b R.form R.unimod.1
  have hWr : Wr.det ≠ 0 := by
    have : Wr.det = ((Wz.det : ℤ) : ℝ) := by
      have := (Int.castRingHom ℝ).map_det Wz
      simpa [Wr, RingHom.mapMatrix_apply] using this.symm
    rw [this]
    exact_mod_cast hWz
  have h0 : a ᵥ* Wr = 0 := by
    funext j
    have h := congrArg (fun z => (z ⬝ᵥ R.Hm *ᵥ star (R.P (b j))).im) ha
    simp only [sum_dotProduct, smul_dotProduct, Complex.im_sum, Complex.smul_im, R.im, zero_dotProduct,
      Complex.zero_im, smul_eq_mul] at h
    simpa [Wr, Wz, vecMul, dotProduct] using h
  exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hWr h0)
end SheetDecomposition
