-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QLScale.diag_mem_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:21:13.882506+00:00
-- url     : https://prove2.me/submissions/ef01a3df-16c3-402d-ab92-cc3dafb137d6

import Mathlib
import Definitions.hex_55.hex_e3.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InstBorelGL
import Definitions.hex_35.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CartanDecompositionGeneralLinearStatement
import Definitions.hex_e6.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemIntegralGLIffIntegralUnitDetStatement
import Definitions.hex_7a.hex_86.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MatrixAdditiveHaarNormalizedStatement
import Definitions.hex_4a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MatrixHaarRightTranslate
import Theorems.hex_a0.hex_e9.Thm_GlobalTheory_CompanionTheory_QLScale_single_mem_stab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.QL
open scoped ComplexConjugate ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QLScale
open scoped ENNReal
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {O : Subring F} {ϖ : F} {nrm : AbsoluteValue F ℝ} {q : ℕ}
variable [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.QLScale
theorem _root_.solution (hLF : LF O ϖ nrm q) {n m : ℕ} [BorelSpace (Matrix (Fin n) (Fin m) F)]
    {dx : Measure (Matrix (Fin n) (Fin m) F)}
    (hinv : dx.IsAddLeftInvariant) (h1 : dx (intMat O n m) = 1) (e : Fin m → ℤ) :
    dg (fun i => (Units.mk0 ϖ hLF.ne) ^ e i) ∈ stab nrm dx := by
  show (fun i => (Units.mk0 ϖ hLF.ne) ^ e i) ∈ (stab nrm dx).comap dg
  rw [← Finset.univ_prod_mulSingle (fun i => (Units.mk0 ϖ hLF.ne) ^ e i)]
  refine Subgroup.prod_mem _ fun j _ => ?_
  have h2 : (Pi.mulSingle j ((Units.mk0 ϖ hLF.ne : Fˣ) ^ e j) : Fin m → Fˣ) =
      (Pi.mulSingle j (Units.mk0 ϖ hLF.ne : Fˣ) : Fin m → Fˣ) ^ e j :=
    map_zpow (MonoidHom.mulSingle (fun _ : Fin m => Fˣ) j) (Units.mk0 ϖ hLF.ne) (e j)
  rw [h2]
  exact Subgroup.zpow_mem _ (Subgroup.mem_comap.2 (single_mem_stab hLF hinv h1 j)) _
end GlobalTheory.CompanionTheory.QLScale
