-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QLScale.single_mem_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:03:22.448026+00:00
-- url     : https://prove2.me/submissions/d26a6989-d71c-41c0-89d4-830c2b056646

import Mathlib
import Definitions.hex_55.hex_e3.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InstBorelGL
import Definitions.hex_35.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CartanDecompositionGeneralLinearStatement
import Definitions.hex_e6.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemIntegralGLIffIntegralUnitDetStatement
import Definitions.hex_7a.hex_86.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MatrixAdditiveHaarNormalizedStatement
import Definitions.hex_4a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MatrixHaarRightTranslate
import Theorems.hex_af.hex_5d.Thm_GlobalTheory_CompanionTheory_QLScale_map_eq_smul
import Theorems.hex_31.hex_e5.Thm_GlobalTheory_CompanionTheory_QLScale_vol_colLat
import Theorems.hex_73.hex_32.Thm_GlobalTheory_CompanionTheory_QLScale_mem_stab
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk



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
    (hinv : dx.IsAddLeftInvariant) (h1 : dx (intMat O n m) = 1) (j : Fin m) :
    dg (Pi.mulSingle j (Units.mk0 ϖ hLF.ne)) ∈ stab nrm dx := by
  have hval : ((dg (Pi.mulSingle j (Units.mk0 ϖ hLF.ne)) : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) =
      Matrix.diagonal fun b => if b = j then ϖ else 1 := by
    change Matrix.diagonal (fun i => (((Pi.mulSingle j (Units.mk0 ϖ hLF.ne) : Fin m → Fˣ) i : Fˣ) : F)) = _
    congr 1
    funext b
    by_cases hb : b = j
    · rw [hb]
      simp
    · simp [hb]
  rw [mem_stab, map_eq_smul hLF hinv h1]
  have hpre : (rightMul n (dg (Pi.mulSingle j (Units.mk0 ϖ hLF.ne))) : Matrix (Fin n) (Fin m) F → _) ⁻¹'
      intMat O n m = colLat O ϖ n j := by
    ext x
    change x * ((dg (Pi.mulSingle j (Units.mk0 ϖ hLF.ne)) : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) ∈
      intMat O n m ↔ _
    rw [hval]
    show (∀ i b, (x * Matrix.diagonal fun b => if b = j then ϖ else 1) i b ∈ O) ↔ ∀ i b, x i b * (if b = j then ϖ else 1) ∈ O
    simp only [Matrix.mul_diagonal]
  rw [hpre, vol_colLat hLF hinv h1 j, scale, hval, Matrix.det_diagonal, Finset.prod_ite_eq',
    if_pos (Finset.mem_univ j), hLF.nrm_pi, inv_inv, ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]
end GlobalTheory.CompanionTheory.QLScale
