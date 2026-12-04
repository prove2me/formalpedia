-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.exists_chIdx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:27:10.014637+00:00
-- url     : https://prove2.me/submissions/28903e59-6c2d-411c-9ca4-4f13b7a6bb4b

import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_52.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsNormalFormLattice
import Definitions.hex_42.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeNormalFormCoordinates
import Definitions.hex_91.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeightedBoxSumAtPrimeEqOfBoundedSchwartz
import Definitions.hex_e6.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnfoldingBoundedIntegral
import Definitions.hex_78.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentRadicalsActAffineUnfoldingSpaces
import Definitions.hex_e7.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnfoldingAffineSpaceMemIffIntrinsic
import Definitions.hex_38.hex_be.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ParahoricLeIntegralGl
import Definitions.hex_8b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormEqOfSplitFactor
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Definitions.hex_0a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleRepresentativesFiniteLevelCosetsStatement
import Definitions.hex_4d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeNormalFormModuloUnipotentSemidirectStatement
import Definitions.hex_aa.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasLatticeNormalFormOfBetweenStatement
import Definitions.hex_51.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowTypeMulOnLevelAtTwistPrimeStatement
import Definitions.hex_1e.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowTypeMulOnSymmetricLevelAtTypePrimeStatement
import Definitions.hex_46.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowTypeOneAddPrimeSmulEqOneStatement
import Definitions.hex_85.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepDatumBoundedAtTypePrimeStatement
import Definitions.hex_ed.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineEigenvalueEqOneOfBoxSumNeZeroStatement
import Definitions.hex_a9.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnfoldingCharArgMulLeftUnipotentStatement
import Definitions.hex_d7.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneDetEqOneStatement
import Definitions.hex_de.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelGroupModTypePrimeStatement
import Definitions.hex_53.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelGroupReductionStepZeroTypePrimeStatement
import Definitions.hex_db.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelCharacterStepZeroTypePrimeStatement
import Definitions.hex_0b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelStepZeroAtTwistPrimeFullStatement
import Definitions.hex_15.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProjConjLevelLeIntegralGLAtTypePrimeStatement
import Definitions.hex_3c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeNormalFormViaMatrixStatement
import Definitions.hex_09.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotMemVGsOfMemQE
import Theorems.hex_9e.hex_52.Thm_GlobalTheory_Mem_Col2_IdxEx_notMem_vGs_of_mem_QE
import Theorems.hex_9f.hex_33.Thm_GlobalTheory_Mem_Col2_IdxEx_exists_chIdx_of_cst
import Theorems.hex_55.hex_f0.Thm_GlobalTheory_Mem_Col2_degOneUnram_rowSG
import Theorems.hex_07.hex_fd.Thm_GlobalTheory_Mem_Col2_exists_locCst
import Theorems.hex_b9.hex_95.Thm_GlobalTheory_Mem_Col2_tameHeckeCharLocal_eq_inv_typeCharacter
import Theorems.hex_a0.hex_6d.Thm_GlobalTheory_T_latticeNormalForm_via_matrix


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV
namespace GlobalTheory.Mem.Col2
theorem _root_.solution {X : Fields} {Pr : Primes X} {R : Ranks} (hX : X.Ok) (hPr : Pr.Ok) (Ch : Chars X Pr R.m)
    (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (hsel : IsSel X sel) {S : Set ℕ} (hS : ∀ i, Pr.g i ∈ S)
    (mu : Tup X.F X.E X.K S) (G : ChGlob X R.m) (e : Fin R.m → X.Tau → ℚ) (he : ∀ j τ, ∃ z : ℤ, e j τ = z)
    (eta : Formalism.L2.Host.HChar X.E) (hT : Ch.Tied G.σ₀ e G.mu0 eta)
    (hW : Ch.WeilTied G.σ₀ G.xi0) (hxi : XiUnitAt (rowSG Pr sel mu) G.xi0)
    (M A B Dq : ℕ) (hM : R.m ≤ M) (hA : M ≤ A) (hB : M ≤ B) (hD : 2 * M ≤ Dq)
    (hsq : ∀ P : rowSG Pr sel mu, ∃ s : X.K, s ^ 2 = (qOf P.1 : X.K))
    (hroot : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → ∃ ζ : X.K, IsPrimitiveRoot ζ (qOf P.1 ^ Dq)) :
    ∃ (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))),
      cst.sharp = true ∧ cst.M = M ∧ cst.A = A ∧ cst.B = B ∧ (∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → cst.D P = Dq) ∧
      L.Ok Ch sel mu cst G (R.m - 2) ∧
      (∀ j (b : L.β j) (P : rowSG Pr sel mu), P.1 ∉ Pr.vGs → GlobalTheory.IndefiniteRowSideFullHecke.SandwichNormalForm.NF Pr j P.1 (L.h j b P)) ∧
      ∀ j (b : L.β j) (P : rowSG Pr sel mu), P.1 ∉ Pr.vGs →
        ∃ (nn : Fin (cOf R j) → ℤ) (z : Fin (R.N j) → X.E), (∀ i, -(j : ℤ) ≤ nn i ∧ nn i ≤ 0) ∧
          (fun l : Fin (R.N j + cOf R j) => if hl : l.1 < R.N j then z ⟨l.1, hl⟩ else 0) ∈ lamYat (Pr := Pr) (R := R) j P.1 ∧
          (lamYat (Pr := Pr) (R := R) j P.1).map ((L.h j b P).toLinearMap.restrictScalars (𝓞 X.E)) =
            (lamYat (Pr := Pr) (R := R) j P.1).map
              ((Matrix.toLin' (IdxEx.nfMat (R.N j) (cOf R j) (qOf P.1 : X.E) nn z)).restrictScalars (𝓞 X.E)) := by
  have h2 := R.two_le_m
  obtain ⟨cst, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := exists_locCst hX hPr Ch sel hsel mu G e he eta hT hW hxi
    M A B Dq (by omega) hA hB hD (by omega) hsq hroot
  obtain ⟨L, b1, b2⟩ := IdxEx.exists_chIdx_of_cst (degOneUnram_rowSG hX hPr hsel mu)
    (fun P hP => IdxEx.notMem_vGs_of_mem_QE hX hPr hsel hS mu hP) a1 a3 (a4 ▸ hM) hxi a2 a7 a8 (tameHeckeCharLocal_eq_inv_typeCharacter hT) a9 a10 a11 a12
  exact ⟨cst, L, a3, a4, a5, a6, a13, b1, b2, fun j b P hP => GlobalTheory.T.latticeNormalForm_via_matrix X Pr R j P.1 hP _ (b2 j b P hP)⟩
end GlobalTheory.Mem.Col2
