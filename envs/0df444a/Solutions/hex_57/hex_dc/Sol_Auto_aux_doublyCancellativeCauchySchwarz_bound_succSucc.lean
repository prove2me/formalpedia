-- Prove2me | solution 1 for Auto.aux_doublyCancellativeCauchySchwarz_bound_succSucc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:09:39.196305+00:00
-- url     : https://prove2.me/submissions/4f9ad222-af19-4054-826a-fd68e5c9080f

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_49.hex_78.Thm_Auto_aux_finite_weightedCauchySchwarz_indexed
public import Theorems.hex_f5.hex_ea.Thm_Auto_aux_normalizedFunctionTuples_swap_lastTwo
public import Theorems.hex_c5.hex_ca.Thm_Auto_aux_memLp_singlyCancellativeCSRawA
public import Theorems.hex_09.hex_23.Thm_Auto_aux_singlyCancellativeA2_eq_liftPrism
public import Theorems.hex_09.hex_ff.Thm_Auto_aux_doublyCancellativeLift_eq_singlyCancellativeLift
public import Theorems.hex_0b.hex_9e.Thm_Auto_aux_bddAbove_doublyCancellativeLift_prismForms
public import Theorems.hex_eb.hex_4b.Thm_Auto_aux_memLp_doublyCancellativeCSRawB
public import Theorems.hex_10.hex_db.Thm_Auto_aux_doublyCancellativeCSRawB2_eq_liftPrism
public import Theorems.hex_ba.hex_c2.Thm_Auto_aux_integrable_doublyCancellativeCSRawPairing
public import Theorems.hex_e3.hex_fa.Thm_Auto_aux_doublyCancellativeCS_prismForm_eq_rawPairing

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    (k J : ℕ) (hJ : 1 ≤ J) (rho : Fin J → KKernel (k + 1))
    (phi : Fin J → ℝ → ℝ) (hrho : ∀ j, MemW0 (rho j))
    (hphi : ∀ j, MemW0 (phi j))
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ)
    (hF : F ∈ normalizedFunctionTuples (k + 1 + 1)) :
    |prismBrascampLiebForm (k + 1 + 1) (k + 1) (by omega) (by omega)
      (doublyCancellativeKernel (k + 1 + 1) J rho phi) (fun i x => F i x)| ≤
      sSup (Set.range (fun G : NormalizedFunctionTuple (k + 1 + 1) =>
        |prismBrascampLiebForm (k + 1 + 1) (k + 1 + 1) (by omega) le_rfl
          (doublyCancellativeLift (k + 1 + 1) J (by omega) rho phi)
          (fun i x => G.1 i x)|)) := by
  let IA : ℝ := ∑ j, ∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1),
    |Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + 1) (k + 1) (rho j) p| *
      aux_singlyCancellativeCSRawA (k + 1 + 1) (k + 1) (by omega) (by omega)
        (phi j) F p| ^ (2 : ℝ)
  let IB : ℝ := ∑ j, ∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1),
    |Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + 1) (k + 1) (rho j) p| *
      aux_doublyCancellativeCSRawB k (phi j) F p| ^ (2 : ℝ)
  let Fswap : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ :=
    fun i => F (Equiv.swap (⟨k, by omega⟩ : Fin (k + 1 + 1))
      (⟨k + 1, by omega⟩ : Fin (k + 1 + 1)) i)
  let a : NormalizedFunctionTuple (k + 1 + 1) := ⟨F, hF⟩
  have hFswap : Fswap ∈ normalizedFunctionTuples (k + 1 + 1) := by
    dsimp [Fswap]
    exact aux_normalizedFunctionTuples_swap_lastTwo (k + 1 + 1) (by omega) F hF
  let b : NormalizedFunctionTuple (k + 1 + 1) := ⟨Fswap, hFswap⟩
  let f : NormalizedFunctionTuple (k + 1 + 1) → ℝ := fun G =>
    |prismBrascampLiebForm (k + 1 + 1) (k + 1 + 1) (by omega) le_rfl
      (doublyCancellativeLift (k + 1 + 1) J (by omega) rho phi)
      (fun i x => G.1 i x)|
  let M : ℝ := sSup (Set.range f)
  have hA (j : Fin J) : MemLp (fun p : aux_singlyCancellativeCSPairingSpace
      (k + 1 + 1) (k + 1) =>
      Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + 1) (k + 1) (rho j) p| *
        aux_singlyCancellativeCSRawA (k + 1 + 1) (k + 1) (by omega) (by omega)
          (phi j) F p) 2 volume :=
    aux_memLp_singlyCancellativeCSRawA (k + 1) 0 (by omega) (rho j) (hrho j)
      (phi j) (hphi j) F
  have hB (j : Fin J) : MemLp (fun p : aux_singlyCancellativeCSPairingSpace
      (k + 1 + 1) (k + 1) =>
      Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + 1) (k + 1) (rho j) p| *
        aux_doublyCancellativeCSRawB k (phi j) F p) 2 volume :=
    aux_memLp_doublyCancellativeCSRawB k (rho j) (hrho j) (phi j) (hphi j) F
  have hcs :
      |∑ j, ∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1),
        aux_singlyCancellativeCSRawR (k + 1 + 1) (k + 1) (rho j) p *
          aux_singlyCancellativeCSRawA (k + 1 + 1) (k + 1) (by omega) (by omega)
            (phi j) F p * aux_doublyCancellativeCSRawB k (phi j) F p| ^ 2 ≤ IA * IB := by
    dsimp [IA, IB]
    exact aux_finite_weightedCauchySchwarz_indexed volume J
      (fun j => aux_singlyCancellativeCSRawR (k + 1 + 1) (k + 1) (rho j))
      (fun j p => |aux_singlyCancellativeCSRawR (k + 1 + 1) (k + 1) (rho j) p|)
      (fun j => aux_singlyCancellativeCSRawA (k + 1 + 1) (k + 1) (by omega) (by omega)
        (phi j) F)
      (fun j => aux_doublyCancellativeCSRawB k (phi j) F)
      (fun _ _ => abs_nonneg _) (fun _ _ => le_rfl) hA hB
      (fun j => aux_integrable_doublyCancellativeCSRawPairing k (rho j) (hrho j)
        (phi j) (hphi j) F)
  have hIA_nonneg : 0 ≤ IA := by
    dsimp [IA]
    apply Finset.sum_nonneg
    intro j _
    apply integral_nonneg
    intro p
    exact Real.rpow_nonneg (abs_nonneg _) _
  have hIB_nonneg : 0 ≤ IB := by
    dsimp [IB]
    apply Finset.sum_nonneg
    intro j _
    apply integral_nonneg
    intro p
    exact Real.rpow_nonneg (abs_nonneg _) _
  have hIAform : IA =
      prismBrascampLiebForm (k + 1 + 1) (k + 1 + 1) (by omega) (by omega)
        (doublyCancellativeLift (k + 1 + 1) J (by omega) rho phi)
        (fun i x => F i x) := by
    dsimp [IA]
    rw [aux_doublyCancellativeLift_eq_singlyCancellativeLift]
    simpa using aux_singlyCancellativeA2_eq_liftPrism (k + 1) 0 J hJ (by omega)
      rho phi hrho hphi F
  have hIBform : IB =
      prismBrascampLiebForm (k + 1 + 1) (k + 1 + 1) (by omega) (by omega)
        (doublyCancellativeLift (k + 1 + 1) J (by omega) rho phi)
        (fun i x => Fswap i x) := by
    dsimp [IB, Fswap]
    simpa using aux_doublyCancellativeCSRawB2_eq_liftPrism k J hJ rho phi hrho hphi F
  have hIAeq : IA = f a := by
    dsimp [f, a]
    calc
      IA = prismBrascampLiebForm (k + 1 + 1) (k + 1 + 1) (by omega) (by omega)
          (doublyCancellativeLift (k + 1 + 1) J (by omega) rho phi)
          (fun i x => F i x) := hIAform
      _ = |prismBrascampLiebForm (k + 1 + 1) (k + 1 + 1) (by omega) le_rfl
          (doublyCancellativeLift (k + 1 + 1) J (by omega) rho phi)
          (fun i x => F i x)| := by
            apply (abs_of_nonneg _).symm
            rw [← hIAform]
            exact hIA_nonneg
  have hIBeq : IB = f b := by
    dsimp [f, b]
    calc
      IB = prismBrascampLiebForm (k + 1 + 1) (k + 1 + 1) (by omega) (by omega)
          (doublyCancellativeLift (k + 1 + 1) J (by omega) rho phi)
          (fun i x => Fswap i x) := hIBform
      _ = |prismBrascampLiebForm (k + 1 + 1) (k + 1 + 1) (by omega) le_rfl
          (doublyCancellativeLift (k + 1 + 1) J (by omega) rho phi)
          (fun i x => Fswap i x)| := by
            apply (abs_of_nonneg _).symm
            rw [← hIBform]
            exact hIB_nonneg
  have hBdd : BddAbove (Set.range f) := by
    dsimp [f]
    exact aux_bddAbove_doublyCancellativeLift_prismForms (k + 1 + 1) J
      (by omega) hJ rho phi hrho hphi
  have hraw :
      |prismBrascampLiebForm (k + 1 + 1) (k + 1) (by omega) (by omega)
        (doublyCancellativeKernel (k + 1 + 1) J rho phi) (fun i x => F i x)| ^ 2 ≤ IA * IB := by
    rw [aux_doublyCancellativeCS_prismForm_eq_rawPairing k J rho phi hrho hphi F]
    exact hcs
  have hA_le : IA ≤ M := by
    rw [hIAeq]
    dsimp [M]
    exact le_csSup hBdd ⟨a, rfl⟩
  have hB_le : IB ≤ M := by
    rw [hIBeq]
    dsimp [M]
    exact le_csSup hBdd ⟨b, rfl⟩
  have hM_nonneg : 0 ≤ M := hIA_nonneg.trans hA_le
  have hprod : IA * IB ≤ M * M := by
    calc
      IA * IB ≤ M * IB := mul_le_mul_of_nonneg_right hA_le hIB_nonneg
      _ ≤ M * M := mul_le_mul_of_nonneg_left hB_le hM_nonneg
  have hsquared :
      |prismBrascampLiebForm (k + 1 + 1) (k + 1) (by omega) (by omega)
        (doublyCancellativeKernel (k + 1 + 1) J rho phi) (fun i x => F i x)| ^ 2 ≤ M ^ 2 := by
    simpa [pow_two] using hraw.trans hprod
  change |prismBrascampLiebForm (k + 1 + 1) (k + 1) (by omega) (by omega)
      (doublyCancellativeKernel (k + 1 + 1) J rho phi) (fun i x => F i x)| ≤ M
  exact (sq_le_sq₀ (abs_nonneg _) hM_nonneg).mp hsquared
end Auto
