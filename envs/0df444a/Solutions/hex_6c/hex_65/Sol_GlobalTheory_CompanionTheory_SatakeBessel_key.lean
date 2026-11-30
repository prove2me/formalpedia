-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatakeBessel.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:29:17.179202+00:00
-- url     : https://prove2.me/submissions/cf66c94f-fd8e-426e-b101-ed60c2ed551a

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_d9.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitOfOneAdd
import Theorems.hex_9a.hex_1f.Thm_GlobalTheory_CompanionTheory_SatakeBessel_det_dg
import Theorems.hex_f3.hex_14.Thm_GlobalTheory_CompanionTheory_SatakeBessel_inP_dg
import Theorems.hex_b4.hex_75.Thm_GlobalTheory_CompanionTheory_SatakeBessel_dg_mul_col
import Theorems.hex_15.hex_33.Thm_GlobalTheory_CompanionTheory_SatakeBessel_div_col
import Theorems.hex_21.hex_eb.Thm_GlobalTheory_CompanionTheory_SatakeBessel_change_var
import Theorems.hex_d8.hex_64.Thm_GlobalTheory_CompanionTheory_SatakeBessel_stable
import Theorems.hex_fa.hex_5e.Thm_GlobalTheory_CompanionTheory_SatakeBessel_coeff_unit
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBessel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {μ : Measure F} [μ.IsAddHaarMeasure] {ψ : AddChar F ℂ} {n : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.SatakeBessel
theorem _root_.solution (hL0 : L0) (hL2 : L2) (hL3c : ColumnsMirabolic) (hψ : PsiOK ψ) (hn : 1 < n) (i₀ : Fin n)
    (h₀ : (i₀ : ℕ) = 0) {ρ : Representation ℂ (GL (Fin n) F) V} (hs : Smooth ρ)
    {l : V →ₗ[ℂ] ℂ} {B B' : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} (hB : Inv ρ ψ l 1 B) (hC : Char μ ρ ψ 0 B B')
    (v : V) (hv : ∀ g ∈ integralGL F n, ρ g v = v) (j : ℕ) :
    B' (ρ (dg i₀ (uniformizerUnit F ^ j)) v) (ρ (dg i₀ (uniformizerUnit F ^ j)) v) =
      ((Measures.modulus ((uniformizerUnit F ^ j : Fˣ) : F) : ℝ) : ℂ) *
        (((Measures.modulus ((uniformizerUnit F ^ j : Fˣ) : F) : ℝ) : ℂ) ^ (n - 1 - 1) *
          ∫ x in lat F (0 + 1) (j + 1),
            ψ (-((fun _ => ((uniformizerUnit F ^ j : Fˣ) : F)) ⬝ᵥ x)) * B v (ρ (col n 0 x) v)
              ∂(Measure.pi fun _ => μ)) := by
  set s : Fˣ := uniformizerUnit F ^ j with hsdef
  set a : GL (Fin n) F := dg i₀ s with ha
  set u : V := ρ a v with hu
  have hlt : 0 + 1 < n := by omega
  obtain ⟨hadd, -, -, -, -, -⟩ := hL3c F μ ψ hψ n 0 hlt
  obtain ⟨c, hc⟩ := hs u
  obtain ⟨M₀, hM₀⟩ := hC u u
  have e1 := hM₀ (max M₀ 1) (le_max_left _ _)
  have e2 := stable (μ := μ) hL2 hψ (fun x => B u (ρ (col n 0 x) u)) (c + 1)
    (fun x y hy => by
      show B u (ρ (col n 0 (x + y)) u) = B u (ρ (col n 0 x) u)
      rw [hadd, map_mul, Module.End.mul_apply, hc _ (div_col (c + 1) y hy)])
    (fun e x => coeff_unit μ hL0 hψ hn i₀ h₀ hB v hv s e x) (max M₀ 1) (le_max_right _ _)
  have hpow : ∀ x : F, (uniformizer F : F) ^ 1 * ((s : F) * x) ∈ 𝒪[F] ↔
      (uniformizer F : F) ^ (j + 1) * x ∈ 𝒪[F] := fun x => by
    have : (uniformizer F : F) ^ 1 * ((s : F) * x) = (uniformizer F : F) ^ (j + 1) * x := by
      simp [hsdef, pow_succ]; ring
    rw [this]
  have e3 := change_var (μ := μ) hL0 hψ s (j + 1) 1 hpow
    (fun x => ψ (-x (Fin.last 0)) * B u (ρ (col n 0 x) u))
  have hdet : ((Measures.modulus (a : Matrix (Fin n) (Fin n) F).det : ℝ) : ℂ) =
      ((Measures.modulus (s : F) : ℝ) : ℂ) := by rw [ha, det_dg]
  have e4 : ∀ x : Fin (0 + 1) → F,
      ψ (-(fun i => (s : F) * x i) (Fin.last 0)) *
          B u (ρ (col n 0 fun i => (s : F) * x i) u) =
        ((Measures.modulus (s : F) : ℝ) : ℂ) ^ (n - 1 - 1) *
          (ψ (-((fun _ => (s : F)) ⬝ᵥ x)) * B v (ρ (col n 0 x) v)) := by
    intro x
    have h1 : ρ (col n 0 fun i => (s : F) * x i) u = ρ a (ρ (col n 0 x) v) := by
      have hm : (col n 0 fun i => (s : F) * x i) * a = a * col n 0 x :=
        (dg_mul_col hn i₀ h₀ s x).symm
      calc ρ (col n 0 fun i => (s : F) * x i) u
          = ρ ((col n 0 fun i => (s : F) * x i) * a) v := by
            rw [map_mul, Module.End.mul_apply]
        _ = ρ (a * col n 0 x) v := by rw [hm]
        _ = ρ a (ρ (col n 0 x) v) := by rw [map_mul, Module.End.mul_apply]
    have h2 := hB.quasi a (inP_dg i₀ h₀ s) v (ρ (col n 0 x) v)
    rw [hdet] at h2
    have h3 : (fun _ : Fin (0 + 1) => (s : F)) ⬝ᵥ x = (s : F) * x (Fin.last 0) := by
      simp [dotProduct]
    rw [h1, hu, h2, h3]
    ring
  rw [e1, e2, e3]
  simp only [e4]
  rw [integral_const_mul]
end GlobalTheory.CompanionTheory.SatakeBessel
