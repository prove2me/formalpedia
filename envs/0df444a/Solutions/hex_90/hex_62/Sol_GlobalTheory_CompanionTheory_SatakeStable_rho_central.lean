-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatakeStable.rho_central
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:59:40.896001+00:00
-- url     : https://prove2.me/submissions/9ace10eb-8ce1-41c0-aa94-52dd8ed3e1b5

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_fb.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipCMemIntegralGL
import Theorems.hex_94.hex_b6.Thm_GlobalTheory_CompanionTheory_SatakeStable_sum_eig
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_7b.hex_80.Thm_GroundTheory_Automorphic_Spherical_coe_unipC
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
set_option maxSynthPendingDepth 1
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeStable
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
attribute [local instance] GlobalTheory.CompanionTheory.SatakeStable.fintypeResidueStable
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL (Fin n) F) V}
  {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} {v : V}
namespace GlobalTheory.CompanionTheory.SatakeStable
theorem _root_.solution {z : Fin n → ℂˣ} (hH : Heig ρ v z) :
    ρ (torusPow F n (lamS (Finset.univ : Finset (Fin n)))) v = evalAt z (esymmL n n) • v := by
  have h := sum_eig hH (le_refl n)
  have hS : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    have := Finset.powersetCard_self (Finset.univ : Finset (Fin n))
    rwa [Finset.card_univ, Fintype.card_fin] at this
  rw [hS, Finset.sum_singleton, Nat.sub_self, mul_zero, pow_zero, one_mul] at h
  haveI hempty : IsEmpty (Pairs (Finset.univ : Finset (Fin n))) :=
    ⟨fun p => (show {p : Fin n × Fin n // p.1 ∈ (Finset.univ : Finset (Fin n)) ∧
      p.2 ∉ (Finset.univ : Finset (Fin n)) ∧ p.1 < p.2} from p).2.2.1 (Finset.mem_univ _)⟩
  have hone : ∀ c : Pairs (Finset.univ : Finset (Fin n)) → 𝓀[F],
      gMat Finset.univ c = torusPow F n (lamS Finset.univ) := by
    intro c
    have hu : unipC (F := F) Finset.univ c = 1 := by
      ext i j
      rw [GroundTheory.Automorphic.Spherical.coe_unipC, Matrix.add_apply,
        GroundTheory.Automorphic.Spherical.cMat_apply_of_not c (by simp), add_zero, Units.val_one]
    show unipC Finset.univ c * torusPow F n (lamS Finset.univ) = _
    rw [hu, one_mul]
  simp only [hone, Finset.sum_const, Finset.card_univ] at h
  have hcard : Fintype.card (Pairs (Finset.univ : Finset (Fin n)) → 𝓀[F]) = 1 := by
    rw [Fintype.card_fun, Fintype.card_eq_zero (α := Pairs (Finset.univ : Finset (Fin n))), pow_zero]
  rw [hcard, one_smul] at h
  exact h
end GlobalTheory.CompanionTheory.SatakeStable
