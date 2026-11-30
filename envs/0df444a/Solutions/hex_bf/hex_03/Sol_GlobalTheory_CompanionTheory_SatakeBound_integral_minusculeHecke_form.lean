-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatakeBound.integral_minusculeHecke_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:53:20.662941+00:00
-- url     : https://prove2.me/submissions/766ff1c2-3ff1-4664-a080-e387ce5f02da

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_cf.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvMulMemIntegralGLOfMem
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_ab.hex_04.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_integralGL
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_93.hex_92.Thm_GroundTheory_Automorphic_Spherical_minusculeHecke_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_41.hex_c3.Thm_GroundTheory_Automorphic_integral_eq_smul_finsum_coset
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
  GroundTheory.Automorphic.Spherical HeckeAlgebra PositivityTheory.JacquetShalikaLocal
open ValuativeRel (valuation)
open scoped ValuativeRel Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBound
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "π" => (GLnLocal.uniformizer F : F)
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
namespace GlobalTheory.CompanionTheory.SatakeBound
theorem _root_.solution (ρ : Representation ℂ (GL (Fin n) F) V) {v : V}
    (hK : ∀ g ∈ integralGL F n, ρ g v = v) (l : V →ₗ[ℂ] ℂ) (r : ℕ) {e : ℂ}
    (hT : ∑ᶠ c : GL (Fin n) F ⧸ integralGL F n,
      (minusculeSet F n r).indicator (fun _ => (1 : ℂ)) c.out • ρ c.out v = e • v)
    (g : GL (Fin n) F) :
    ∫ x, (minusculeHecke μ r : HeckeAlgebra μ) x * l (ρ (g * x) v) ∂μ =
      (μ.real (integralGL F n : Set (GL (Fin n) F)) : ℂ) * (e * l (ρ g v)) := by
  classical
  set Φ : GL (Fin n) F → ℂ := fun x =>
    (minusculeHecke μ r : HeckeAlgebra μ) x * l (ρ (g * x) v) with hΦ
  have hcs : HasCompactSupport Φ := by
    refine HasCompactSupport.intro (isCompact_minusculeSet r) fun x hx => ?_
    simp only [hΦ, minusculeHecke_apply, Set.indicator_of_notMem hx, zero_mul]
  have hKΦ : ∀ x, ∀ k ∈ integralOpen F n, Φ (x * k) = Φ x := by
    intro x k hk
    simp only [hΦ]
    rw [(HeckeAlgebraLevel.val_mem _ _ (minusculeHecke μ r) k hk x).2, ← mul_assoc, map_mul,
      Module.End.mul_apply, hK k hk]
  rw [integral_eq_smul_finsum_coset μ (integralOpen F n) (isCompact_integralGL F n) hcs hKΦ,
    Complex.real_smul]
  congr 1
  change (∑ᶠ x : GL (Fin n) F ⧸ integralGL F n, Φ x.out) = _
  set L : V →ₗ[ℂ] ℂ := l ∘ₗ ρ g with hL
  have hpt : ∀ c : GL (Fin n) F ⧸ integralGL F n, Φ c.out =
      L ((minusculeSet F n r).indicator (fun _ => (1 : ℂ)) c.out • ρ c.out v) := by
    intro c
    simp only [hΦ, hL, minusculeHecke_apply, map_smul, smul_eq_mul, LinearMap.comp_apply, map_mul,
      Module.End.mul_apply]
  have hfin : (Function.support fun c : GL (Fin n) F ⧸ integralGL F n =>
      (minusculeSet F n r).indicator (fun _ => (1 : ℂ)) c.out • ρ c.out v).Finite := by
    have hc : HasCompactSupport ((minusculeSet F n r).indicator (fun _ => (1 : ℂ))) :=
      HasCompactSupport.intro (isCompact_minusculeSet r) fun x hx => Set.indicator_of_notMem hx _
    refine (finite_image_mk_tsupport (integralOpen F n) hc).subset
      fun (c : GL (Fin n) F ⧸ integralGL F n) hc' => ?_
    refine ⟨c.out, subset_tsupport _ fun h0 => hc' ?_, QuotientGroup.out_eq' c⟩
    exact (congrArg (fun t : ℂ => t • ρ c.out v) h0).trans (zero_smul ℂ _)
  have hmap : L (∑ᶠ c : GL (Fin n) F ⧸ integralGL F n,
      (minusculeSet F n r).indicator (fun _ => (1 : ℂ)) c.out • ρ c.out v) =
      ∑ᶠ c : GL (Fin n) F ⧸ integralGL F n,
        L ((minusculeSet F n r).indicator (fun _ => (1 : ℂ)) c.out • ρ c.out v) :=
    AddMonoidHom.map_finsum (L : V →+ ℂ) hfin
  simp only [hpt]
  rw [← hmap, hT, map_smul, smul_eq_mul, hL, LinearMap.comp_apply]
end GlobalTheory.CompanionTheory.SatakeBound
