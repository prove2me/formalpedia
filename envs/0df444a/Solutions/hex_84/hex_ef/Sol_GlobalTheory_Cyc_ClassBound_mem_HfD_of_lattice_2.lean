-- Prove2me | solution 2 for GlobalTheory.Cyc.ClassBound.mem_HfD_of_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T07:10:44.153291+00:00
-- url     : https://prove2.me/submissions/397d8def-0510-4461-9c4f-cb05d7e6fafa

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_7d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionBoundOfWeightHypStatement
import Definitions.hex_a9.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SesLatticeTrivialQuotientStatement
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_b7.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisOfSubmodule
import Definitions.hex_5a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Cocycle
import Definitions.hex_c5.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCocTmulOne
import Definitions.hex_92.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContractEquivariant
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsExpStarZeroNear
import Definitions.hex_48.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoboundaryBcrisOfDualExponentialZeroStatement
import Definitions.hex_3b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowSmulMemHfDOfRestriction
import Definitions.hex_9a.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLayerIff
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_63.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineExtensionClassBound
import Theorems.hex_25.hex_e2.Thm_GlobalTheory_Cyc_ClassBound_exists_coords
import Theorems.hex_8d.hex_b7.Thm_GlobalTheory_Cyc_ClassBound_mem_HfD_of_isCob
import Theorems.hex_1c.hex_a7.Thm_GlobalTheory_Cyc_ClassBound_pow_smul_eq_mk
import Theorems.hex_c0.hex_7c.Thm_GlobalTheory_Cyc_ClassBound_lift_equivariant
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_5f.hex_a9.Thm_GlobalTheory_Cyc_LatBasis_exists_basis
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
noncomputable section
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.ClassBound
open TensorProduct
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
attribute [local instance high] modQuot
set_option maxHeartbeats 800000
namespace GlobalTheory.Cyc.ClassBound
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h2 : adm2 D) (h4 : ArchimedeanSignatureMatching D) (K LL : FinExt l) (s : ℕ)
    (hs : Lev l s) (hK : K.1 ≤ Ks K s) (hle : Gj K s ≤ GK K) (e N : ℕ)
    (Y V : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL))
    (hV : ∀ g x, V.ρ g x =
      ((algebraMap ℚ_[l] ↥LL.1 (((D.loc l).PD K).χ g : ℚ_[l]))⁻¹) ^ e • x)
    (φ : ↥Y.L.T →ₗ[↥(OL LL)] (V.V ⧸ V.L.T)) (hφ : ∀ g y, φ (actT Y.L g y) = actD V.L g (φ y))
    (f : ↥(GK K) → ↥Y.L.T) (hf : ∀ g h, f (g * h) = f g + actT Y.L g (f h))
    (hfl : ∀ (n : ℕ) (g : ↥(GK K)), ∀ᶠ h in nhds g, ∃ y : ↥Y.L.T, f h - f g = (l ^ n : ℕ) • y)
    (one : ↥(Mxi (AinfSub l) (xiU (D.locA l)) 0)) (hone : (one : WCb l) = 1)
    (hcob : letI := zlMod LL Y
      IsCob (repQ (D.locA l) (Gj K s) ((actTZ LL Y).comp (Subgroup.inclusion hle)) 0 ((e : ℤ) + 1))
        (fun g => (l : ℤ_[l]) ^ N • (f (Subgroup.inclusion hle g) ⊗ₜ[ℤ_[l]]
          (Submodule.Quotient.mk one : Qab (AinfSub l) (xiU (D.locA l)) 0 ((e : ℤ) + 1))))) :
    (fun g => (l ^ cTB l s e (padicValNat l (Module.finrank ℚ_[l] ↥(Ks K s)) -
      padicValNat l (Module.finrank ℚ_[l] ↥K.1)) N : ℕ) • φ (f g)) ∈ HfD ((D.loc l).PD K) V.L := by
  letI := zlMod LL Y
  choose n w hw hw' hwc using GlobalTheory.Cyc.LatBasis.exists_basis l ↥(GK K) LL V
  choose m u hu hu' huc using GlobalTheory.Cyc.LatBasis.exists_basis l ↥(GK K) LL Y
  choose Φ ψ r hΦ hψ hψr using exists_coords (l := l) (LL := ↥LL.1) (O := ↥(OL LL)) (fun _ => rfl) Y V φ w u hu
  have hV' : ∀ (g : ↥(GK K)) (x : V.V),
      V.ρ g x = (((D.loc l).χQ g ^ (-(e : ℤ)) : ℚ_[l]ˣ) : ℚ_[l]) • x := fun g x => by
    rw [hV, (D.loc l).PD_χ, ← map_inv₀, ← map_pow, algebraMap_smul, zpow_neg, zpow_natCast,
      Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, inv_pow]
  have hΦ' := lift_equivariant Y V φ hφ Φ hΦ
  have key := mem_HfD_of_isCob D h2 h4 K LL s hs hK hle e N r ↥Y.L.T (actTZ LL Y) f hf hfl one hone
    hcob V hV' w hw hwc Φ hΦ' ψ hψ hψr
  have h3 := fun a b g => pow_smul_eq_mk V.L.T l a b _ _ (hΦ (f g))
  rw [cTB, funext (h3 _ _)]
  exact key
end GlobalTheory.Cyc.ClassBound
