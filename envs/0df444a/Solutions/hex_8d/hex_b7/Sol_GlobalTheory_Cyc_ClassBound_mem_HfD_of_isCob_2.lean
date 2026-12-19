-- Prove2me | solution 2 for GlobalTheory.Cyc.ClassBound.mem_HfD_of_isCob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T07:08:54.58153+00:00
-- url     : https://prove2.me/submissions/18fcf283-42d4-4c0d-86b1-9d03be915d78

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
import Theorems.hex_7a.hex_ac.Thm_GlobalTheory_Cyc_ClassBound_mem_HfD_of_coords
import Theorems.hex_a8.hex_22.Thm_GlobalTheory_Cyc_ClassBound_scalar_of_isCob
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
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
set_option maxHeartbeats 800000
namespace GlobalTheory.Cyc.ClassBound
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h2 : adm2 D) (h4 : ArchimedeanSignatureMatching D) (K LL : FinExt l) (s : ℕ)
    (hs : Lev l s) (hK : K.1 ≤ Ks K s) (hle : Gj K s ≤ GK K) (e N r : ℕ)
    (Y : Type) [AddCommGroup Y] [Module ℤ_[l] Y]
    (ρ : ↥(GK K) →* (Y →ₗ[ℤ_[l]] Y)) (f : ↥(GK K) → Y) (hf : ∀ g h, f (g * h) = f g + ρ g (f h))
    (hfl : ∀ (n : ℕ) (g : ↥(GK K)), ∀ᶠ h in nhds g, ∃ y : Y, f h - f g = (l ^ n : ℕ) • y)
    (one : ↥(Mxi (AinfSub l) (xiU (D.locA l)) 0)) (hone : (one : WCb l) = 1)
    (hcob : IsCob (repQ (D.locA l) (Gj K s) (ρ.comp (Subgroup.inclusion hle)) 0 ((e : ℤ) + 1))
      (fun g => (l : ℤ_[l]) ^ N • (f (Subgroup.inclusion hle g) ⊗ₜ[ℤ_[l]]
        (Submodule.Quotient.mk one : Qab (AinfSub l) (xiU (D.locA l)) 0 ((e : ℤ) + 1)))))
    (V : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL))
    (hV : ∀ (g : ↥(GK K)) (x : V.V),
      V.ρ g x = (((D.loc l).χQ g ^ (-(e : ℤ)) : ℚ_[l]ˣ) : ℚ_[l]) • x) {n : ℕ}
    (w : Module.Basis (Fin n) ℚ_[l] V.V) (hw : ∀ x : V.V, x ∈ V.L.T ↔ ∀ i, ‖w.repr x i‖ ≤ 1)
    (hwc : Continuous w.equivFun.symm) (Φ : Y →+ V.V)
    (hΦ : ∀ g y, Φ (ρ g y) - V.ρ g (Φ y) ∈ V.L.T)
    (ψ : Fin n → (Y →ₗ[ℤ_[l]] ℚ_[l])) (hψ : ∀ i y, ψ i y = w.repr (Φ y) i)
    (hψr : ∀ i y, ‖ψ i y‖ ≤ (l : ℝ) ^ r) :
    (fun g => (l ^ (padicValNat l (Module.finrank ℚ_[l] ↥(Ks K s)) -
      padicValNat l (Module.finrank ℚ_[l] ↥K.1)) : ℕ) •
        (Submodule.Quotient.mk ((l ^ (N + (e + 2) * s + padicValNat l e + e / (l - 1) + 1 +
          (s + padicValNat l (e + 1))) : ℕ) • Φ (f g)) : V.V ⧸ V.L.T)) ∈
      HfD ((D.loc l).PD K) V.L := by
  have hψe : ∀ i (g : ↥(GK K)) (y : Y), ‖ψ i (ρ g y) -
      (((D.loc l).χQ g ^ (-(e : ℤ)) : ℚ_[l]ˣ) : ℚ_[l]) * ψ i y‖ ≤ 1 := fun i g y => by
    have := (hw _).1 (hΦ g y) i
    rwa [map_sub w.repr, Finsupp.sub_apply, hV, map_smul w.repr, Finsupp.smul_apply, smul_eq_mul,
      ← hψ, ← hψ] at this
  choose z x hz hx hzc using fun i => scalar_of_isCob D h2 h4 K s hs hle e N r Y ρ f hf hfl one hone
    hcob (ψ i) (hψr i) (hψe i)
  generalize N + (e + 2) * s + padicValNat l e + e / (l - 1) + 1 +
    (s + padicValNat l (e + 1)) = k at hzc ⊢
  have A1 : ∀ g h, (l ^ k : ℕ) • Φ (f (g * h)) -
      ((l ^ k : ℕ) • Φ (f g) + V.ρ g ((l ^ k : ℕ) • Φ (f h))) ∈ V.L.T := fun g h => by
    rw [hf g h, Φ.map_add, map_nsmul (V.ρ g), ← smul_add, ← smul_sub, add_sub_add_left_eq_sub]
    exact nsmul_mem (hΦ _ _) _
  have A2 : ∀ i (g : ↥(GK K)), (g : GQ l) ∈ Gj K s →
      ‖z i g - w.repr ((l ^ k : ℕ) • Φ (f g)) i‖ ≤ 1 := fun i g hg => by
    have := hzc i g hg
    rw [hψ] at this
    rw [map_nsmul w.repr, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_pow]
    exact this
  exact mem_HfD_of_coords (D.loc l) K LL s hK V
    (fun σ => (((D.loc l).χQ σ ^ (-(e : ℤ)) : ℚ_[l]ˣ) : ℚ_[l])) hV w hw hwc
    (fun g => (l ^ k : ℕ) • Φ (f g)) A1 z hz x hx A2
end GlobalTheory.Cyc.ClassBound
