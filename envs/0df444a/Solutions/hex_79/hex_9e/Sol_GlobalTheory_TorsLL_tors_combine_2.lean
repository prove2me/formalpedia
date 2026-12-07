-- Prove2me | solution 2 for GlobalTheory.TorsLL.tors_combine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:28:50.447289+00:00
-- url     : https://prove2.me/submissions/b7edfc4a-51dd-4e20-b079-0c2a20b326fd

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_43.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexSmulCocycleEqCoboundary
import Definitions.hex_74.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitOfEventually
import Definitions.hex_33.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorQuotientTorsionFreeComplete
import Definitions.hex_70.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoordEquivariant
import Definitions.hex_f9.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiQuotientInvariantsLiftRationallyStatement
import Definitions.hex_25.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionExponentDevissageCommRing
import Definitions.hex_e5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegral
import Definitions.hex_ad.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionBoundOfWeightHyp
import Theorems.hex_5f.hex_3c.Thm_GlobalTheory_TorsLL_compact_Gj
import Theorems.hex_81.hex_cc.Thm_GlobalTheory_TorsLL_tors_induction
import Theorems.hex_2c.hex_4a.Thm_GlobalTheory_TorsLL_tors_descend
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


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
open GlobalTheory GlobalTheory.TorsLL
variable {l : ℕ} [Fact l.Prime]
set_option maxHeartbeats 1000000
namespace GlobalTheory.TorsLL
theorem _root_.solution {P : LocPrime l} (AI : LocAinf l P) (K : FinExt l) {i j : ℕ} (hi : 1 ≤ i)
    (hij : i ≤ j) (G : Subgroup (GQ l)) (hle : Gj K i ≤ G) (hle' : Gj K j ≤ G)
    (T : Type) [AddCommGroup T] [Module ℤ_[l] T] [Module.Free ℤ_[l] T] [Module.Finite ℤ_[l] T]
    (ρ : ↥G →* (T →ₗ[ℤ_[l]] T)) (c : ℤ → ℕ)
    (hcont : ∀ a b : ℤ, a ≤ b →
      letI : TopologicalSpace (TensorProduct ℤ_[l] T (Qab (AinfSub l) (xiU AI) a b)) :=
        (Ideal.span {(l : ℤ_[l])}).adicModuleTopology _
      ∀ x, Continuous fun g => repQ AI (Gj K j) (ρ.comp (Subgroup.inclusion hle')) a b g x)
    (hinv : ∀ a e b : ℤ, a ≤ e → e ≤ b →
      ∀ p : Qab (AinfSub l) (xiU AI) a b →ₗ[ℤ_[l]] Qab (AinfSub l) (xiU AI) a e,
      (∀ x, p (Submodule.Quotient.mk x) = Submodule.Quotient.mk x) →
      ∀ z : (TensorProduct ℤ_[l] T (Qab (AinfSub l) (xiU AI) a e)),
        (∀ g, repQ AI (Gj K j) (ρ.comp (Subgroup.inclusion hle')) a e g z = z) →
        ∃ (k : ℕ) (x : (TensorProduct ℤ_[l] T (Qab (AinfSub l) (xiU AI) a b))),
          (∀ g, repQ AI (Gj K j) (ρ.comp (Subgroup.inclusion hle')) a b g x = x) ∧
          LinearMap.lTensor T p x = (l : ℤ_[l]) ^ k • z)
    (hC : ∀ e : ℤ,
      letI : TopologicalSpace (TensorProduct ℤ_[l] T (Qab (AinfSub l) (xiU AI) e (e + 1))) :=
        (Ideal.span {(l : ℤ_[l])}).adicModuleTopology _
      TorsKilledBy (repQ AI (Gj K j) (ρ.comp (Subgroup.inclusion hle')) e (e + 1)) (l : ℤ_[l])
        ((l : ℤ_[l]) ^ c e))
    (a b : ℤ) (hab : a < b) (N : ℕ) (hN : N = j - i + ∑ e ∈ Finset.Ico a b, c e) :
    letI : TopologicalSpace (TensorProduct ℤ_[l] T (Qab (AinfSub l) (xiU AI) a b)) :=
        (Ideal.span {(l : ℤ_[l])}).adicModuleTopology _
    TorsKilledBy (repQ AI (Gj K i) (ρ.comp (Subgroup.inclusion hle)) a b) (l : ℤ_[l])
      ((l : ℤ_[l]) ^ N) := by
  subst hN
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = a + n + 1 := ⟨(b - a - 1).toNat, by omega⟩
  have := compact_Gj K j
  have key := tors_induction AI (Gj K j) T (ρ.comp (Subgroup.inclusion hle')) c hcont hinv hC a n
  exact @tors_descend l _ P AI K i j hi hij G hle hle' T _ _ ρ a _ _ (_) key
end GlobalTheory.TorsLL
