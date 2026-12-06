-- Prove2me | solution 1 for GlobalTheory.TorsLL.tors_induction
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:31:05.036986+00:00
-- url     : https://prove2.me/submissions/621b726f-cb72-44cf-9b18-d3bb26d2d0f2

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
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Theorems.hex_a0.hex_eb.Thm_Formalism_MainNotions_LocalSituation_Mxi_anti
import Theorems.hex_2d.hex_80.Thm_GlobalTheory_TorsLL_exact_iQ_pQ
import Theorems.hex_c6.hex_19.Thm_GlobalTheory_TorsLL_iQ_equiv
import Theorems.hex_1a.hex_62.Thm_GlobalTheory_TorsLL_iQ_injective
import Theorems.hex_9c.hex_4d.Thm_GlobalTheory_TorsLL_pQ_equiv
import Theorems.hex_fd.hex_17.Thm_GlobalTheory_TorsLL_pQ_surjective
import Theorems.hex_1b.hex_48.Thm_GlobalTheory_XiQuotient_tensor_quotient_torsionFree_complete
import Theorems.hex_bf.hex_37.Thm_GlobalTheory_torsKilledBy_devissage
import Theorems.hex_2f.hex_e6.Thm_P2M_Formalism_BasicNotions_LocAinf_isUnit_inclW___dfbc296eb1fb
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace Formalism.MainNotions.LocalSituation
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Module TensorProduct
attribute [local instance] Sit.grp Sit.topG Sit.fQp Sit.fK₀ Sit.fK Sit.a1 Sit.a2 Sit.a3 Sit.t1
  Sit.rB Sit.rdR Sit.aQB Sit.aKB Sit.tB Sit.aQdR Sit.unramifiedBaseDeRham Sit.aKdR Sit.deRhamFirstCompat Sit.deRhamSecondCompat
  Sit.deRhamThirdCompat Sit.fLL Sit.aLL Sit.topLL Sit.rO Sit.aO Sit.rRA Sit.rRW Sit.aRA Sit.aRW
section AinfC
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)
end AinfC
end Formalism.MainNotions.LocalSituation
end
end
section
noncomputable section
namespace Formalism.MainNotions.LocalSituation
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Module TensorProduct
attribute [local instance] Sit.grp Sit.topG Sit.fQp Sit.fK₀ Sit.fK Sit.a1 Sit.a2 Sit.a3 Sit.t1
  Sit.rB Sit.rdR Sit.aQB Sit.aKB Sit.tB Sit.aQdR Sit.unramifiedBaseDeRham Sit.aKdR Sit.deRhamFirstCompat Sit.deRhamSecondCompat
  Sit.deRhamThirdCompat Sit.fLL Sit.aLL Sit.topLL Sit.rO Sit.aO Sit.rRA Sit.rRW Sit.aRA Sit.aRW
section AinfC
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)
end AinfC
end Formalism.MainNotions.LocalSituation
end
end
section
noncomputable section
namespace Formalism.MainNotions.LocalSituation
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Module TensorProduct
attribute [local instance] Sit.grp Sit.topG Sit.fQp Sit.fK₀ Sit.fK Sit.a1 Sit.a2 Sit.a3 Sit.t1
  Sit.rB Sit.rdR Sit.aQB Sit.aKB Sit.tB Sit.aQdR Sit.unramifiedBaseDeRham Sit.aKdR Sit.deRhamFirstCompat Sit.deRhamSecondCompat
  Sit.deRhamThirdCompat Sit.fLL Sit.aLL Sit.topLL Sit.rO Sit.aO Sit.rRA Sit.rRW Sit.aRA Sit.aRW
section AinfC
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)
end AinfC
end Formalism.MainNotions.LocalSituation
end
end
section
noncomputable section
namespace Formalism.MainNotions.LocalSituation
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Module TensorProduct
attribute [local instance] Sit.grp Sit.topG Sit.fQp Sit.fK₀ Sit.fK Sit.a1 Sit.a2 Sit.a3 Sit.t1
  Sit.rB Sit.rdR Sit.aQB Sit.aKB Sit.tB Sit.aQdR Sit.unramifiedBaseDeRham Sit.aKdR Sit.deRhamFirstCompat Sit.deRhamSecondCompat
  Sit.deRhamThirdCompat Sit.fLL Sit.aLL Sit.topLL Sit.rO Sit.aO Sit.rRA Sit.rRW Sit.aRA Sit.aRW
section AinfC
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)
end AinfC
end Formalism.MainNotions.LocalSituation
end
end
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
theorem solution {P : LocPrime l} (AI : LocAinf l P) (G : Subgroup (GQ l)) [CompactSpace ↥G]
    (T : Type) [AddCommGroup T] [Module ℤ_[l] T] [Module.Free ℤ_[l] T] [Module.Finite ℤ_[l] T]
    (ρ : ↥G →* (T →ₗ[ℤ_[l]] T)) (c : ℤ → ℕ)
    (hcont : ∀ a b : ℤ, a ≤ b →
      letI : TopologicalSpace (TensorProduct ℤ_[l] T (Qab (AinfSub l) (xiU AI) a b)) :=
        (Ideal.span {(l : ℤ_[l])}).adicModuleTopology _
      ∀ x, Continuous fun g => repQ AI G ρ a b g x)
    (hinv : ∀ a e b : ℤ, a ≤ e → e ≤ b →
      ∀ p : Qab (AinfSub l) (xiU AI) a b →ₗ[ℤ_[l]] Qab (AinfSub l) (xiU AI) a e,
      (∀ x, p (Submodule.Quotient.mk x) = Submodule.Quotient.mk x) →
      ∀ z : (TensorProduct ℤ_[l] T (Qab (AinfSub l) (xiU AI) a e)), (∀ g, repQ AI G ρ a e g z = z) →
        ∃ (k : ℕ) (x : (TensorProduct ℤ_[l] T (Qab (AinfSub l) (xiU AI) a b))), (∀ g, repQ AI G ρ a b g x = x) ∧
          LinearMap.lTensor T p x = (l : ℤ_[l]) ^ k • z)
    (hC : ∀ i : ℤ,
      letI : TopologicalSpace (TensorProduct ℤ_[l] T (Qab (AinfSub l) (xiU AI) i (i + 1))) :=
        (Ideal.span {(l : ℤ_[l])}).adicModuleTopology _
      TorsKilledBy (repQ AI G ρ i (i + 1)) (l : ℤ_[l]) ((l : ℤ_[l]) ^ c i))
    (a : ℤ) (n : ℕ) :
    letI : TopologicalSpace (TensorProduct ℤ_[l] T (Qab (AinfSub l) (xiU AI) a (a + n + 1))) :=
        (Ideal.span {(l : ℤ_[l])}).adicModuleTopology _
    TorsKilledBy (repQ AI G ρ a (a + n + 1)) (l : ℤ_[l])
      ((l : ℤ_[l]) ^ ∑ i ∈ Finset.Ico a (a + n + 1), c i) := by
  induction n with
  | zero =>
    have e : a + ((0 : ℕ) : ℤ) + 1 = a + 1 := by simp
    rw [e]
    have e2 : Finset.Ico a (a + 1) = {a} := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [e2, Finset.sum_singleton]
    exact hC a
  | succ n ih =>
    have e : a + ((n + 1 : ℕ) : ℤ) + 1 = (a + n + 1) + 1 := by push_cast; ring
    rw [e]
    generalize hb : a + n + 1 = b at ih ⊢
    have hab : a ≤ b := by omega
    have hb1 : b ≤ b + 1 := by omega
    have e2 : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [e2, Finset.sum_insert (by simp)]
    have hae := Mxi_anti (xiOK AI) hab
    have heb := Mxi_anti (xiOK AI) hb1
    obtain ⟨_, _⟩ := GlobalTheory.XiQuotient.tensor_quotient_torsionFree_complete l P AI a (b + 1) (hab.trans hb1) T
    obtain ⟨_, _⟩ := GlobalTheory.XiQuotient.tensor_quotient_torsionFree_complete l P AI b (b + 1) hb1 T
    obtain ⟨_, _⟩ := GlobalTheory.XiQuotient.tensor_quotient_torsionFree_complete l P AI a b hab T
    exact GlobalTheory.torsKilledBy_devissage l ↥G _ _ _ (repQ AI G ρ a (b + 1)) (repQ AI G ρ b (b + 1)) (repQ AI G ρ a b)
      (LinearMap.lTensor T (iQ (b + 1) hae))
      (LinearMap.lTensor T (pQ a heb)) _ _
      (Module.Flat.lTensor_preserves_injective_linearMap _ (iQ_injective _ hae))
      (LinearMap.lTensor_surjective _ (pQ_surjective a heb))
      (lTensor_exact _ (exact_iQ_pQ hae heb) (pQ_surjective a heb))
      (fun g x => iQ_equiv ρ _ _ hae g x) (fun g x => pQ_equiv ρ _ _ heb g x)
      (hcont a (b + 1) (hab.trans hb1))
      (hinv a b (b + 1) hab hb1 (pQ a heb) (fun _ => rfl))
      (hC b) ih
