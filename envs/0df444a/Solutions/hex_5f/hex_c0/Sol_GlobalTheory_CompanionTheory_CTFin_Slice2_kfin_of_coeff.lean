-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CTFin.Slice2.kfin_of_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:14:12.631352+00:00
-- url     : https://prove2.me/submissions/9b1cf0c1-b1c6-4b8f-a5d0-47444441ac47

import Mathlib
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
import Definitions.hex_1f.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimCoefficientsFiniteDetermining
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_fb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteCapOfCommuteEop
import Definitions.hex_f9.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermAuxiliaryStatementB
import Theorems.hex_26.hex_f6.Thm_GlobalTheory_CompanionTheory_CTFin_Slice2_exists_interp
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_9a.hex_85.Thm_GlobalTheory_CompanionTheory_CTFin_UniSol_finiteDimensional_coeffSpan


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.Slice2
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ}
namespace GlobalTheory.CompanionTheory.CTFin.Slice2
theorem _root_.solution {a : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ (Kinf E a) W) (φ : Sm E a)
    (h : ∀ g : GA E a, (fun k : Kinf E a => (cptRep E a k φ).1 g) ∈ GlobalTheory.Published.AutFin.coeffSpan ρ) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k => cptRep E a k φ)) := by
  classical
  haveI := GlobalTheory.CompanionTheory.CTFin.UniSol.finiteDimensional_coeffSpan ρ
  obtain ⟨S, lam, key⟩ := exists_interp (GlobalTheory.Published.AutFin.coeffSpan ρ)
  have hle : Submodule.span ℂ (Set.range fun k => cptRep E a k φ) ≤
      Submodule.span ℂ ((fun κ : Kinf E a => cptRep E a κ φ) '' (S : Set (Kinf E a))) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    have e : cptRep E a k φ = ∑ κ : S, lam k κ • cptRep E a κ.1 φ := by
      refine Subtype.ext (funext fun g => ?_)
      have h1 := key _ (h g) k
      rw [AddSubmonoidClass.coe_finset_sum, Finset.sum_apply]
      exact h1
    beta_reduce
    rw [e]
    exact Submodule.sum_mem _ fun κ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨κ.1, κ.2, rfl⟩)
  haveI : FiniteDimensional ℂ (Submodule.span ℂ ((fun κ : Kinf E a => cptRep E a κ φ) '' (S : Set (Kinf E a)))) :=
    FiniteDimensional.span_of_finite ℂ (S.finite_toSet.image _)
  exact Submodule.finiteDimensional_of_le hle
end GlobalTheory.CompanionTheory.CTFin.Slice2
