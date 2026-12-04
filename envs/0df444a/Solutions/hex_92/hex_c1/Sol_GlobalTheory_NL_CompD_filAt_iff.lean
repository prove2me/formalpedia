-- Prove2me | solution 1 for GlobalTheory.NL.CompD.filAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:27:50.075318+00:00
-- url     : https://prove2.me/submissions/89d90996-949e-45f2-89e7-cbc6f8cd2e7b

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_ab.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankDcrisLetterDeRhamComponentEqDim
import Definitions.hex_e9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_43.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfIsCrystallineSpan
import Definitions.hex_76.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamDieudonneSpansTensorDeRhamPeriods
import Definitions.hex_00.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentWachLetterBasisFiltration
import Theorems.hex_21.hex_6b.Thm_GlobalTheory_NL_CompD_iota_mem
import Theorems.hex_24.hex_8f.Thm_GlobalTheory_NL_CompD_others_le_compKer
import Theorems.hex_ca.hex_0d.Thm_GlobalTheory_NL_CompD_exists_part
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ce.hex_f6.Thm_GlobalTheory_DeRhamSplit_mul_mem_DdR
import Theorems.hex_6c.hex_82.Thm_GlobalTheory_MemLoc_Model_exists_part


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Module
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.CompD
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] (T : LocLat G Qp LL O)
namespace GlobalTheory.NL.CompD
theorem _root_.solution [FiniteDimensional Qp K] (hc : Fintype.card (K →ₐ[Qp] LL) = finrank Qp K)
    (τ : K →ₐ[Qp] LL) (ι : LL →ₐ[Qp] BdR) (hι : ∀ c, ι (τ c) = algebraMap K BdR c) (a : ℤ)
    (hkey : ∀ y ∈ DdRE PD T.ρ τ, y ∈ compKer T ι ⊔ FilV PD (LL := LL) (V := T.V) a →
      y ∈ FilV PD (LL := LL) (V := T.V) a) (τ₀ : K₀ →ₐ[Qp] LL) (d : T.V ⊗[Qp] B)
    (hd : d ∈ DcrisL PD T.ρ τ₀) : ιV PD (LL := LL) (V := T.V) d ∈ FilAt PD T τ a ↔
      ιV PD (LL := LL) (V := T.V) d ∈ compKer T ι ⊔ FilV PD (LL := LL) (V := T.V) a := by
  refine ⟨fun hf => ?_, fun hf => ?_⟩
  · exact (sup_le (le_sup_of_le_right inf_le_right)
      (le_sup_of_le_left (others_le_compKer _ T τ ι hι)) : FilAt _ T τ a ≤ _) hf
  · obtain ⟨y, -, hy1, hy2⟩ := exists_part PD T hc τ _ le_rfl
      (GlobalTheory.DeRhamSplit.mul_mem_DdR _ T.ρ) _ (iota_mem _ T d hd.1)
    have hy3 := hkey y hy1 (by
      rw [← sub_sub_cancel (ιV PD (LL := LL) (V := T.V) d) y]
      exact Submodule.sub_mem _ hf (Submodule.mem_sup_left (others_le_compKer _ T τ ι hι hy2)))
    rw [← add_sub_cancel y (ιV PD (LL := LL) (V := T.V) d)]
    exact Submodule.add_mem_sup ⟨hy1, hy3⟩ hy2
end GlobalTheory.NL.CompD
