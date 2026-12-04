-- Prove2me | solution 1 for GlobalTheory.GenusSelfDual.exists_smul_mem_stdMod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T17:41:15.778742+00:00
-- url     : https://prove2.me/submissions/501823aa-8432-42f9-91fe-bd953ed2e96e

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_AdmissibleHarmonicLattice
import Definitions.hex_ca.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPowLeHalfPart
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_f4.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsForallAbvSubLt
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
import Theorems.hex_a7.hex_9a.Thm_GlobalTheory_SelfDualGenus_locEmb_mem_locOrder_iff
import Theorems.hex_b5.hex_52.Thm_GlobalTheory_SelfDualGenus_mem_span_semiLoc_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenusSelfDual
open NumberField IsDedekindDomain Polynomial
open scoped Matrix
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.SelfDualGenus GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleHarmonicLattice
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.GenusSelfDual
theorem _root_.solution (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) {y : Fin n → E}
    (hy : ∀ i, locEmb v (y i) ∈ locOrder v) :
    ∃ s ∉ v.asIdeal, algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) s • y ∈ stdMod E n := by
  rw [← mem_span_semiLoc_iff, pi_eq_sum_univ' y]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _
    (⟨y j, (locEmb_mem_locOrder_iff v _).1 (hy j)⟩ : semiLoc v) (Submodule.subset_span (single_mem_stdMod j))
end GlobalTheory.GenusSelfDual
