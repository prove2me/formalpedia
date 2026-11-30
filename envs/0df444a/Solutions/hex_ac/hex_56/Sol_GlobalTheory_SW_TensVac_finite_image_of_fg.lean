-- Prove2me | solution 1 for GlobalTheory.SW.TensVac.finite_image_of_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:21:16.681113+00:00
-- url     : https://prove2.me/submissions/5215acc3-c064-4312-8eed-0c962ef4d63b

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_68.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinearStatement
import Definitions.hex_99.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsExOfPow
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndexStatement
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.TensVac
variable {G α : Type} [AddCommGroup G]
namespace GlobalTheory.SW.TensVac
theorem _root_.solution {A : AddSubgroup G} (hA : A.FG) (f : G → α) {N : ℕ} (hN : 0 < N)
    (hf : ∀ a ∈ A, ∀ b ∈ A, f (a + N • b) = f a) : (f '' A).Finite := by
  classical
  obtain ⟨S, hS⟩ := hA
  have hspan : ∀ x, x ∈ A ↔ x ∈ Submodule.span ℤ (S : Set G) := fun x => by
    rw [← hS, ← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup]
  have hmemS : ∀ d : S → ℤ, (∑ s : S, d s • (s : G)) ∈ A := fun d =>
    (hspan _).2 (Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span s.2))
  let rep : (S → Fin N) → G := fun d => ∑ s : S, (((d s : ℕ) : ℤ)) • (s : G)
  refine (Set.finite_range (f ∘ rep)).subset ?_
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_finset'.1 ((hspan a).1 ha)
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have hnn : ∀ s, 0 ≤ c s % (N : ℤ) := fun s => Int.emod_nonneg _ hN'.ne'
  refine ⟨fun s => ⟨(c s % (N : ℤ)).toNat, ?_⟩, ?_⟩
  · have h1 := Int.emod_lt_of_pos (c s) hN'
    have h0 := hnn s
    omega
  · have hdec : a = (∑ s : S, (c s % (N : ℤ)) • (s : G)) + N • ∑ s : S, (c s / (N : ℤ)) • (s : G) := by
      rw [← hc, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← natCast_zsmul, smul_smul, ← add_smul]
      congr 1
      rw [Int.emod_add_mul_ediv]
    have e : rep (fun s => ⟨(c s % (N : ℤ)).toNat, by
        have h1 := Int.emod_lt_of_pos (c s) hN'
        have h0 := hnn s
        omega⟩) = ∑ s : S, (c s % (N : ℤ)) • (s : G) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Int.toNat_of_nonneg (hnn s)]
    show f (rep _) = f a
    rw [e, hdec]
    exact (hf _ (hmemS _) _ (hmemS _)).symm
end GlobalTheory.SW.TensVac
