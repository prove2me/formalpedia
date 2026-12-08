-- Prove2me | solution 1 for GlobalTheory.IwaPlace.FreeAt.idem_mul_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T03:59:26.003498+00:00
-- url     : https://prove2.me/submissions/6ddc8b9e-0aab-44e9-abc9-19ebaa867e31

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_e6.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsPrincipalIdealRingSemiLoc
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_c0.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegralBasisOfLatticeAtPlaceStable
import Theorems.hex_d3.hex_50.Thm_GlobalTheory_IwaPlace_FreeAt_idem_mul_incA
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace
open GlobalTheory.FinPlLoc
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.IwaPlace GlobalTheory.IwaPlace.FreeAt
variable {D : D7}
namespace GlobalTheory.IwaPlace.FreeAt
theorem _root_.solution (v : Pl D) (c : 𝓞 D.host.F) (hc : c ∉ v.asIdeal) :
    idem D (· = v) * incA D (algebraMap D.host.F D.host.E (c : D.host.F))⁻¹ ∈ intAt D (· = v) := by
  refine ⟨Ideal.mul_mem_right _ _ (idem_mem_idAt _), ?_⟩
  rw [idem_mul_incA, finPart_pair, ← map_inv₀, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul]
  refine AddSubgroup.subset_closure ⟨_, fun w => ?_, 1, rfl⟩
  rw [map_smul, evalV_ePl]
  split_ifs with h
  · subst h
    rw [← Algebra.algebraMap_eq_smul_one, HeightOneSpectrum.mem_adicCompletionIntegers]
    have h1 : w.valuation D.host.F (c : D.host.F) = 1 := by
      refine le_antisymm (w.valuation_le_one c) (not_lt.1 fun h => hc ?_)
      exact (w.valuation_lt_one_iff_mem (K := D.host.F) c).1 h
    have h2 := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w ((c : D.host.F)⁻¹)
    rw [map_inv₀ (w.valuation D.host.F), h1, inv_one] at h2
    exact h2.le
  · rw [smul_zero]
    exact zero_mem _
end GlobalTheory.IwaPlace.FreeAt
