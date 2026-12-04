-- Prove2me | solution 1 for GlobalTheory.NormOneUnit.conjP_notMem_QE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T14:19:21.188457+00:00
-- url     : https://prove2.me/submissions/4f28f1ff-ee63-4f02-9382-ce19d72331c0

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfCongSet
import Definitions.hex_26.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAfMemIntUIff
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdeleSndSelf
import Definitions.hex_61.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CharacterValueAtT
import Definitions.hex_46.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDivsOfMem
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Theorems.hex_25.hex_44.Thm_GlobalTheory_NormOneUnit_under_eq_iff
import Theorems.hex_ce.hex_18.Thm_GlobalTheory_NormOneUnit_exists_star_ne
import Theorems.hex_7d.hex_ea.Thm_GlobalTheory_NormOneUnit_mem_QE
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1f.hex_f3.Thm_GlobalTheory_CharVal_valuation_conjP
import Theorems.hex_b1.hex_e0.Thm_P2M_GlobalTheory_CharVal_Vp_conjP_conjP__1c1eac323651
import Theorems.hex_ac.hex_08.Thm_P2M_GlobalTheory_CharVal_conjP_conjP__30e8d6e9d4f6
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open Formalism.L2.Host (HChar atFin upF aboveF IsUnitAt ordF)
open GlobalTheory.CharVal (valuation_conjP conjP_conjP')
open GlobalTheory GlobalTheory.NormOneUnit
variable {X : Fields} {Pr : Primes X}
variable {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} (mu : Tup X.F X.E X.K S)
namespace GlobalTheory.NormOneUnit
theorem _root_.solution (hX : X.Ok) (hsel : IsSel X sel) {P : HeightOneSpectrum (𝓞 X.E)}
    (h : P ∈ QE sel (mu : Chr X.F X.E X.K)) : conjPrime₂ P ∉ QE sel (mu : Chr X.F X.E X.K) := by
  intro hc
  obtain ⟨h1, h2⟩ := mem_QE mu hsel h
  obtain ⟨h3, -⟩ := mem_QE mu hsel hc
  have hcx := exists_star_ne hX
  have hu : (conjPrime₂ P).under (𝓞 X.F) = P.under (𝓞 X.F) :=
    (under_eq_iff hX.star_F hX.rankE hcx P (conjPrime₂ P)).mpr (Or.inr rfl)
  have hPP : conjPrime₂ P = P := by rw [← h3, hu, h1]
  obtain ⟨⟨P1, P2, hne, hmap⟩, -, -⟩ := h2
  have key : ∀ Q : HeightOneSpectrum (𝓞 X.E),
      Ideal.map (algebraMap (𝓞 X.F) (𝓞 X.E)) (P.under (𝓞 X.F)).asIdeal ≤ Q.asIdeal → Q = P := by
    intro Q hQ
    have hQu : Q.under (𝓞 X.F) = P.under (𝓞 X.F) := by
      apply HeightOneSpectrum.ext
      exact ((P.under (𝓞 X.F)).isMaximal.eq_of_le (Q.under (𝓞 X.F)).isPrime.ne_top
        (Ideal.map_le_iff_le_comap.mp hQ)).symm
    rcases (under_eq_iff hX.star_F hX.rankE hcx P Q).mp hQu with hq | hq
    · exact hq
    · rw [hq, hPP]
  exact hne ((key P1 (hmap ▸ Ideal.mul_le_inf.trans inf_le_left)).trans (key P2 (hmap ▸ Ideal.mul_le_inf.trans inf_le_right)).symm)
end GlobalTheory.NormOneUnit
