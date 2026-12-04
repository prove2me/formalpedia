-- Prove2me | solution 1 for GlobalTheory.Mem.DatHecke.not_mem_vGs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:29:56.229503+00:00
-- url     : https://prove2.me/submissions/99a274e6-6af7-47a2-88aa-c5844f1fe22e

import Mathlib
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_e4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjugateEmbApply
import Definitions.hex_16.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdAbsNormDivsDvd
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_73.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHeckeCharTrivOnRealSubfieldInfinityType
import Definitions.hex_6f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostEtaTildeCharacterExists
import Definitions.hex_5c.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicHeckeCharValuesInNumberFieldStatement
import Definitions.hex_e7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharactersPrescribedValuesStatement
import Definitions.hex_c6.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteBaseDataAdmissibleStatement
import Definitions.hex_22.hex_c1.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_MuProdtameeqone
import Definitions.hex_41.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonField
import Theorems.hex_9c.hex_84.Thm_GlobalTheory_Mem_DatHecke_mem_vG
import Theorems.hex_37.hex_a5.Thm_GlobalTheory_Mem_DatHecke_mem_vGs
import Theorems.hex_f1.hex_f9.Thm_GlobalTheory_Mem_DatHecke_g_mem_of_mem_vG
import Theorems.hex_d9.hex_e1.Thm_GlobalTheory_Mem_DatHecke_not_mem_both

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.HF
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DatHecke
open Formalism.L2.Host (HChar embPsi)
open GlobalTheory.Mem.Chr (ConjPl CMData)
variable {X : Fields} {Pr : Primes X}
namespace GlobalTheory.Mem.DatHecke
theorem _root_.solution (h : Pr.Ok) {i : Fin 2} {w : HeightOneSpectrum (𝓞 X.E)} (hw : Pr.piG i ∈ w.asIdeal) :
    w ∉ Pr.vGs := by
  intro hw'
  obtain ⟨k, hk⟩ := (mem_vGs w).1 hw'
  by_cases hik : i = k
  · subst hik
    exact not_mem_both (h.piG_cop i) hw ((mem_vG h i w).1 hk)
  · have hg : Pr.g i ≠ Pr.g k := by
      fin_cases i <;> fin_cases k
      · exact absurd rfl hik
      · exact h.g_ne
      · exact h.g_ne.symm
      · exact absurd rfl hik
    have hc : IsCoprime ((Pr.g i : ℕ) : 𝓞 X.E) ((Pr.g k : ℕ) : 𝓞 X.E) :=
      Nat.Coprime.cast ((Nat.coprime_primes (h.g_prime i) (h.g_prime k)).2 hg)
    refine not_mem_both hc ?_ (g_mem_of_mem_vG h hk)
    rw [← h.piG_norm i]
    exact w.asIdeal.mul_mem_right _ hw
end GlobalTheory.Mem.DatHecke
