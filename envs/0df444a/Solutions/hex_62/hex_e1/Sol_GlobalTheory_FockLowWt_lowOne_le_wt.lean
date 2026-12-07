-- Prove2me | solution 1 for GlobalTheory.FockLowWt.lowOne_le_wt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:51:00.456376+00:00
-- url     : https://prove2.me/submissions/d1095fae-dd90-4ba6-bd35-3b597f63f03e

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_56.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdaptedFrame
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_dd.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterComponentDegreeLowerBound
import Definitions.hex_9b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowIrreducibleEigenspaceSup
import Theorems.hex_8f.hex_df.Thm_GlobalTheory_FockLowWt_monomial_mem_eig
import Theorems.hex_82.hex_e1.Thm_GlobalTheory_FockLowWt_support_unmixed
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.FockLowWt
open MvPolynomial Formalism.BasicNotions.TH
namespace GlobalTheory.FockLowWt
theorem _root_.solution : ∀ (P Q R S : ℕ) (x : ℚ) (k k' : ℕ), x - Formalism.BasicNotions.TH.cPair R S = k →
    x + Formalism.BasicNotions.TH.cPair R S = k' →
    ∀ (r : Fin R) (s : Fin S), GlobalTheory.KFixIrr.lowOne P Q R S x (P * k + Q * k') ≤ ⨆ n : ℕ × ℕ,
      Module.End.eigenspace (Formalism.BasicNotions.TH.fockAct2 P Q R S (Formalism.BasicNotions.TH.Eab (.inl r) (.inl r)))
          (((P : ℂ) - Q) / 2 + n.1) ⊓
      Module.End.eigenspace (Formalism.BasicNotions.TH.fockAct2 P Q R S (Formalism.BasicNotions.TH.Eab (.inr s) (.inr s)))
          (-(((P : ℂ) - Q) / 2) + n.2) := by
  intro P Q R S x k k' hk hk' r s f hf
  rw [← MvPolynomial.support_sum_monomial_coeff f]
  refine Submodule.sum_mem _ fun α hα => ?_
  obtain ⟨h1, h2⟩ := support_unmixed x k k' hk hk' f hf α (mem_support_iff.mp hα)
  have e : (monomial α (coeff α f) : Pol P Q R S) = coeff α f • monomial α 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e]
  refine Submodule.smul_mem _ _ ?_
  exact Submodule.mem_iSup_of_mem
    ((∑ i : Fin P, α (Sum.inl i, Sum.inl r)), (∑ j : Fin Q, α (Sum.inr j, Sum.inr s)))
    (monomial_mem_eig α h1 h2 r s)
end GlobalTheory.FockLowWt
