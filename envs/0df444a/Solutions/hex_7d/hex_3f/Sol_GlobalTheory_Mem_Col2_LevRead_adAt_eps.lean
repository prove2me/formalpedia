-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.LevRead.adAt_eps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:20:31.067834+00:00
-- url     : https://prove2.me/submissions/2ea46541-91c7-4020-936d-b159a2e69b0c

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_37.hex_3b.Thm_Formalism_UG_P_afsplitI_self
import Theorems.hex_60.hex_25.Thm_GlobalTheory_AdeleBaseChange_exists_finiteAdele_baseChange_equiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Formalism.UG Formalism.UG.P Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.LevRead
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.Mem.Col2.LevRead
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) : adAt F P (afsplitEps E (P.under (𝓞 F))) = 1 := by
  have h1 : ∀ n : ℕ, Valued.v (afIso F E (1 ⊗ₜ[F] afsplitI (P.under (𝓞 F)) 1) P - algebraMap E _ (algebraMap F E 1)) ≤
      WithZero.exp (-(n : ℤ)) :=
    fun n => (GlobalTheory.AdeleBaseChange.exists_finiteAdele_baseChange_equiv F E).choose_spec.2.2.2 _ 1 P n
      (by rw [afsplitI_self, map_one, sub_self, map_zero]; exact zero_le')
  rw [map_one (algebraMap F E), map_one (algebraMap E (P.adicCompletion E))] at h1
  change afIso F E (1 ⊗ₜ[F] afsplitI (P.under (𝓞 F)) 1) P = 1
  by_contra hne
  have h0 : Valued.v (afIso F E (1 ⊗ₜ[F] afsplitI (P.under (𝓞 F)) 1) P - 1) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact sub_ne_zero.2 hne
  have h2 := h1 (1 - WithZero.log (Valued.v (afIso F E (1 ⊗ₜ[F] afsplitI (P.under (𝓞 F)) 1) P - 1))).toNat
  conv_lhs at h2 => rw [← WithZero.exp_log h0]
  rw [WithZero.exp_le_exp] at h2
  omega
end GlobalTheory.Mem.Col2.LevRead
