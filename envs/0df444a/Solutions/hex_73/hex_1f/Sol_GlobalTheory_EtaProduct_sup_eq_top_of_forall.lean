-- Prove2me | solution 1 for GlobalTheory.EtaProduct.sup_eq_top_of_forall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:57:45.572348+00:00
-- url     : https://prove2.me/submissions/c7cf8017-ce02-48b4-9fc6-dcb0c8500565

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_77.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaEqJacobiSym
import Definitions.hex_48.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitNormOfIsCoprime
import Definitions.hex_f5.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuadraticCharProductFormulaCMHost

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory GlobalTheory.EtaProduct
variable {F : Type} [Field F] [NumberField F]
omit [NumberField F]
namespace GlobalTheory.EtaProduct
theorem _root_.solution {m : 𝓞 F} (hm : m ≠ 0) (D : Ideal (𝓞 F))
    (h : ∀ v : HeightOneSpectrum (𝓞 F), m ∈ v.asIdeal → ¬ D ≤ v.asIdeal) :
    D ⊔ Ideal.span {m} = ⊤ := by
  by_contra hne
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  have hmM : m ∈ M := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self m))
  have hM0 : M ≠ ⊥ := by
    rintro rfl
    exact hm hmM
  exact h ⟨M, hM.isPrime, hM0⟩ hmM (le_sup_left.trans hle)
end GlobalTheory.EtaProduct
