-- Prove2me | solution 1 for GlobalTheory.RealMult.QUniq.eq_of_loc_away
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T11:20:36.387948+00:00
-- url     : https://prove2.me/submissions/68d345ce-d778-4b2b-9739-5907fc6ecbdc

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_e6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RTensorEqZeroOfRestrictAffineInf
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefSpecMap
import Definitions.hex_43.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSectionOfCoefficientSpecStatement
import Definitions.hex_bf.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantGeneratorLocallyExistsStatement
import Definitions.hex_b9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientSpecRestrictionCompatibleStatement
import Definitions.hex_41.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RuleEqOfAgreeRapoportOfLevel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RealMult GlobalTheory.RealMult.QUniq
theorem _root_.solution (R : Type) [CommRing R] (f : PrimeSpectrum R → R) (hf : ∀ p, f p ∉ p.asIdeal)
    (x y : R) (h : ∀ p, algebraMap R (Localization.Away (f p)) x = algebraMap R (Localization.Away (f p)) y) :
    x = y := by
  rw [← sub_eq_zero]
  by_contra hd
  have hann : Submodule.annihilator (R ∙ (x - y)) ≠ ⊤ := by
    intro htop
    apply hd
    have : (1 : R) ∈ Submodule.annihilator (R ∙ (x - y)) := htop ▸ Submodule.mem_top
    rw [Submodule.mem_annihilator_span_singleton, one_smul] at this
    exact this
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hann
  have hfd := h ⟨M, hM.isPrime⟩
  have hf := hf ⟨M, hM.isPrime⟩
  rw [IsLocalization.eq_iff_exists (Submonoid.powers (f ⟨M, hM.isPrime⟩))] at hfd
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := hfd
  apply hf
  apply (hM.isPrime).mem_of_pow_mem n
  apply hle
  rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul, mul_sub]
  simp only at hn
  rw [hn, sub_self]
