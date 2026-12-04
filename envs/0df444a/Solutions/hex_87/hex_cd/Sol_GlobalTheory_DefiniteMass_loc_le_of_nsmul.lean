-- Prove2me | solution 1 for GlobalTheory.DefiniteMass.loc_le_of_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:42:22.034761+00:00
-- url     : https://prove2.me/submissions/32dd1765-0973-4054-a4be-97165a53238e

import Mathlib
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_3e.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_MassFormulaPositivity
import Definitions.hex_5d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLocalConjugationSelfDualLatticesHost
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
import Definitions.hex_88.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasseNormTheoremQuadraticExtension
import Definitions.hex_7f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsCongrIffTraceFormsIsometricCm
import Definitions.hex_fa.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnramifiedOfIsCMUnram
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.StandardLattice
open scoped Matrix
open GlobalTheory GlobalTheory.DefiniteMass
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.SelfDualGenus GlobalTheory.LocalConjugacy
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
attribute [local instance] IsCMField.starRing
namespace GlobalTheory.DefiniteMass
theorem _root_.solution {V : Type} [AddCommGroup V] [Module (𝓞 E) V] {p : ℕ} (hp : p.Prime)
    {P : Ideal (𝓞 E)} (hP : P.IsMaximal) (hpP : (p : 𝓞 E) ∈ P) {L M : Submodule (𝓞 E) V}
    (h : ∀ x ∈ L, ∃ k : ℕ, ¬ p ∣ k ∧ k • x ∈ M) :
    Formalism.HermitianLatticesTheory.loc (K := E) P L ≤ Formalism.HermitianLatticesTheory.loc (K := E) P M := by
  rintro x ⟨s, hs, hx⟩
  obtain ⟨k, hk, hkx⟩ := h _ hx
  have hkP : (k : 𝓞 E) ∉ P := fun hkP => by
    obtain ⟨a, b, hab⟩ := ((Nat.Prime.coprime_iff_not_dvd hp).2 hk).cast (R := 𝓞 E)
    exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (hab ▸ add_mem (P.mul_mem_left a hpP) (P.mul_mem_left b hkP)))
  have hc : (k : 𝓞 E) ∈ Formalism.HermitianLatticesTheory.hcompl (K := E) P := by
    refine Submonoid.subset_closure ⟨hkP, fun t ht => ?_⟩
    have : t = (k : 𝓞 E) := RingOfIntegers.coe_injective (by rw [ht, map_natCast, star_natCast])
    rwa [this]
  exact ⟨_, mul_mem hc hs, by rwa [mul_smul, Nat.cast_smul_eq_nsmul]⟩
end GlobalTheory.DefiniteMass
