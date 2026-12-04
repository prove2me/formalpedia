-- Prove2me | solution 1 for GlobalTheory.GO.PlWitt.exists_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:45:44.830928+00:00
-- url     : https://prove2.me/submissions/e9b89043-3e27-49fa-b544-5856ab3bd132

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_76.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FractionRingFrobeniusAlgebraMap
import Definitions.hex_53.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDvrExtensionEmbedding
import Definitions.hex_b5.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFieldsOkEleven
import Definitions.hex_d4.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlTieOfInertCore
import Theorems.hex_62.hex_c1.Thm_GlobalTheory_GO_PlWitt_exists_wittHom
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsLocalRing Formalism.MainNotions.G Formalism.L2.Col Formalism.BasicNotions
set_option linter.style.haveILetI false
noncomputable section
open GlobalTheory GlobalTheory.GO GlobalTheory.GO.PlWitt
variable {E : Type} [Field E] [NumberField E] (p : ℕ) [hp : Fact p.Prime]
variable {p} {n : ℕ}
namespace GlobalTheory.GO.PlWitt
theorem _root_.solution (Q : HeightOneSpectrum (𝓞 E)) (hQ : (p : 𝓞 E) ∈ Q.asIdeal) [Algebra.IsUnramifiedAt ℤ Q.asIdeal] :
    ∃ (n : ℕ) (i : E →+* Qn p n), n ≠ 0 ∧ Good Q i := by
  obtain ⟨n, g, hn, hs, hk⟩ := exists_wittHom p Q hQ
  have hg : Function.Injective g := by
    rw [RingHom.injective_iff_ker_eq_bot]
    by_contra h
    have hm := (RingHom.ker_isPrime g).isMaximal h
    have := hm.eq_of_le Q.isPrime.ne_top fun x hx => (hk x).2 (by rw [(RingHom.mem_ker).1 hx, map_zero])
    rw [← this, RingHom.mem_ker, map_natCast] at hQ
    exact (WittVector.irreducible p (k := GaloisField p n)).ne_zero hQ
  have hg' : Function.Injective ((algebraMap (Wn p n) (Qn p n)).comp g) := (IsFractionRing.injective _ _).comp hg
  exact ⟨n, IsFractionRing.lift hg', hn, g, fun x => IsFractionRing.lift_algebraMap hg' x, hs, hk⟩
end GlobalTheory.GO.PlWitt
