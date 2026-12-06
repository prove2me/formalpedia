-- Prove2me | solution 2 for GlobalTheory.ThK.Dbl.conjPrime_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:13:36.392409+00:00
-- url     : https://prove2.me/submissions/0e67fdb1-8cf8-43fd-a697-bed98266e40b

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
import Definitions.hex_07.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_Hilbert90AdeleRingTensorQuadratic
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormPrimeIffInertiaDegEqOneAndFiniteRamified
import Definitions.hex_84.hex_e9.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ConstHecke
import Definitions.hex_5b.hex_4f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ConstIdele
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_8a.hex_ff.Thm_GlobalTheory_IdemSupport_eq_or_eq_cP
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_52.hex_fa.Thm_GlobalTheory_UnitaryHeckeBaseChange_eq_or_eq_cP
import Theorems.hex_50.hex_ca.Thm_GlobalTheory_absNorm_prime_iff_inertiaDeg_eq_one_and_finite_ramified


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.UnitaryHeckeBaseChange (toAdele adeleEquiv cP)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.Dbl
theorem _root_.solution (h : IsCMExt F E σ) {w : Pl E} (he : w.asIdeal.ramificationIdx ℤ = 1) (hw : (Ideal.absNorm w.asIdeal).Prime) :
    cP h w ≠ w := fun e => by
  have := w.isPrime
  have : Algebra.IsQuadraticExtension F E := ⟨h.2.2.1⟩
  have hf := ((GlobalTheory.absNorm_prime_iff_inertiaDeg_eq_one_and_finite_ramified E).1 w).1 hw
  have k := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (w.asIdeal.under (𝓞 F)) (𝓞 E) Gal(E/F)
  rw [Ideal.ramificationIdx_tower (w.asIdeal.under (𝓞 F)) w.asIdeal] at he
  rw [Ideal.inertiaDeg_tower (w.asIdeal.under (𝓞 F)) w.asIdeal] at hf
  have s : (w.asIdeal.under (𝓞 F)).primesOver (𝓞 E) = {w.asIdeal} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨w.isPrime, ⟨rfl⟩⟩, fun Q ⟨q1, q2⟩ => ?_⟩
    have q3 : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot (p := w.asIdeal.under (𝓞 F)) (w.under (𝓞 F)).ne_bot Q
    rcases GlobalTheory.UnitaryHeckeBaseChange.eq_or_eq_cP h (P := w) (Q := ⟨Q, q1, q3⟩) (HeightOneSpectrum.ext q2.over.symm) with r | r
    · exact congrArg HeightOneSpectrum.asIdeal r
    · exact congrArg HeightOneSpectrum.asIdeal (r.trans e)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx _ w.asIdeal Gal(E/F), Ideal.inertiaDegIn_eq_inertiaDeg _ w.asIdeal Gal(E/F),
    Nat.eq_one_of_mul_eq_one_left he, Nat.eq_one_of_mul_eq_one_left hf, IsGalois.card_aut_eq_finrank, h.2.2.1, s,
    Set.ncard_singleton] at k
  omega
end GlobalTheory.ThK.Dbl
