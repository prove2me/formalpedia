-- Prove2me | solution 1 for GlobalTheory.GO.PlWitt.Good.exists_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T04:09:30.705472+00:00
-- url     : https://prove2.me/submissions/3435e7bd-0c3f-473e-8c65-391cf3e4697d

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_76.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FractionRingFrobeniusAlgebraMap
import Definitions.hex_53.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDvrExtensionEmbedding
import Definitions.hex_b5.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFieldsOkEleven
import Definitions.hex_d4.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlTieOfInertCore
import Theorems.hex_e7.hex_60.Thm_GlobalTheory_GO_PlWitt_exists_intHom
import Theorems.hex_6e.hex_14.Thm_GlobalTheory_GO_PlWitt_eq_of_cong
import Theorems.hex_6e.hex_0f.Thm_GlobalTheory_GO_PlWitt_exists_frob_pow
import Theorems.hex_cc.hex_5f.Thm_GlobalTheory_GO_PlWitt_fr_pow
import Theorems.hex_d6.hex_a1.Thm_GlobalTheory_GO_PlWitt_ov_iff
import Theorems.hex_a0.hex_1d.Thm_GlobalTheory_GO_PlWitt_exists_res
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
variable {Q : HeightOneSpectrum (𝓞 E)} {i : E →+* Qn p n}
variable {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf] [IsFractionRing O Kf]
variable {ι : Qn p n →+* Kf} {j : Wn p n →+* O}
namespace GlobalTheory.GO.PlWitt
namespace Good
theorem _root_.solution [Algebra.IsUnramifiedAt ℤ Q.asIdeal] (h : Good Q i) (hn : n ≠ 0) (hO : (p : O) ∈ maximalIdeal O)
    (hι : ∀ x, ι (algebraMap _ _ x) = algebraMap O Kf (j x)) {ψ : E →+* Kf} (hψ : Ov O ψ Q) :
    ∃ s < n, ∀ x, ψ x = ι ((Fr p n ^ s) (i x)) := by
  obtain ⟨g, hg, hs, hk⟩ := h
  obtain ⟨a, ha⟩ := exists_res hO j
  obtain ⟨f, hf⟩ := exists_intHom (O := O) ψ
  have hQ := (ov_iff hf).1 hψ
  let b : GaloisField p n →+* ResidueField O :=
    RingHom.liftOfSurjective (WittVector.constantCoeff.comp g) hs ⟨(residue O).comp f, fun x hx => by
      rw [RingHom.mem_ker, RingHom.comp_apply, residue_eq_zero_iff, ← hQ, hk]; exact hx⟩
  have hb : ∀ x, b (WittVector.constantCoeff (g x)) = residue O (f x) :=
    fun x => RingHom.liftOfRightInverse_comp_apply (WittVector.constantCoeff.comp g) _ _ _ x
  obtain ⟨s, hsn, e⟩ := exists_frob_pow p n hn a b
  let ψ' : E →+* Kf := ι.comp ((Fr p n ^ s).toRingHom.comp i)
  obtain ⟨f', hf'⟩ := exists_intHom (O := O) ψ'
  have : f = f' := eq_of_cong Q f f' hQ fun x => by
    obtain ⟨y, hy, hy'⟩ := fr_pow s (g x)
    have h1 : f' x = j y := IsFractionRing.injective O Kf (by
      rw [hf', ← hι, ← hy, ← hg]; rfl)
    rw [← hb, e, h1, ← ha, hy']
  have h2 : ψ = ψ' := IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 E)) (RingHom.ext fun x =>
    (hf x).symm.trans (this ▸ hf' x))
  exact ⟨s, hsn, fun x => RingHom.congr_fun h2 x⟩
end Good
end GlobalTheory.GO.PlWitt
