-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.IsWDOf.of_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:23:58.464226+00:00
-- url     : https://prove2.me/submissions/e10ede76-3064-4680-b6da-3b5d8db2878c

import Mathlib
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CharpolyEqOfIsNilpotentSub
import Definitions.hex_01.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationApplyOfWild
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongOfCongOnFixed
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Theorems.hex_70.hex_48.Thm_GlobalTheory_WeilDeligne_IsFrobSS_iso
import Theorems.hex_6b.hex_f1.Thm_GlobalTheory_WeilDeligne_exists_isFrobSS
import Theorems.hex_89.hex_3a.Thm_GlobalTheory_WeilDeligne_semiconj_exp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module IsNilpotent
open GlobalTheory GlobalTheory.WeilDeligne
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] [DecidableEq n]
variable {t : Ine (F := E) A →* Multiplicative ℤ_[l]} {r : G E Ω →* GL n (Qbar l)}
  {N : Matrix n n (Qbar l)} {φ : Weil h} {ι : Qbar l ≃+* ℂ}
  (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal)
include hl
namespace GlobalTheory.WeilDeligne
namespace IsWDOf
theorem _root_.solution {r' : G E Ω →* GL n (Qbar l)} (P : GL n (Qbar l))
    (hP : ∀ g : Weil h, P * r g = r' g * P) {x : WD h} (hx : IsWDOf ι r x) : IsWDOf ι r' x := by
  obtain ⟨t, ht, φ, hφ, N, a, hN, ha, rfl⟩ := hx
  set M : Matrix n n (Qbar l) := P.val * N * P⁻¹.val with hM
  have hM' : P.val * N = M * P.val := by rw [hM, Units.inv_mul_cancel_right]
  have hMn : IsNilpotent M := by
    obtain ⟨k, hk⟩ := hN.1
    exact ⟨k, by rw [hM, Units.conj_pow, hk, mul_zero, zero_mul]⟩
  have he : ∀ s : Qbar l, P.val * exp (s • N) = exp (s • M) * P.val := fun s =>
    semiconj_exp (hN.1.smul s) (hMn.smul s) (by rw [mul_smul_comm, smul_mul_assoc, hM'])
  have hP' : ∀ g : Weil h, P.val * (r g).val = (r' g).val * P.val := fun g =>
    congrArg Units.val (hP g)
  have hN' : IsMonodromy t r' M := by
    obtain ⟨U, hU, H⟩ := hN.2
    refine ⟨hMn, U, hU, fun σ hσ => ?_⟩
    rw [← Units.mul_left_inj P, ← he, ← H σ hσ]
    exact (hP' (ineIncl h σ)).symm
  obtain ⟨b, hb⟩ := hN'.exists_isFrobSS hl ht hφ ι
  obtain ⟨u, hu⟩ := P.isUnit.map (toEndC ι)
  refine ⟨t, ht, φ, hφ, M, b, hN', hb, WD.sound (WDRep.Iso.symm
    (ha.iso hb (LinearMap.GeneralLinearGroup.toLinearEquiv u) (fun g v => ?_) fun v => ?_))⟩
  · show ((u : End ℂ (n → ℂ)) * toEndC ι (wdMat t hφ r N g)) v =
      (toEndC ι (wdMat t hφ r' M g) * (u : End ℂ (n → ℂ))) v
    rw [hu, ← map_mul, ← map_mul, wdMat, wdMat, ← mul_assoc, hP', mul_assoc, he, mul_assoc]
  · show ((u : End ℂ (n → ℂ)) * toEndC ι N) v = (toEndC ι M * (u : End ℂ (n → ℂ))) v
    rw [hu, ← map_mul, hM', map_mul]
end IsWDOf
end GlobalTheory.WeilDeligne
