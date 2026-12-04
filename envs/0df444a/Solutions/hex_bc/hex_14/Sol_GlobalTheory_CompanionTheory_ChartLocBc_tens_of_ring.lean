-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChartLocBc.tens_of_ring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:28:53.77868+00:00
-- url     : https://prove2.me/submissions/587667f9-efbc-4975-a9e6-1aa6d8264760

import Mathlib
import Definitions.hex_c7.hex_0f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PeriodBaseChange_OB
import Definitions.hex_a1.hex_9f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_AdmissibleMap
import Definitions.hex_c1.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ToH0BijectiveOfInitial
import Definitions.hex_57.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsGood
import Definitions.hex_39.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartBcOfNe
import Definitions.hex_f3.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmorFrFrame
import Definitions.hex_79.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatOfEtalePoly
import Definitions.hex_9d.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerEnvelopeUniversal
import Definitions.hex_db.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerEnvelopeExpansion
import Definitions.hex_30.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedEnvelopeFiltrationQuotient
import Definitions.hex_e3.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StdSomeZero
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
import Theorems.hex_35.hex_3f.Thm_GlobalTheory_CompanionTheory_GrpMain_Res_congr
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CrystallineSemistableComparison.Pb.Cut.frame_shift_domain
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartLocBc
namespace GlobalTheory.CompanionTheory.ChartLocBc
theorem _root_.solution {R R' : Type} [CommRing R] [CommRing R'] (A₁ A₂ : Algebra R R') (hA : A₁ = A₂)
    {M M' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] {B B' : Type} [CommRing B] [CommRing B']
    [Algebra R B] (u : B ≃ₗ[R] M) (v : B' ≃+ M') (i : R' →+* B') (φ : B →+* B')
    (t : letI := A₁; R' ⊗[R] B ≃+* B') (h1 : letI := A₁; ∀ r, t (r ⊗ₜ 1) = i r)
    (h2 : letI := A₁; ∀ x, t (1 ⊗ₜ x) = φ x) (f : Unit → R' → M → M')
    (hf : ∀ n y, f () n (u y) = v (i n * φ y)) :
    letI := A₂; Tens R (N := fun _ : Unit => R') (M := fun _ => M) (M' := M') f := by
  subst hA
  letI := A₁
  let w : R' ⊗[R] M ≃+ M' :=
    ((TensorProduct.congr (LinearEquiv.refl R R') u.symm).toAddEquiv.trans t.toAddEquiv).trans v
  refine ⟨(LinearEquiv.funUnique Unit R (R' ⊗[R] M)).toAddEquiv.trans w, ?_⟩
  rintro ⟨⟩ n x
  obtain ⟨y, rfl⟩ := u.surjective x
  have e : t (n ⊗ₜ y) = i n * φ y := by
    have : n ⊗ₜ[R] y = (n ⊗ₜ[R] (1 : B)) * ((1 : R') ⊗ₜ[R] y) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [this, map_mul, h1, h2]
  rw [hf, ← e]
  simp [w]
end GlobalTheory.CompanionTheory.ChartLocBc
