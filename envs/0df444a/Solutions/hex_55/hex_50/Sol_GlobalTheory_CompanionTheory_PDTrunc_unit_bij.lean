-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PDTrunc.unit_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:07:15.095277+00:00
-- url     : https://prove2.me/submissions/11002f0a-2862-4d51-a048-617eaecd1b08

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ee.hex_ed.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_FilIsSubDPIdeal
import Definitions.hex_64.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FilteredCohomologyRestrictionBijective
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_CompanionTheory_PDTrunc_pdPow_q
import Theorems.hex_65.hex_ef.Thm_GlobalTheory_CompanionTheory_PDTrunc_mem_of_mk
import Theorems.hex_c2.hex_42.Thm_CrystallineSemistableComparison_Pb_incl_fil
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PDTrunc
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {X : Scheme.{0}}
  {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I} {Q Q' : ObjectProperty (Thick (nlFun γ 0 X q κ))}
namespace GlobalTheory.CompanionTheory.PDTrunc
theorem _root_.solution {s : ℕ} (hs : 1 ≤ s) (hq : ∀ T, Q T → Q' (qT T hs)) (h : Q' ≤ Q) (h0 : ∀ T, Q' T → T.pdPow s = ⊥)
    (r r' : ℤ) (hr : r' ≤ s) (T : Q.FullSubcategory) :
    Function.Bijective fun x => ((incl h).sq (incl_fil h r) (incl_fil h r')).τ ((trunc hs hq).obj T)
      (((sq (sFil Q r) (sFil Q r')).map ((truncAdj hs hq h h0).unit.app T)).hom x) := by
  have ht : r'.toNat ≤ s := Int.toNat_le.2 hr
  constructor
  · rintro ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ e
    obtain ⟨y₁, hy₁, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 h₁
    obtain ⟨y₂, hy₂, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 h₂
    have e' := congrArg Subtype.val e
    have e'' : Ideal.Quotient.mk (T.obj.pdPow s) y₁ - Ideal.Quotient.mk (T.obj.pdPow s) y₂ ∈
        (qT T.obj hs).pdPow r'.toNat := Ideal.Quotient.eq.1 e'
    rw [← map_sub] at e''
    exact Subtype.ext (Ideal.Quotient.eq.2 (mem_of_mk T.obj hs ht e''))
  · rintro ⟨u, hu⟩
    obtain ⟨v, hv, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hu
    have hv' : v ∈ (qT T.obj hs).pdPow r.toNat := hv
    rw [pdPow_q] at hv'
    obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hv'
    exact ⟨⟨Ideal.Quotient.mk _ y, Ideal.mem_map_of_mem _ hy⟩, rfl⟩
end GlobalTheory.CompanionTheory.PDTrunc
