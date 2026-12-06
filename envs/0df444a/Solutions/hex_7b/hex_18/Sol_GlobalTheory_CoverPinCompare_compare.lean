-- Prove2me | solution 1 for GlobalTheory.CoverPinCompare.compare
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:34:52.738428+00:00
-- url     : https://prove2.me/submissions/757c891a-73bc-4d18-9803-78713bb6dd51

import Mathlib
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_df.hex_e2.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_RayContainment
import Definitions.hex_0e.hex_47.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_AdmissibleSmulIffOfCoprime
import Definitions.hex_e0.hex_71.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsNotIntegralLie
import Definitions.hex_5a.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ShortSpanUnitOfExactValues
import Definitions.hex_95.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDeltaDatumHigherLevel
import Definitions.hex_79.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ValuesAlgIffValuesUnitOfNe
import Definitions.hex_e2.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjectiveOfLaws
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEquivOfSumEq
import Definitions.hex_ca.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCovPinNotIsXiDet
import Theorems.hex_a8.hex_cc.Thm_GlobalTheory_CoverPinCompare_coverPin_iff
import Theorems.hex_2e.hex_e3.Thm_GlobalTheory_CoverPinCompare_coverPin_iff_covPin
import Theorems.hex_79.hex_85.Thm_GlobalTheory_CoverPinCompare_coversExistOne_iff
import Theorems.hex_b5.hex_c4.Thm_GlobalTheory_CoverPinCompare_coversExistOne_of
import Theorems.hex_4b.hex_75.Thm_GlobalTheory_CoverPinCompare_exists_covPin_depth_one
import Theorems.hex_65.hex_51.Thm_GlobalTheory_CoverPinCompare_exists_covPin_not_isXiDet
import Theorems.hex_33.hex_1e.Thm_GlobalTheory_CoverPinCompare_exists_iff
import Theorems.hex_04.hex_72.Thm_GlobalTheory_CoverPinCompare_guard_of_isLev
import Theorems.hex_a4.hex_88.Thm_GlobalTheory_CoverPinCompare_isXiDet_unique
import Theorems.hex_c4.hex_7b.Thm_GlobalTheory_CoverPinCompare_level_eq_one
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoverPinCompare
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.RayContainment
open GlobalTheory.ClsVal.Cmp (OverBase overBase_of_ne eq_incl coe_incl spMap_comp')
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ}
theorem solution [StarRing (𝓞 E)] (hs : ∀ a : 𝓞 E, star a = H.bar a) (Xo : Moduli Dw l) (c : Coeff l) (n : ℕ)
    (σ : c.F →+* ℂ) :
    (∀ (Tup : Type) (Q : Tup → Finset (Ideal (𝓞 E))) (xi : Tup → (Ideal (𝓞 E) →*₀ c.F)) (I : Tup → Ideal (𝓞 E)),
      Odd (Dw.p + Dw.q) → l.A = 1 → (∀ t, IsTwist H (Q t) (xi t) ∧ Nat.Coprime (primeUnder (Q t)) l.M) →
      (∀ dδ : Tup → DeltaDat Xo c n, (∀ t, IsPinnedCover₂ (dδ t) σ (Q t) (xi t) (I t)) ↔
        CovPin Xo c dδ ∧ ∀ t, (dδ t).pd = primeUnder (Q t) ∧ (dδ t).I = I t ∧
          XiValues (dδ t) σ (modulus H (Q t)) (xi t) ∧ (dδ t).φδ = fun _ => 1) ∧
      ((∃ dδ : Tup → DeltaDat Xo c n, ∀ t, IsPinnedCover₂ (dδ t) σ (Q t) (xi t) (I t)) ↔
        ∃ dδ : Tup → DeltaDat Xo c n, CovPin Xo c dδ ∧ ∀ t, (dδ t).pd = primeUnder (Q t) ∧ (dδ t).I = I t ∧
          XiValues (dδ t) σ (modulus H (Q t)) (xi t))) ∧
    (∀ (d : DeltaDat Xo c n) (Q : Finset (Ideal (𝓞 E))) (xi : Ideal (𝓞 E) →*₀ c.F) (I : Ideal (𝓞 E)),
      1 ≤ Dw.p + Dw.q → IsTwist H Q xi → ((Nat.Coprime (primeUnder Q) l.M ∧ IsPinnedCover₂ d σ Q xi I) ↔
        (d.IsLev ∧ d.l₂.A = l.A ∧ OverBase d ∧ ∃ _ : StarRing (𝓞 E), IsNab d.Xo₂ d.c₂ d.nab₂) ∧
          d.pd = primeUnder Q ∧ d.I = I ∧ XiValues d σ (modulus H Q) xi ∧ d.φδ = fun _ => 1)) ∧
    (∀ d : DeltaDat Xo c n, CovPin Xo c (fun _ : Unit => d) → l.A = 1 ∧
      IsHalf H d.pd d.I ∧ Nat.Coprime d.pd l.M ∧ zeta (Nat.lcm (l.M * d.pd) l.A) ∈ c.F) ∧
    (∀ (d : DeltaDat Xo c n) (𝔣 : Ideal (𝓞 E)) (xi : Ideal (𝓞 E) →*₀ c.F), IsXiDet d σ 𝔣 xi →
      ∀ f : Rul d.Xo₂ d.c₂, IsXiDet { d with cδ := f } σ 𝔣 xi → f = d.cδ) ∧
    (∀ d : DeltaDat Xo c n, CovPin Xo c (fun _ : Unit => d) → ∀ (𝔣 : Ideal (𝓞 E)) (xi : Ideal (𝓞 E) →*₀ c.F),
      ∃ f : Rul d.Xo₂ d.c₂, CovPin Xo c (fun _ : Unit => { d with cδ := f }) ∧
        ¬ XiValues { d with cδ := f } σ 𝔣 xi) ∧
    (1 ≤ Dw.p + Dw.q → l.A = 1 → ∃ d : DeltaDat Xo c n, CovPin Xo c (fun _ : Unit => d) ∧
      ∀ Q : Finset (Ideal (𝓞 E)), IsPlaceSet H Q → Q.Nonempty → d.pd ≠ primeUnder Q) ∧
    (CoversExist → CoversExistOne) ∧ (CoversExistOne ↔ CoversExistOverPin) := by
  exact ⟨fun _ Q xi I ho hA hg => ⟨coverPin_iff_covPin σ Q xi I hs ho hA hg, exists_iff σ Q xi I hs ho hA hg⟩,
    fun d _ _ I hr hxi => coverPin_iff hs hr d σ hxi I,
    fun _ h => ⟨level_eq_one h, guard_of_isLev (h ()).1 ((h ()).2.1.trans (level_eq_one h).symm)⟩,
    fun _ _ _ h => isXiDet_unique h, fun d h => exists_covPin_not_isXiDet d h σ, exists_covPin_depth_one,
    coversExistOne_of, coversExistOne_iff⟩
