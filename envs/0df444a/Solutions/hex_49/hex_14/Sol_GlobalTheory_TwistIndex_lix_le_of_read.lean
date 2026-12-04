-- Prove2me | solution 1 for GlobalTheory.TwistIndex.lix_le_of_read
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:39:18.397878+00:00
-- url     : https://prove2.me/submissions/ede70f75-70b8-489e-9484-5433b893c454

import Mathlib
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_ae.hex_b5.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_PlaceBelowAllPowers
import Definitions.hex_0d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodPartMemBasisSeries
import Definitions.hex_07.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenRBaseChangeSubquotient
import Definitions.hex_8b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCommensurableOfIsLatIn
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_4d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeafTW1OfAllConjugatesGood
import Theorems.hex_f3.hex_3e.Thm_GlobalTheory_TwistIndex_relLength_read
import Theorems.hex_ac.hex_44.Thm_GlobalTheory_TwistIndex_addVal_plc
import Theorems.hex_4f.hex_93.Thm_GlobalTheory_TwistIndex_lix_eq_signedLength
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_92.hex_60.Thm_Formalism_EigenvalueLevelCeiling_one_le_ramw
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_6f.hex_5e.Thm_Formalism_L2_Col_atW_fg
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3a.hex_2a.Thm_GlobalTheory_LengthCommensurable_signedLength_eq_add
import Theorems.hex_82.hex_8d.Thm_GlobalTheory_relLength_ne_top_of_isLatIn
import Theorems.hex_55.hex_72.Thm_GlobalTheory_sIdx_eq_signedLength_div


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
open GlobalTheory GlobalTheory.TwistIndex
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.L2.Col Formalism.EigenvalueLevelCeiling
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
  {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] {emb : K →+* FractionRing O'}
variable {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  {W : Type} [AddCommGroup W] [Module (FractionRing O') W] [Module O' W] [IsScalarTower O' (FractionRing O') W]
variable [StarRing K]
namespace GlobalTheory.TwistIndex
theorem _root_.solution (h : Induces emb v) (rd : V →ₛₗ[emb] W) {ι : Type} [Fintype ι] (b : Module.Basis ι K V)
    (hli : LinearIndependent (FractionRing O') fun a => rd (b a)) {Z : Submodule K V} {M Θ X : Submodule (𝓞 K) V}
    (hM : IsLatIn Z M) (hΘ : IsLatIn Z Θ)
    (hc : LengthCommensurable (Submodule.span O' (rd '' Θ)) (Submodule.span O' (rd '' X))) {ε : ℝ}
    (hs : Formalism.MainNotions.IntegralHeckeForms.sIdx (plc v) (Submodule.span O' (rd '' Θ)) (Submodule.span O' (rd '' X)) ≤ ε) :
    (lix v M X : ℝ) ≤ (lix v M Θ : ℝ) + (ramw v : ℝ) * ε := by
  obtain ⟨e, he, hv, hl⟩ := relLength_read h rd b hli
  have key : ∀ {A B : Submodule (𝓞 K) V}, IsLatIn Z A → IsLatIn Z B → relLength (atW v A) (atW v B) ≠ ⊤ := by
    intro A B hA hB
    refine relLength_ne_top_of_isLatIn (V := atW v A ⊔ atW v B) ⟨atW_fg v hA.1, le_sup_left, fun x hx => ?_⟩
      ⟨atW_fg v hB.1, le_sup_right, fun x hx => ?_⟩
    all_goals
      have hx' : x ∈ Z := by
        refine (sup_le ?_ ?_ : _ ≤ Z.restrictScalars (Ow v)) hx
        · exact Submodule.span_le.2 fun y hy => hA.2.le (Submodule.subset_span hy)
        · exact Submodule.span_le.2 fun y hy => hB.2.le (Submodule.subset_span hy)
    · rw [← hA.2] at hx'
      obtain ⟨c, hc⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors (Ow v)) K _ x hx'
      exact ⟨c, nonZeroDivisors.coe_ne_zero c, hc⟩
    · rw [← hB.2] at hx'
      obtain ⟨c, hc⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors (Ow v)) K _ x hx'
      exact ⟨c, nonZeroDivisors.coe_ne_zero c, hc⟩
  have e0 : (e : ℕ∞) ≠ 0 := by exact_mod_cast he.ne'
  have hfin : ∀ {A B : Submodule (𝓞 K) V},
      relLength (Submodule.span O' (rd '' A)) (Submodule.span O' (rd '' B)) ≠ ⊤ → relLength (atW v A) (atW v B) ≠ ⊤ := by
    intro A B h1 h2
    rw [hl, show lenW v A B = ⊤ from h2, ENat.top_mul e0] at h1
    exact h1 rfl
  have c1 : LengthCommensurable (atW v M) (atW v Θ) := ⟨key hM hΘ, key hΘ hM⟩
  have c2 : LengthCommensurable (atW v Θ) (atW v X) := ⟨hfin hc.1, hfin hc.2⟩
  have hr : (0 : ℝ) < ramw v := by exact_mod_cast lt_of_lt_of_le zero_lt_one (one_le_ramw v)
  have hp : (((IsDiscreteValuationRing.addVal (Ow v) ((plc v : ℕ) : Ow v)).toNat : ℕ) : ℝ) = ramw v := by
    exact_mod_cast addVal_plc v
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have h3 : signedLength (Submodule.span O' (rd '' Θ)) (Submodule.span O' (rd '' X)) =
      signedLength (atW v Θ) (atW v X) * e := by
    rw [signedLength, hl, hl, ENat.toNat_mul, ENat.toNat_mul, ENat.toNat_natCast, signedLength, _root_.sub_mul]
    push_cast
    rfl
  rw [sIdx_eq_signedLength_div, h3, hv, ENat.toNat_mul, ENat.toNat_natCast, Nat.cast_mul, hp, Int.cast_mul, Int.cast_natCast,
    mul_div_mul_right _ _ he'.ne', div_le_iff₀ hr] at hs
  rw [lix_eq_signedLength, lix_eq_signedLength, c1.signedLength_eq_add c2]
  push_cast
  linarith
end GlobalTheory.TwistIndex
