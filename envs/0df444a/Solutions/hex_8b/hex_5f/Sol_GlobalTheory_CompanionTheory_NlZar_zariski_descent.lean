-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NlZar.zariski_descent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:40:22.414523+00:00
-- url     : https://prove2.me/submissions/82cae014-2be8-4fa0-9a01-9afb855a2638

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_9e.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_ZariskiCocycleRefinement
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineSiteZariskiCoveredByAtlas
import Definitions.hex_4e.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InOpenOfThickeningMorphism
import Definitions.hex_51.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechRefinementCohomologyBijective
import Theorems.hex_1d.hex_81.Thm_GlobalTheory_CompanionTheory_NlZar_used_locN
import Theorems.hex_a7.hex_05.Thm_GlobalTheory_CompanionTheory_NlZar_zarCov_of
import Theorems.hex_a1.hex_f4.Thm_GlobalTheory_CompanionTheory_NlZar_locI_fil
import Theorems.hex_0d.hex_a5.Thm_GlobalTheory_CompanionTheory_NlZar_locI_std
import Theorems.hex_2e.hex_f4.Thm_GlobalTheory_CompanionTheory_NlZar_locMod_sq
import Theorems.hex_69.hex_e0.Thm_GlobalTheory_CompanionTheory_NlZar_locMod_o
import Theorems.hex_08.hex_35.Thm_GlobalTheory_CompanionTheory_NlZar_bij_of_upTo
import Theorems.hex_6d.hex_e9.Thm_GlobalTheory_CompanionTheory_NlZar_onto_incl
import Theorems.hex_d5.hex_59.Thm_GlobalTheory_CompanionTheory_NlZar_bij_sq_of
import Theorems.hex_73.hex_f5.Thm_GlobalTheory_CompanionTheory_NlZar_std_res
import Theorems.hex_a9.hex_5f.Thm_CrystallineSemistableComparison_B_ClD_h0
import Theorems.hex_31.hex_4a.Thm_CrystallineSemistableComparison_B_P_zar
import Theorems.hex_c2.hex_42.Thm_CrystallineSemistableComparison_Pb_incl_fil
import Theorems.hex_6f.hex_8a.Thm_CrystallineSemistableComparison_Pb_incl_std
import Theorems.hex_68.hex_54.Thm_GlobalTheory_CompanionTheory_ThickPt_inU_map
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NlZar
namespace GlobalTheory.CompanionTheory.NlZar
theorem _root_.solution : ∀ {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {p : ℕ} {X : Scheme.{0}}
    {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I} (Q₀ : ObjectProperty (Thick (nlFun γ p X q κ))) (hQ : Used Q₀)
    (𝒱 𝒲 : Set X.Opens) (h : St Q₀ 𝒱 ≤ St Q₀ 𝒲) (hc : ∀ W ∈ 𝒲, W ≤ sSup 𝒱) (j : ℕ),
    (∀ r r' : ℤ, Function.Bijective (((incl h).sq (incl_fil h r) (incl_fil h r')).pull j)) ∧
    (∀ (r r' : Option ℤ) (c c' : R), Function.Bijective (((incl h).sq (incl_std h r c) (incl_std h r' c')).pull j)) ∧
    Function.Bijective ((incl h).o.pull j) := by
  intro O R _ _ I γ p X q κ Q₀ hQ 𝒱 𝒲 h hc j
  have hl : ∀ (T : Thick (nlFun γ p X q κ)) (a : T.B), St Q₀ 𝒲 T → St Q₀ 𝒲 (locN T a) := fun T a hT => by
    obtain ⟨h0, W, hW, hU⟩ := hT
    exact ⟨used_locN hQ T a h0, W, hW, GlobalTheory.CompanionTheory.ThickPt.inU_map W (locNHom T a) hU⟩
  have key : ∀ (F : (St Q₀ 𝒲).FullSubcategory ⥤ ModuleCat.{0} R),
      (∀ (T' : (St Q₀ 𝒲).FullSubcategory) {m : ℕ} (f : Fin m → T'.obj.B), Ideal.span (Set.range f) = ⊤ →
        Nonempty (CrystallineSemistableComparison.B.LocMod F T' (fun S => locO hl T' (∏ k ∈ S, f k)) (fun S => locOHom hl T' (∏ k ∈ S, f k)))) →
      Function.Bijective ((CrystallineSemistableComparison.CH.Mor.restrict F (ObjectProperty.ιOfLE h)).pull j) := fun F hF =>
    bij_of_upTo _ (CrystallineSemistableComparison.B.P.zar F _ (ObjectProperty.ιOfLE h) (onto_incl h) (zarCov_of 𝒱 𝒲 hc hl F hF) j j le_rfl)
  refine ⟨fun r r' => ?_, fun r r' c c' => ?_, ?_⟩
  · exact bij_sq_of h _ _ _ _ rfl rfl _ _ j (key _ fun T' _ f hf => locMod_sq (locI_fil r) (locI_fil r') T' f hf)
  · exact bij_sq_of h (stdI _ r c) (stdI _ r' c') _ _ (std_res h r c) (std_res h r' c') _ _ j
      (key _ fun T' _ f hf => locMod_sq (locI_std r c) (locI_std r' c') T' f hf)
  · exact key (CH.modF (sP (St Q₀ 𝒲)).A) fun T' _ f hf => locMod_o T' f hf
end GlobalTheory.CompanionTheory.NlZar
