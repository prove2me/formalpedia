-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.thickening_firstChern_existsUnique
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:53:19.080694+00:00
-- url     : https://prove2.me/submissions/6bbf15c8-d856-43a6-a338-0eba87869ad1

import Mathlib
import Definitions.hex_04.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RedKillsToSome
import Definitions.hex_99.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoefficientReductionFirstChernClassTateTwist
import Definitions.hex_5f.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueIsFirstChernTorsionFree
import Definitions.hex_62.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullRetype
import Definitions.hex_33.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFirstChernThickeningMuBOfIsFirstChernDeRham
import Definitions.hex_25.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullSqLePullToSq
import Definitions.hex_a3.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FirstChernPullback
import Definitions.hex_e5.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClsEqOfEq
import Definitions.hex_2e.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RedMorCupOne
import Definitions.hex_4a.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RedTrans
import Definitions.hex_14.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RedMCup
import Definitions.hex_62.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullUnitClass
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_2b.hex_5d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_IsFirstChernThickening
import Definitions.hex_dd.hex_8f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_CoefficientReductionFirstChernClassTateTwist
import Theorems.hex_c3.hex_00.Thm_GlobalTheory_CompanionTheory_CrystallineFirstChernTorsionFree_dpow_vanish
import Theorems.hex_70.hex_d4.Thm_GlobalTheory_CompanionTheory_CrystallineFirstChernTorsionFree_lifts_of_mem
import Theorems.hex_4e.hex_02.Thm_GlobalTheory_T_cech_refinement_cohomology_bijective
import Theorems.hex_e8.hex_db.Thm_GlobalTheory_T_crystalline_cocycle_closed
import Theorems.hex_23.hex_d2.Thm_GlobalTheory_T_exists_crystalline_lift
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false
set_option linter.unusedVariables false

section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace GlobalTheory.CompanionTheory.CrystallineFirstChernTorsionFree
theorem existsUnique_isFirstChernTorsionFree : ∀ {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {I : Ideal A} (γ : DividedPowers I) {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of O)) (l s : ℕ) (D : E.LineData X), sSup (𝒱D D) = ⊤ → ∃! z, IsFirstChernThickening (TS γ q l s {⊤}) D s z := by
  intro O A _ _ _ I γ X q l s D hD
  have hle : St (TF l s) (𝒱D D) ≤ TS γ q l s {⊤} := fun T h => ⟨h.1, ⊤, rfl, fun _ _ => trivial⟩
  have hU : Used (TF l s : ObjectProperty (Thick (nlFun γ 0 X q (κA O I)))) := Or.inl ⟨rfl, l, s, rfl⟩
  have hb := (GlobalTheory.T.cech_refinement_cohomology_bijective (TF l s) hU (𝒱D D) {⊤} hle (by rintro W rfl; rw [hD]) 2).2.2
  let Q : ObjectProperty (Thick (nlFun γ 0 X q (κA O I))) := TS γ q l s {⊤}
  let Q' : ObjectProperty (Thick (nlFun γ 0 X q (κA O I))) := St (TF l s) (𝒱D D)
  let G₀ : Q'.FullSubcategory ⥤ Thick ((B.schFn q).cr (nlBase A I γ 0) rfl (κA O I)) := Q'.ι
  obtain ⟨Λ₀⟩ := GlobalTheory.T.exists_crystalline_lift (q := q) (b := nlBase A I γ 0) (ht := rfl) (κ := κA O I) G₀ D
    (fun T => lifts_of_mem D T.obj T.property.2)
  have hz₀ := (GlobalTheory.T.crystalline_cocycle_closed G₀ D (RingHom.id A) s (fun T k hk x hx => dpow_vanish T.property.1 k hk x hx)).1 Λ₀
  obtain ⟨x, hx⟩ := hb.2 ((CH.cx _).cls _ hz₀)
  refine ⟨x, ?_, ?_⟩
  · intro C _ G hG Λ₁
    let G₁ : C ⥤ Thick ((B.schFn q).cr (nlBase A I γ 0) rfl (κA O I)) := G ⋙ Q.ι
    have hcl := GlobalTheory.T.crystalline_cocycle_closed G₁ D (RingHom.id A) s
      (fun T k hk x hx => dpow_vanish (G.obj T).property.1 k hk x hx)
    let G' : C ⥤ Q'.FullSubcategory := Q'.lift (G ⋙ Q.ι) fun T => ⟨(G.obj T).property.1, hG T⟩
    let Λ' : B.CLift G₁ D := precomp Λ₀ G'
    refine ⟨hcl.1 Λ₁, ?_⟩
    refine (hcl.2 Λ₁ Λ' (hcl.1 Λ₁) (hcl.1 Λ')).trans ?_
    have e1 : (CH.Mor.restrict (CH.modF (sP Q).A) G).pull 2 x =
        (CH.Mor.restrict (CH.modF (sP Q').A) G').pull 2 ((incl hle).o.pull 2 x) := by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rfl
    rw [e1, hx]
    rfl
  · intro y hy
    apply hb.1
    obtain ⟨h1, h2⟩ := hy _ (ObjectProperty.ιOfLE hle) (fun T => T.property.2) Λ₀
    have e : (incl hle).o.pull 2 y = (CH.Mor.restrict (CH.modF (sP Q).A) (ObjectProperty.ιOfLE hle)).pull 2 y := by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rfl
    rw [hx, e]
    exact h2.symm
end GlobalTheory.CompanionTheory.CrystallineFirstChernTorsionFree
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
theorem solution : ∀ {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {I : Ideal A} (γ : DividedPowers I) {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of O)) (l s : ℕ) (D : E.LineData X), sSup (𝒱D D) = ⊤ → ∃! z, IsFirstChernThickening (TS γ q l s {⊤}) D s z := by
  exact @GlobalTheory.CompanionTheory.CrystallineFirstChernTorsionFree.existsUnique_isFirstChernTorsionFree
