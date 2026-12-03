-- Prove2me | solution 1 for GlobalTheory.AnValSym.neg_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:12:21.906267+00:00
-- url     : https://prove2.me/submissions/e1c7e2e1-fea6-4789-95dd-eb94541ed3c4

import Mathlib
import Definitions.hex_86.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ThConst
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_4f.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AbelianHolomorphicFrameReadingConstOfFormsCancel
import Definitions.hex_36.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GeneratorReadingCorrMulInv
import Definitions.hex_4f.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GeneratorReadingPullbackPeriodRigid
import Definitions.hex_ee.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaConstSymmetricSquareEqOne
import Theorems.hex_6d.hex_0d.Thm_GlobalTheory_AnValSym_e_neg
import Theorems.hex_9e.hex_6c.Thm_GlobalTheory_AnValSym_hol_ptSecT
import Theorems.hex_e3.hex_be.Thm_GlobalTheory_AnVal_genRd_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.AnVal
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AnValSym
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : RigLB A} {x0 : Sp ℂ ⟶ S} {g : ℕ} (Φ : AnFr A L x0 g)
namespace GlobalTheory.AnValSym
theorem _root_.solution [IsCommMonObj A] (k : ℤ) (nu : LB.Gen (negLB A L.L k (Over.mk x0))) (hnu : nu.IsGen) :
    ∃ v : ℂ, v ≠ 0 ∧ ∀ z, Φ.GenRd (K := Fin 2)
      ![(snd (Over.mk x0) A).left, (snd (Over.mk x0) A ≫ (GrpObj.inv : A ⟶ A)).left] ![k, -k] nu
      (ptSecT A (Φ.e z)).left ![z, -z] v := by
  have hq : ∀ z, (ptSecT A (Φ.e z)).left ≫ (snd (Over.mk x0) A).left = (Φ.e z).left := fun z => by
    rw [← Over.comp_left]
    unfold ptSecT
    rw [lift_snd]
  have hq' : ∀ z, (ptSecT A (Φ.e z)).left ≫ (snd (Over.mk x0) A ≫ (GrpObj.inv : A ⟶ A)).left = (Φ.e (-z)).left :=
    fun z => by
      rw [← Over.comp_left, ← Category.assoc]
      unfold ptSecT
      rw [lift_snd, ← Hom.inv_def, e_neg Φ z]
  have hmap : ∀ (z : Fin g → ℂ) (i : Fin 2), (ptSecT A (Φ.e z)).left ≫
      (![(snd (Over.mk x0) A).left, (snd (Over.mk x0) A ≫ (GrpObj.inv : A ⟶ A)).left] : Fin 2 → _) i =
      (Φ.e ((![LinearMap.id, -LinearMap.id] : Fin 2 → (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)) i z)).left := by
    intro z i
    fin_cases i
    · simpa using hq z
    · simpa using hq' z
  have hper : ∀ gm ∈ Φ.lat, (∀ z, (ptSecT A (Φ.e (z + gm))).left = (ptSecT A (Φ.e z)).left) ∧
      ∀ i, (![LinearMap.id, -LinearMap.id] : Fin 2 → (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)) i gm ∈ Φ.lat := by
    intro gm hgm
    refine ⟨fun z => ?_, fun i => ?_⟩
    · rw [Φ.e_add, (Φ.e_ker gm).2 hgm, _root_.mul_one]
    · fin_cases i
      · simpa using hgm
      · simpa using Φ.lat.neg_mem hgm
  have hherm : ∀ z w, ∑ i, ((![k, -k] : Fin 2 → ℤ) i : ℂ) *
      hermForm Φ.Hm ((![LinearMap.id, -LinearMap.id] : Fin 2 → (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)) i z)
        ((![LinearMap.id, -LinearMap.id] : Fin 2 → (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)) i w) = 0 := by
    intro z w
    simp [Fin.sum_univ_two, hermForm, Matrix.mulVec_neg]
  obtain ⟨⟨v, hv, hR⟩, -⟩ := GlobalTheory.AnVal.genRd_const S A L x0 g Φ _ (Fin 2)
    ![(snd (Over.mk x0) A).left, (snd (Over.mk x0) A ≫ (GrpObj.inv : A ⟶ A)).left] ![k, -k] nu hnu g
    (fun z => (ptSecT A (Φ.e z)).left) ![LinearMap.id, -LinearMap.id] Φ.lat (hol_ptSecT Φ) hmap Φ.span hper hherm
  refine ⟨v, hv, fun z => ?_⟩
  have e2 : (fun i => (![LinearMap.id, -LinearMap.id] : Fin 2 → (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)) i z) = ![z, -z] := by
    funext i
    fin_cases i <;> simp
  have h2 := hR z
  rwa [e2] at h2
end GlobalTheory.AnValSym
