-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeKillC.coneKillOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:41:23.724782+00:00
-- url     : https://prove2.me/submissions/9fe20ed8-1e1b-4acb-a62f-42ac17007730

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_6a.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBOfSub
import Theorems.hex_86.hex_0b.Thm_GlobalTheory_CompanionTheory_ConeKillC_cone_one
import Theorems.hex_f5.hex_69.Thm_GlobalTheory_CompanionTheory_ConeKillC_kill
import Theorems.hex_6a.hex_14.Thm_GlobalTheory_CompanionTheory_ConeKillC_pr_secM
import Theorems.hex_06.hex_12.Thm_GlobalTheory_CompanionTheory_ConeKillC_secM_eq
import Theorems.hex_93.hex_0c.Thm_GlobalTheory_CompanionTheory_ConeKillC_secM_nat
import Theorems.hex_63.hex_b2.Thm_GlobalTheory_CompanionTheory_ConeKillC_eH_shF
import Theorems.hex_a4.hex_c1.Thm_GlobalTheory_CompanionTheory_ConeKillC_sh_sub
import Theorems.hex_02.hex_f5.Thm_GlobalTheory_CompanionTheory_ConeKillC_shSy_desc
import Theorems.hex_38.hex_02.Thm_GlobalTheory_CompanionTheory_ConeKillC_Dat_desc
import Theorems.hex_93.hex_e6.Thm_CrystallineSemistableComparison_B_ClD_res
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeKillC
universe w
variable {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.ConeKillC
theorem _root_.solution : ConeKillOf := by
  intro hs
  unfold ConeKill
  intro R _ ι _ A B a hA hB oA oB ρ η hρ hρn hηn hη lam hlamn hlam n x hx
  let D : Dat A B := ⟨ρ, hρ, hρn⟩
  let N : ∀ (α : ι) (S : Finset ι), α ∈ S → NH (D.ad S) := fun α S hS => shN (ρ S) (hρ S) (η α S hS) (hη α S hS)
  let l : ∀ (α : ι) (S : Finset ι), α ∈ S → ((sh (A.K S)).H (a + 1) →ₗ[R] (B.K S).H (a + 1)) :=
    fun α S hS => (lam α S hS).comp (eH (A.K S) a)
  have hind : ∀ (S : Finset ι) (α α' : ι) (hS : α ∈ S) (hS' : α' ∈ S),
      secM (D.ad S) (N α S hS) (a + 1) (l α S hS) = secM (D.ad S) (N α' S hS') (a + 1) (l α' S hS') := by
    intro S α α' hS hS'
    exact secM_eq _ _ _ _ _ _ fun x hx hz => hlam α α' S hS hS' x (sh_cocycle x hx) hz
  let σ : ∀ S : Finset ι, S.Nonempty → (((shSy A).K S).H (a + 1) →ₗ[R] (D.sy.K S).H (a + 1)) :=
    fun S hS => secM (D.ad S) (N hS.choose S hS.choose_spec) (a + 1) (l _ S hS.choose_spec)
  have oneS : (shSy A).One (a + 1) := fun S hS j hj => sh_sub fun m hm => oA S hS m (by omega)
  have oneC : D.sy.One (a + 1) := fun S hS j hj =>
    cone_one (D.ad S) (N _ S hS.choose_spec) j (oB S hS j hj) (oneS S hS j hj)
  have hsec : ∀ S hS x, (D.m.φ S).mapH (a + 1) (σ S hS x) = x := fun S hS x => pr_secM _ _ _ _ x
  have hnat : ∀ {S T : Finset ι} (h : S ⊆ T) hS hT x,
      σ T hT (((shSy A).res h).mapH (a + 1) x) = (D.sy.res h).mapH (a + 1) (σ S hS x) := by
    intro S T h hS hT x
    have hα := hS.choose_spec
    have e := hind T hT.choose hS.choose hT.choose_spec (h hα)
    refine (congrArg (fun f => f (((shSy A).res h).mapH (a + 1) x)) e).trans ?_
    refine secM_nat (D.ad S) (D.ad T) (shF (A.res h)) (B.res h) (D.compat h) (N _ S hα) (N _ T (h hα)) (a + 1) (l _ S hα)
      (l _ T (h hα)) (fun x => hηn _ h hα a x) (fun y => ?_) x
    change lam _ T _ (eH (A.K T) a ((shF (A.res h)).mapH (a + 1) y)) = _
    rw [eH_shF]
    exact hlamn _ h hα _
  have surj := hs R ι D.sy (shSy A) D.m (a + 1) (D.desc hA hB) (shSy_desc hA) oneC oneS σ hsec hnat (n + 1)
  refine kill (D.ad ∅) (n + 1) surj x ?_
  change -((A.K ∅).d n x) = 0
  rw [hx, neg_zero]
end GlobalTheory.CompanionTheory.ConeKillC
