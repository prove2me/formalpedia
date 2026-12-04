-- Prove2me | solution 1 for P2M_GlobalTheory_surjective_and_ker_unit_subscheme__42ef69d5183d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:39:26.836553+00:00
-- url     : https://prove2.me/submissions/59953ab5-b3ba-4fc4-8f55-c9a96fffc54f

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Theorems.hex_79.hex_ee.Thm_GlobalTheory_surjective_and_ker_of_isBaseChange
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_b1.hex_8a.Thm_GlobalTheory_QCoh_isBaseChange_pullbackSections
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB (resG_resG resG_self toMod)
open GlobalTheory.QCoh GlobalTheory.Twist
open GlobalTheory.ThickeningDetermines (secIdeal exists_mem_chart associated_germ_sec)
universe v
open GlobalTheory
variable {X : Scheme.{0}} {L : LB X} {F G : X.Modules}
namespace GlobalTheory
theorem _root_.solution (I : X.IdealSheafData) (F : X.Modules)
    [F.IsQuasicoherent] (W : X.affineOpens) :
    Function.Surjective
      (((Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app F).app W.1) ∧
    LinearMap.ker (appLinear
      ((Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app F) W.1) =
        I.ideal W • ⊤ := by
  have e : I.subschemeι ⁻¹ᵁ W.1 ≤ I.subschemeι ⁻¹ᵁ W.1 := le_rfl
  letI := appLEAlgebra I.subschemeι e
  letI := appLEModule I.subschemeι ((Scheme.Modules.pullback I.subschemeι).obj F) e
  have := appLE_isScalarTower I.subschemeι ((Scheme.Modules.pullback I.subschemeι).obj F) e
  have e₀ : algebraMap Γ(X, W.1) Γ(I.subscheme, I.subschemeι ⁻¹ᵁ W.1) =
      (I.subschemeι.app W.1).hom := congrArg CommRingCat.Hom.hom (I.subschemeι.appLE_eq_app)
  obtain ⟨h₁, h₂⟩ := surjective_and_ker_of_isBaseChange
    (isBaseChange_pullbackSections I.subschemeι F (W.2.preimage I.subschemeι) W.2 e)
    (e₀ ▸ I.subschemeι_app_surjective W)
  have e₁ : ∀ t, pullbackSections I.subschemeι F e t =
      ((Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app F).app W.1 t :=
    fun t => resM_self _ _
  refine ⟨fun u => (h₁ u).imp fun t ht => (e₁ t).symm.trans ht, ?_⟩
  rw [← I.ker_subschemeι_app W, ← e₀, ← h₂]
  ext t
  exact iff_of_eq (congrArg (· = 0) (e₁ t).symm)
end GlobalTheory
