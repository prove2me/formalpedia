-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeTransfer.dlog_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:52:30.05769+00:00
-- url     : https://prove2.me/submissions/fe560bb4-2034-443f-95a7-045086dde706

import Mathlib
import Definitions.hex_90.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ConeSite
import Definitions.hex_d9.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ZeroC
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_04.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartRestrictPullBijective
import Definitions.hex_e5.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningFiltrationIsFil
import Definitions.hex_be.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepresentativeRestrict
import Definitions.hex_b9.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCupListRepresentative
import Definitions.hex_9d.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitLogRepresentativeCompat
import Definitions.hex_a8.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FilteredCochainExtendOfSurjective
import Definitions.hex_1f.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TopRepresentativeAdd
import Definitions.hex_2a.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueTopGradedRep
import Definitions.hex_96.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TopGradedRepRestrict
import Definitions.hex_b8.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TopGradedRepDerivationCompat
import Definitions.hex_a4.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TopGradedRepOpenCompat
import Definitions.hex_75.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjectiveChartAffineCoords
import Theorems.hex_04.hex_db.Thm_GlobalTheory_CompanionTheory_DPFil_isFil_sFil
import Theorems.hex_12.hex_c2.Thm_GlobalTheory_CompanionTheory_RepLifts_dlogC_eq
import Theorems.hex_9d.hex_01.Thm_GlobalTheory_CompanionTheory_RepLifts_plogK_mem
import Theorems.hex_c0.hex_97.Thm_GlobalTheory_CompanionTheory_RepLifts_rU_sub_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeTransfer
variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
  {Q : ObjectProperty (Thick (smFun X q))}
namespace GlobalTheory.CompanionTheory.ConeTransfer
theorem _root_.solution (s : ℕ) (ĝ : ∀ T : Q.FullSubcategory, T.obj.B) (hu : ∀ T, IsUnit (ĝ T))
    (hc : ∀ (T T' : Q.FullSubcategory) (f : T ⟶ T'), ĝ T' - f.hom.φ (ĝ T) ∈ T'.obj.J)
    (σ : ComposableArrows Q.FullSubcategory 1) : dlogC Q s ĝ σ ∈ (sFil Q 1).S _ := by
  have hF := GlobalTheory.CompanionTheory.DPFil.isFil_sFil Q
  choose v hv using hu
  obtain rfl : ĝ = fun T => (v T : T.obj.B) := funext fun T => (hv T).symm
  rw [hF.one]
  change (show (σ.obj (Fin.last 1)).obj.B from dlogC Q s (fun T => (v T : T.obj.B)) σ) ∈ (σ.obj (Fin.last 1)).obj.J
  rw [GlobalTheory.CompanionTheory.RepLifts.dlogC_eq s v σ]
  exact GlobalTheory.CompanionTheory.RepLifts.plogK_mem _ _ (GlobalTheory.CompanionTheory.RepLifts.rU_sub_mem v hc _)
end GlobalTheory.CompanionTheory.ConeTransfer
