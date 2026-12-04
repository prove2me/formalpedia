-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RepLifts.lg_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:57:24.688011+00:00
-- url     : https://prove2.me/submissions/64fc517b-b43a-4b84-8b12-f52bd146d30b

import Mathlib
import Definitions.hex_d9.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ZeroC
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_6e.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClassIndependent
import Definitions.hex_e4.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupListRepresentativeOfForms
import Definitions.hex_05.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechDOneZero
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_9d.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitLogRepresentativeCompat
import Theorems.hex_d1.hex_b3.Thm_GlobalTheory_CompanionTheory_RepLifts_rU_comp
import Theorems.hex_c0.hex_97.Thm_GlobalTheory_CompanionTheory_RepLifts_rU_sub_mem
import Theorems.hex_22.hex_33.Thm_GlobalTheory_CompanionTheory_RepLifts_map_sub_mem
import Theorems.hex_2a.hex_ba.Thm_GlobalTheory_CompanionTheory_RepLifts_plog_map_unit
import Theorems.hex_6c.hex_ec.Thm_GlobalTheory_CompanionTheory_ConeZcls_plog_mul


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
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RepLifts
open GlobalTheory.CompanionTheory.CupRep
variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
  {Q : ObjectProperty (Thick (smFun X q))}
open GlobalTheory.CompanionTheory.ConeZcls
namespace GlobalTheory.CompanionTheory.RepLifts
theorem _root_.solution (s : ℕ) (hs : ∀ T : Q.FullSubcategory, T.obj.pdPow s = ⊥) (v : ∀ T : Q.FullSubcategory, T.obj.Bˣ)
    (hv : ∀ (T T' : Q.FullSubcategory) (f : T ⟶ T'), (v T' : T'.obj.B) - f.hom.φ (v T) ∈ T'.obj.J)
    {T T' T'' : Q.FullSubcategory} (f : T ⟶ T') (g : T' ⟶ T'') :
    lg s v (f ≫ g) = g.hom.φ (lg s v f) + lg s v g := by
  unfold lg
  rw [rU_comp, plog_mul _ s (hs _) _ _ (map_sub_mem g.hom _ (rU_sub_mem v hv f)) (rU_sub_mem v hv g),
    plog_map_unit g.hom s _ (rU_sub_mem v hv f)]
end GlobalTheory.CompanionTheory.RepLifts
