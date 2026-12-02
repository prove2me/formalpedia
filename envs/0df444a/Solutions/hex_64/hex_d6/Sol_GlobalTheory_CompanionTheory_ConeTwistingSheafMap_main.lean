-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeTwistingSheafMap.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T11:27:30.13+00:00
-- url     : https://prove2.me/submissions/732e7c90-50b8-426d-9ebc-9c3ac163bd77

import Mathlib
import Definitions.hex_2e.hex_6b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_IsTautologicalLineAt
import Definitions.hex_a1.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLineDataTwistingSheaf
import Definitions.hex_eb.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsTwistingLineDataProjective
import Theorems.hex_5b.hex_6e.Thm_P2M_GlobalTheory_CompanionTheory_ConeTwistingSheafMap_comp___fc_7b7e50ba2409
import Theorems.hex_9d.hex_85.Thm_GlobalTheory_CompanionTheory_ConeTwistingSheafMap_pull_ratio
import Theorems.hex_bd.hex_0a.Thm_GlobalTheory_CompanionTheory_ConeTwistingSheafMap_range_fst_le
import Theorems.hex_6f.hex_c7.Thm_GlobalTheory_CompanionTheory_ConeTwistingSheafMap_uc_congr
import Theorems.hex_6b.hex_a3.Thm_GlobalTheory_CompanionTheory_LineCech_isLB_pullC
import Theorems.hex_d2.hex_5f.Thm_GlobalTheory_CompanionTheory_LineCech_uc_of_charts
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory.CompanionTheory.LineCech (pl pl_pl pl_congr pullC isLB_pullC toLine uc uc_of_charts fc Yc ι_fc)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeTwistingSheafMap
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type} [CommRing R] {N : ℕ}
namespace GlobalTheory.CompanionTheory.ConeTwistingSheafMap
theorem _root_.solution : ∀ {R : Type} [CommRing R] {X : Scheme.{0}} (N : ℕ) (i : X ⟶ PSpace R N), ∃ D : E.LineData X, IsTautologicalLineAt D N i := by
  intro R _ X N i
  let L := pullC (GlobalTheory.ProjSpace.O1 R N) i
  let hL : L.IsLB := isLB_pullC (GlobalTheory.ProjSpace.O1_isLB R N) i
  let t : ∀ j : Fin (N + 1), pullback i (chart R N j) ⟶ (L.U j).toScheme := fun j =>
    IsOpenImmersion.lift (i ⁻¹ᵁ GlobalTheory.ProjSpace.chart R N j).ι (pullback.fst i (chart R N j)) (range_fst_le i j)
  have ht : ∀ j, t j ≫ (L.U j).ι = pullback.fst i (chart R N j) := fun j => IsOpenImmersion.lift_fac _ _ _
  refine ⟨toLine L hL, ?_, fun j => t j ≫ Sigma.ι (fun j => (L.U j).toScheme) j, ?_⟩
  · exact IsZariskiLocalAtSource.sigmaDesc (P := @Etale) fun _ => inferInstance
  · have hs : ∀ j, (t j ≫ Sigma.ι (fun j => (L.U j).toScheme) j) ≫ (toLine L hL).f = pullback.fst i (chart R N j) :=
      fun j => by
        change (t j ≫ Sigma.ι (fun j => (L.U j).toScheme) j) ≫ fc L = _
        rw [Category.assoc, ι_fc, ht]
    refine ⟨hs, fun V j k a b h => ?_⟩
    have hca : (a ≫ t j) ≫ (L.U j).ι = a ≫ pullback.fst i (chart R N j) := by rw [Category.assoc, ht]
    have hcb : (b ≫ t k) ≫ (L.U k).ι = b ≫ pullback.fst i (chart R N k) := by rw [Category.assoc, ht]
    have hfc : ((a ≫ t j) ≫ Sigma.ι (fun j => (L.U j).toScheme) j) ≫ fc L =
        ((b ≫ t k) ≫ Sigma.ι (fun j => (L.U j).toScheme) k) ≫ fc L := by
      exact (comp_ι_fc L j (a ≫ t j)).trans (hca.trans (h.trans (hcb.symm.trans (comp_ι_fc L k (b ≫ t k)).symm)))
    have e : ⊤ ≤ ((a ≫ t j) ≫ (L.U j).ι) ⁻¹ᵁ (L.U j ⊓ L.U k) := fun v _ => by
      refine ⟨((a ≫ t j) v).2, ?_⟩
      change (((a ≫ t j) ≫ (L.U j).ι) v) ∈ L.U k
      rw [hca, h, ← hcb]
      exact ((b ≫ t k) v).2
    have h1 := uc_of_charts (L := L) (a ≫ t j) (b ≫ t k) hfc e
    have hx : ((a ≫ t j) ≫ (L.U j).ι) ≫ i = (a ≫ pullback.snd i (chart R N j)) ≫ chart R N j := by
      rw [hca, Category.assoc, Category.assoc, pullback.condition]
    have e2 : ⊤ ≤ ((a ≫ pullback.snd i (chart R N j)) ≫ chart R N j) ⁻¹ᵁ
        (GlobalTheory.ProjSpace.chart R N j ⊓ GlobalTheory.ProjSpace.chart R N k) := fun v hv => by
      rw [← hx]
      exact e hv
    have h2 : (uc hfc) = pl ((a ≫ pullback.snd i (chart R N j)) ≫ chart R N j) e2
        (GlobalTheory.ProjSpace.ratioUnit _ j k inf_le_left inf_le_right) := by
      rw [h1]
      change pl _ e (pl i _ ((GlobalTheory.ProjSpace.O1 R N).g j k)) = _
      rw [pl_pl, pl_congr hx]
      rfl
    rw [← pull_ratio j k _ e2, ← h2]
    have hfc' : (a ≫ t j ≫ Sigma.ι (fun j => (L.U j).toScheme) j) ≫ fc L =
        (b ≫ t k ≫ Sigma.ι (fun j => (L.U j).toScheme) k) ≫ fc L := by
      rw [← Category.assoc a, ← Category.assoc b]
      exact hfc
    exact congrArg Units.val (uc_congr (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm hfc' hfc)
end GlobalTheory.CompanionTheory.ConeTwistingSheafMap
