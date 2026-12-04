-- Prove2me | solution 1 for GlobalTheory.ZH.FibTorus.gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:10:31.761484+00:00
-- url     : https://prove2.me/submissions/b39cb4d4-420a-472d-a24d-367e9db43eee

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_4a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueIsRatio
import Definitions.hex_2c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsClosedImmersionBySectionsOfSpan
import Definitions.hex_fd.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsClosedImmersionAbelianPartBundleStatement
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_30.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EqOfWeightEq
import Definitions.hex_67.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPureWeightSectionNeZeroAtStatement
import Definitions.hex_d3.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPointTranslatePure
import Definitions.hex_00.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisUniqueMinAndSumsSeparated
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIsPowGrpSplitTorus
import Definitions.hex_1c.hex_09.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyTorusExtensionOfIsGt
import Definitions.hex_c6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusActionWeightedCharts
import Theorems.hex_8f.hex_ea.Thm_GlobalTheory_ZH_FibTorus_app_constFn
import Theorems.hex_89.hex_9a.Thm_GlobalTheory_ZH_FibTorus_exists_app_eq
import Theorems.hex_59.hex_18.Thm_GlobalTheory_ZH_FibTorus_isRatio_app
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_92.hex_bb.Thm_GlobalTheory_FunDescent_exists_app_eq
import Theorems.hex_16.hex_c6.Thm_GlobalTheory_SecRatio_existsUnique_isRatio
import Theorems.hex_ce.hex_00.Thm_GlobalTheory_ZH_FibPre_H_isLB
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.FibTorus
open GlobalTheory.ZJ
variable {k : Type} [Field k] (Φ : FibPre k)
namespace GlobalTheory.ZH.FibTorus
theorem _root_.solution {I : Type} {s : I → Φ.N₀.Sec} (hs : ImmBy Φ.E.B.hom Φ.N₀ s Set.univ) {s' : I → (Φ.H 1).Sec}
    (hf : ∀ i l, (s' i).f l = (Φ.D.q.left.app (Φ.N₀.U l)).hom ((s i).f l)) (a : I)
    {W : Φ.G.left.Opens} (hW : W = Φ.D.q.left ⁻¹ᵁ nonzeroLocus (s a)) (hW' : W ≤ nonzeroLocus (s' a))
    {r : I → Γ(Φ.G.left, W)} (hr : ∀ j, IsRatio (s' j) (s' a) W (r j)) {u : Γ(Φ.G.left, W)}
    (hu : HasWt Φ.D.i W u 0) :
    u ∈ Subring.closure (Set.range (Φ.G.hom.appLE ⊤ W le_top).hom ∪ Set.range r) := by
  subst hW
  obtain ⟨v, rfl⟩ := exists_app_eq Φ hu
  obtain ⟨-, r₀, hr₀, hc⟩ := hs.2 a trivial
  have hv : v ∈ Subring.closure _ := hc.ge trivial
  refine Subring.mem_comap.1 (Subring.closure_le.2 ?_ hv)
  rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩)
  · refine Subring.subset_closure (Or.inl ?_)
    rw [app_constFn]
    exact ⟨_, rfl⟩
  · refine Subring.subset_closure (Or.inr ⟨j, ?_⟩)
    exact (SecRatio.existsUnique_isRatio (Φ.H_isLB 1) _ _ _ hW').unique (hr j)
      (isRatio_app Φ (hf j) (hf a) (hr₀ j))
end GlobalTheory.ZH.FibTorus
