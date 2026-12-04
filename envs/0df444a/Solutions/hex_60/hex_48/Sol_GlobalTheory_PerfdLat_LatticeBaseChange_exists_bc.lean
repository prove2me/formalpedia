-- Prove2me | solution 1 for GlobalTheory.PerfdLat.LatticeBaseChange.exists_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:29:54.748483+00:00
-- url     : https://prove2.me/submissions/5150219f-9367-4eb9-9dba-df9641e32465

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_5b.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BaseChangeClauseInhabited_ea626e8b773844a4
import Definitions.hex_36.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfThetaPhiInv
import Theorems.hex_95.hex_40.Thm_GlobalTheory_PerfdLat_LatticeBaseChange_isSMulRegular_mu
import Theorems.hex_85.hex_4e.Thm_GlobalTheory_PerfdLat_LatticeBaseChange_constHom_comp
import Theorems.hex_91.hex_97.Thm_GlobalTheory_PerfdLat_LatticeBaseChange_constHom_bcTate
import Theorems.hex_c0.hex_f6.Thm_GlobalTheory_PerfdLat_LatticeBaseChange_map_mu
import Theorems.hex_d7.hex_02.Thm_GlobalTheory_PerfdLat_LatticeBaseChange_tateMap_eps
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_bb.hex_a1.Thm_GlobalTheory_PerfdLat_ConstTate_constHom_comp
import Theorems.hex_14.hex_29.Thm_GlobalTheory_PerfdLat_tateMap_dualBaseChange
import Theorems.hex_12.hex_a7.Thm_GlobalTheory_Published_CycPerfd_Model_exists_muCompare
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.LatticeBaseChange
variable {p : ℕ} [Fact p.Prime]
variable (D : PrismData p) {S S' : CycPerfd p} [Algebra S.R S'.R] {α : Ainf p S.R →+* Ainf p S'.R}
namespace GlobalTheory.PerfdLat.LatticeBaseChange
theorem _root_.solution (h : S.Over S' α) (G : PDivGroup p S.R) (c : ConstTate (eps S) G) :
    ∃ bc : D.Cov G →ₛₗ[α] D.Cov (G.baseChange S'.R), Submodule.span (Ainf p S'.R) (Set.range bc) = ⊤ ∧
      ∀ m j, coord D (c.baseChange S'.R (muRoot_eps_of_over h)) (bc m) j = α (coord D c m j) := by
  obtain ⟨bc, h1, h2, h3⟩ := D.baseChange S S' α h
  obtain ⟨j, hj⟩ := CycPerfd.Model.exists_muCompare (p := p) S.R S'.R
  have he : D.map S' _ _ (constHom _ (bcTate S'.R (constGen p S.R))) (bc _ (D.e S)) = D.e S' := by
    rw [← D.eCoord_smul (D.map S' _ _ _ _)]
    suffices hs : D.eCoord S' (D.map S' _ _ (constHom _ (bcTate S'.R (constGen p S.R))) (bc _ (D.e S))) = 1 by
      rw [hs, one_smul]
    apply isSMulRegular_mu S'
    have h4 := congrArg (D.map S' _ _ (constHom _ (bcTate S'.R (constGen p S.R))))
      (h2 _ _ (constHom _ (eps S)) (D.l S))
    rw [← LinearMap.comp_apply (D.map S' _ _ _) (D.map S' _ _ _), ← D.map_comp, constHom_bcTate, ← tateMap_eps h j hj,
      ← constHom_comp, D.map_comp, LinearMap.comp_apply, h3 j hj, constHom_eps, constHom_eps, D.map_eps, D.map_eps,
      map_smulₛₗ, map_smul, map_mu h] at h4
    have h5 := congrArg (D.eCoord S') h4
    rw [map_smul, D.eCoord_smul_e] at h5
    exact h5.trans (mul_one _).symm
  refine ⟨(D.map S' _ _ (dualBaseChange S'.R G).hom).comp (bc G.dual), ?_, fun m i => ?_⟩
  · rw [LinearMap.coe_comp, Set.range_comp, ← Submodule.map_span, (h1 _).1, Submodule.map_top, LinearMap.range_eq_top]
    intro x
    refine ⟨D.map S' _ _ (dualBaseChange S'.R G).inv x, ?_⟩
    rw [← LinearMap.comp_apply, ← D.map_comp, Iso.hom_inv_id, D.map_id, LinearMap.id_apply]
  · rw [coord_apply, LinearMap.comp_apply, ← LinearMap.comp_apply (D.map S' _ _ _) (D.map S' _ _ _), ← D.map_comp,
      constHom_comp]
    change D.eCoord S' (D.map S' _ _ (constHom _ (tateMap _ _ S'.R (dualBaseChange S'.R G).hom
      (bcChar S'.R (c.t' i)))) _) = _
    rw [tateMap_dualBaseChange, ← constHom_bcTate, D.map_comp, LinearMap.comp_apply, ← h2, coord_apply,
      ← D.eCoord_smul (D.map S _ _ _ m), map_smulₛₗ, map_smul, he, D.eCoord_smul_e, D.eCoord_smul_e]
end GlobalTheory.PerfdLat.LatticeBaseChange
