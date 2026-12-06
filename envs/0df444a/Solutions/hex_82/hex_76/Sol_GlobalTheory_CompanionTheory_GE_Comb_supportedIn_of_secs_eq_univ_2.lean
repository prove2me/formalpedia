-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.GE.Comb.supportedIn_of_secs_eq_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T18:43:53.144557+00:00
-- url     : https://prove2.me/submissions/6d82711f-df00-4421-b117-ac05d504f949

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
import Definitions.hex_d7.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectPullbackSections
import Definitions.hex_e0.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecsMapArrow
import Definitions.hex_ce.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSections
import Definitions.hex_ef.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesSubobjectStatement
import Definitions.hex_27.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperInfIdealSheavesStatement
import Definitions.hex_94.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesClosedSystem
import Theorems.hex_33.hex_98.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_univ
import Theorems.hex_4f.hex_d1.Thm_GroundTheory_Arith_SchemeCoh_mem_range_app_iff
import Theorems.hex_79.hex_8b.Thm_P2M_GroundTheory_Arith_SchemeCoh_surjective_cokernel___app_b58b74391d78


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Comb
noncomputable section
variable {X : Scheme.{0}} {E : X.Modules}
namespace GlobalTheory.CompanionTheory.GE.Comb
theorem _root_.solution (hE : E.IsQuasicoherent) {S : Subobject E} (hS : QC S) {T : Set X}
    (h : ∀ U : X.Opens, IsAffineOpen U → Disjoint (U : Set X) T → secs S U = Set.univ) :
    Scheme.Modules.SupportedIn (cokernel S.arrow) T := by
  haveI : E.IsQuasicoherent := hE
  haveI : (S : X.Modules).IsQuasicoherent := hS
  intro U hU s
  refine TopCat.Sheaf.eq_of_locally_eq' (⟨(cokernel S.arrow).presheaf, (cokernel S.arrow).isSheaf⟩ : TopCat.Sheaf Ab X)
    (fun i : {W : X.affineOpens // (W : X.Opens) ≤ U} => (i.1 : X.Opens)) U
    (fun i => homOfLE i.2) ?_ s 0 ?_
  · intro x hx
    obtain ⟨W, ⟨V, hV, rfl⟩, hxW, hWU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨⟨V, hV⟩, hWU⟩, hxW⟩
  · intro i
    rw [map_zero]
    have hd : Disjoint ((i.1 : X.Opens) : Set X) T := hU.mono_left i.2
    obtain ⟨y, hy⟩ := surjective_cokernel_π_app S.arrow i.1.2
      ((cokernel S.arrow).presheaf.map (homOfLE i.2).op s)
    have hmem : y ∈ secs S i.1 := by rw [h _ i.1.2 hd]; trivial
    rw [← hy]
    exact (mem_range_app_iff S.arrow i.1.2 y).1 hmem
end GlobalTheory.CompanionTheory.GE.Comb
