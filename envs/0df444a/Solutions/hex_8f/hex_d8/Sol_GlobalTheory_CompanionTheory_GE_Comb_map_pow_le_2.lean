-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.GE.Comb.map_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T18:46:25.420385+00:00
-- url     : https://prove2.me/submissions/2aaa8523-b1d1-499b-8e49-a8d19bd8ff27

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
import Theorems.hex_13.hex_a7.Thm_GlobalTheory_CompanionTheory_GE_le_iff_secs_subset
import Theorems.hex_d0.hex_73.Thm_GlobalTheory_CompanionTheory_GE_secs_map_arrow
import Theorems.hex_eb.hex_0f.Thm_GlobalTheory_CompanionTheory_GE_secs_powSub
import Theorems.hex_c3.hex_e3.Thm_GroundTheory_Arith_SchemeCoh_app_smul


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
variable {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) [X.Over (Spec (.of A))]
namespace GlobalTheory.CompanionTheory.GE.Comb
theorem _root_.solution (hE : E.IsQuasicoherent) {D : Subobject E} (hD : QC D) (n : ℕ) :
    (Subobject.map D.arrow).obj (powSub I (D : X.Modules) n) ≤ powSub I E n := by
  rw [GlobalTheory.CompanionTheory.GE.le_iff_secs_subset]
  intro U
  rw [GlobalTheory.CompanionTheory.GE.secs_map_arrow, GlobalTheory.CompanionTheory.GE.secs_powSub I _ hD n _ U.2, GlobalTheory.CompanionTheory.GE.secs_powSub I _ hE n _ U.2]
  rintro _ ⟨y, hy, rfl⟩
  have hy' : y ∈ (Ideal.map (toFunctions (A := A) (U : X.Opens)) (I ^ n) • ⊤ :
      Submodule Γ(X, U) Γ((D : X.Modules), U)) := hy
  refine Submodule.smul_induction_on hy' ?_ ?_
  · intro r hr m _
    rw [Scheme.Modules.Hom.app_smul]
    exact Submodule.smul_mem_smul hr trivial
  · intro a b ha hb
    rw [map_add]
    exact add_mem ha hb
end GlobalTheory.CompanionTheory.GE.Comb
