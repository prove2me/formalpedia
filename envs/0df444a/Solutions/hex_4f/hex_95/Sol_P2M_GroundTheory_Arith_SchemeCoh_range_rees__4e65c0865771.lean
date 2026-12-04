-- Prove2me | solution 1 for P2M_GroundTheory_Arith_SchemeCoh_range_rees__4e65c0865771
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:44:50.160416+00:00
-- url     : https://prove2.me/submissions/4cc89530-e735-4078-a6af-d78ab967d9b4

import Mathlib
import Definitions.hex_1f.hex_62.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalCechSmul
import Definitions.hex_85.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalAlgebra
import Definitions.hex_2e.hex_ca.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalBounds
import Theorems.hex_c2.hex_d4.Thm_P2M_GroundTheory_Arith_SchemeCoh_rees__coeff_d7d45acb68c7
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_f3.hex_d4.Thm_GroundTheory_Arith_SchemeCoh_reesCoefFam_cechH
import Theorems.hex_c7.hex_2f.Thm_GroundTheory_Arith_SchemeCoh_reesCoefFam_reesIncFam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
attribute [local instance] algebraOfOver reesCechModule
variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{u}}
  [X.Over (Spec (.of A))] {F : X.Modules} [F.IsQuasicoherent] (hF : IsCoherent F)
  {ι : Type u} (𝔘 : ι → X.Opens)
  (hU : ∀ (m : ℕ) (t : Fin (m + 1) → ι), IsAffineOpen (⨅ a, 𝔘 (t a))) [Finite ι] (p : ℕ)
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution :
    LinearMap.range (reesΦ I hF 𝔘 hU p) = reesFiltration I (smul_cechK_le I 𝔘 p (F := F)) := by
  ext P
  constructor
  · rintro ⟨x, rfl⟩ n
    change (reesΦ I hF 𝔘 hU p x).coeff n ∈ cechK I 𝔘 p n
    rw [reesΦ_coeff, reesCoefFam_cechH]
    exact ⟨_, rfl⟩
  · intro hP
    choose y hy using fun n => (hP n : P.coeff n ∈ cechK I 𝔘 p n)
    refine ⟨∑ n ∈ P.coeff.support, (reesIncFam I hF 𝔘 hU n).cechH p (y n), ?_⟩
    apply PolynomialModule.ext
    ext k
    rw [reesΦ_coeff, map_sum]
    simp_rw [reesCoefFam_reesIncFam]
    rw [Finset.sum_ite_eq']
    split_ifs with hk
    · exact hy k
    · exact (Finsupp.notMem_support_iff.1 hk).symm
end GroundTheory.Arith.SchemeCoh
