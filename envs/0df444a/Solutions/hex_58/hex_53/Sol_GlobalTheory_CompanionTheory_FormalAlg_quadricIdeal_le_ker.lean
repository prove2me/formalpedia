-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.quadricIdeal_le_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:24:04.804502+00:00
-- url     : https://prove2.me/submissions/30a7b949-ab5f-42b2-8038-84fda99f53dd

import Mathlib
import Definitions.hex_73.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonzeroLocusSecMonoConst
import Definitions.hex_6f.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsIsoOfIsClosedImmersionOfThickenings
import Definitions.hex_a6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveAlgebraisationFormalCompleteLoca
import Definitions.hex_29.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsHomogeneousXPowMulAddXPowMul
import Definitions.hex_2c.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalSectionsCompatibleSystem
import Theorems.hex_2c.hex_cd.Thm_GlobalTheory_AmpleLocal_Sc_ratio
import Theorems.hex_10.hex_9d.Thm_GlobalTheory_ProjQuot_ideal_secIdeal_formSec
import Theorems.hex_1b.hex_bc.Thm_GlobalTheory_ProjSpace_On_isLB
import Theorems.hex_08.hex_25.Thm_GlobalTheory_ProjSpace_isAffineOpen_chart
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg
namespace GlobalTheory.CompanionTheory.FormalAlg
theorem _root_.solution {R : Type} [CommRing R] {M : ℕ} {T : Scheme.{0}} (ψ : T ⟶ PSpace R M)
    [QuasiCompact ψ] (F : MvPolynomial (Fin (M + 1)) R) (hF : F.IsHomogeneous 2)
    (h : ∀ i, (ψ.app (chart R M i)).hom (MvPolynomial.aeval (ratio R M i) F) = 0) :
    GlobalTheory.ThickeningDetermines.secIdeal (On_isLB R M (2 : ℕ)) (formSec 2 F hF) ≤ ψ.ker := by
  rw [← sup_eq_right]
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (fun i => ⟨chart R M i, isAffineOpen_chart R M i⟩) ?_ fun i => ?_
  · exact top_unique fun y _ => (exists_mem_chart R M y).elim fun i hi => TopologicalSpace.Opens.mem_iSup.2 ⟨i, hi⟩
  · rw [Scheme.IdealSheafData.ideal_sup, Pi.sup_apply, GlobalTheory.ProjQuot.ideal_secIdeal_formSec, sup_eq_right,
      Scheme.Hom.ker_apply, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact h i
end GlobalTheory.CompanionTheory.FormalAlg
