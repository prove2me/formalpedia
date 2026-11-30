-- Prove2me | solution 1 for LateralTheory.EtaleTrace.Cov.GenInPf.GenAwayEval_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:00:15.783658+00:00
-- url     : https://prove2.me/submissions/6bcfe55e-2d5f-401a-afbb-3c36c4377bd8

import Definitions.hex_05.hex_2d.Def_Development_EtaleCohomology_EtaleTrace_GenInPf
import Definitions.hex_62.hex_ca.Def_Development_EtaleCohomology_EtaleTrace_GenAwayEvalPf
import Theorems.hex_ef.hex_7e.Thm_LateralTheory_EtaleTrace_Cov_GenInPf_kHom_eq
import Theorems.hex_93.hex_12.Thm_LateralTheory_EtaleTrace_Cov_GenInPf_mk_eq_eval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov LateralTheory.EtaleTrace.Cov.GenInPf
variable {k : Type} [Field k] {N : ℕ}
namespace LateralTheory.EtaleTrace.Cov.GenInPf
theorem _root_.solution : GenAwayEval := by
  intro k _ X _ p N ι hp i h m g hg
  let φ : HomogeneousLocalization.Away (A k N) (MvPolynomial.X i) →+* X.functionField :=
    (X.presheaf.germ _ (genericPoint X) h).hom.comp
      ((ι.app _).hom.comp (Proj.awayToSection (A k N) (MvPolynomial.X i)).hom)
  have e : away ι (MvPolynomial.X i) (X_mem k N i) h m g hg =
      φ (HomogeneousLocalization.Away.mk (A k N) (X_mem k N i) m g hg) := rfl
  rw [e, mk_eq_eval, eval₂_comp_left]
  congr 1
  ext c
  exact (kHom_eq p ι hp i h c).symm
end LateralTheory.EtaleTrace.Cov.GenInPf
