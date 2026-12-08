-- Prove2me | solution 1 for Formalism.L2.Col.vn_inv_natCast_re
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T05:45:11.515618+00:00
-- url     : https://prove2.me/submissions/a0e27b44-6d4a-4da5-a404-c2e200cb3492

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_fa.hex_84.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkMapInitMinor
import Definitions.hex_97.hex_c1.Def_Formalism_LocalToGlobal_Columns_TiedValNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
  (lam : X.Tau → DomWeight n) (L : DecoSet X.E n ST SG → Submodule (𝓞 X.E) (Sp X.E n)) (Λ : LevFam X.E X.K n SG)
namespace Formalism.L2.Col
theorem _root_.solution (m : ℕ) : (((m : ℕ) : ℂ)⁻¹).re = ((m : ℕ) : ℝ)⁻¹ := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
end Formalism.L2.Col
