-- Prove2me | solution 1 for Formalism.L2.Ker.TE.det_matT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:47:19.34899+00:00
-- url     : https://prove2.me/submissions/feec8918-23fa-4b46-b008-bc526154b813

import Mathlib
import Definitions.hex_11.hex_75.Def_Formalism_LocalToGlobal_KernelLattices_ThEquiv
import Definitions.hex_b0.hex_cf.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_AtZeroCompProdX
import Definitions.hex_1f.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivGen
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_b9.hex_83.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThEquivPOf
import Theorems.hex_57.hex_ae.Thm_Formalism_L2_Ker_TE_det_ufGL
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open Formalism.L2.Ker.TE
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
variable {K : Type} [Field K] {ι : Type} [Fintype ι] (emb : ι → E →+* K)
namespace Formalism.L2.Ker.TE
theorem _root_.solution (γ : UF E n) (τ : ι) : (matT emb γ τ).det = emb τ ((LinearEquiv.det γ.1 : Eˣ) : E) := by
  rw [← det_ufGL, RingHom.map_det]
  rfl
end Formalism.L2.Ker.TE
