-- Prove2me | solution 1 for Formalism.IndefR.Cx.PrincipalLevelLattice.jEE_inner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:17:32.493186+00:00
-- url     : https://prove2.me/submissions/d57739a3-16f3-43b9-98a4-40e927b214a7

import Mathlib
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_54.hex_42.Def_Formalism_LocalToGlobal_IndefiniteReal_PrincipalLevelLattice
import Theorems.hex_d5.hex_b9.Thm_Formalism_IndefR_Cx_PrincipalLevelLattice_e_jEE
import Theorems.hex_de.hex_ee.Thm_Formalism_IndefR_Cx_PrincipalLevelLattice_majorant_at_base_place_eq_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx Formalism.IndefR.Cx.PrincipalLevelLattice
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A) {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (b : Bool)
variable {X b} {c : ℂ →+* ℂ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (X b)
namespace Formalism.IndefR.Cx.PrincipalLevelLattice
theorem _root_.solution (h2 : X.H2 cr b) (I : RowsId X b c E) (hn : 0 < X.nP b) (σ : K →+* ℂ) (hc : ∀ a, Bs.v0.embedding a = c (σ a))
    (x y : Fin ((lv (fc X.zs) b).dQ Bs.μ0) → K) :
    Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K _) (X.XE cr b) Bs.v0 x y = c ⟪jEE X cr b h2 I hn σ hc x, jEE X cr b h2 I hn σ hc y⟫_ℂ := by
  rw [majorant_at_base_place_eq_inner X cr b h2 hn, ← e_jEE X cr b h2 I hn σ hc, ← e_jEE X cr b h2 I hn σ hc, I.inner_e, ← mul_assoc,
    ← Complex.ofReal_mul, inv_mul_cancel₀ hn.ne', Complex.ofReal_one, one_mul]
end Formalism.IndefR.Cx.PrincipalLevelLattice
