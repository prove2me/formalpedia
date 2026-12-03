-- Prove2me | solution 1 for Formalism.L2.Col.isometry_unipotent_mod_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T07:49:08.777495+00:00
-- url     : https://prove2.me/submissions/5d87eee6-49df-423e-9fb4-44e783c9c8e7

import Mathlib
import Definitions.hex_f1.hex_15.Def_Formalism_GL3MeanSquares_RationalMatrixPrimeOrderBound
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_24.hex_f8.Def_Formalism_HermitianLattices_HermitianLatticesProofs_AutFinite
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Theorems.hex_80.hex_9d.Thm_Formalism_L2_Col_stab0
import Theorems.hex_56.hex_21.Thm_Formalism_L2_Col_isOfFinOrder_of_isom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module
open NumberField
variable {E V : Type} [Field E] [NumberField E] [StarRing E]
  [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
namespace Formalism.L2.Col
theorem _root_.solution (h : V →ₗ⋆[E] V →ₗ[E] E) (hsymm : h.IsSymm)
    (hpos : ∀ x : V, x ≠ 0 → 0 < Algebra.trace ℚ E (h x x))
    {N : Submodule (𝓞 E) V} (hN : Submodule.IsLattice E N)
    {w : Ideal (𝓞 E)} (hw : w ≠ ⊤) {g : ℕ} (hg : g.Prime) (hgw : (g : 𝓞 E) ∈ w)
    (hbig : finrank ℚ E * finrank E V + 1 < g) {γ : V ≃ₗ[E] V}
    (hγ : γ ∈ HermitianLatticesTheory.isom h) (hu : UnipMod w N γ) : γ = 1 := by
  have : Module.IsTorsionFree (𝓞 E) V := Module.IsTorsionFree.trans_faithfulSMul (𝓞 E) E V
  exact stab0 hw hN.fg hN.span_eq_top hg hgw hbig hu
    (isOfFinOrder_of_isom h hsymm hpos hN hγ hu.1)
end Formalism.L2.Col
