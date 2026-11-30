-- Prove2me | solution 1 for GlobalTheory.CongrOrbit.perFr_lact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:37:01.614827+00:00
-- url     : https://prove2.me/submissions/1eb64862-556b-4ce8-b8b6-3e765aa3a247

import Mathlib
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_4e.hex_98.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnifDom
import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_29.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsInvariantNatLengthLattice
import Definitions.hex_99.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UniformizationPeriodLatticeChange
import Definitions.hex_6e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DetOfTriangular
import Definitions.hex_c4.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsTangentModuleUniversalGroup
import Definitions.hex_f4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VerticalDerivativeInCoordinates
import Definitions.hex_a1.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CongruenceActionMemFrameOrbit
import Theorems.hex_67.hex_ab.Thm_GlobalTheory_PerMove_col_mul
import Theorems.hex_fc.hex_78.Thm_GlobalTheory_PerMove_emb_mulVec
import Theorems.hex_c2.hex_04.Thm_GlobalTheory_PerMove_hermC_unitary
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
open scoped Matrix
open GlobalTheory GlobalTheory.CongrOrbit
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CongrOrbit
theorem _root_.solution {r : ℕ} (X : Data E r) (x : Frame X.Ψ r) (γ : GL (Fin r) E)
    (hγ : ∀ u v, herm X.Gm ((γ : Matrix (Fin r) (Fin r) E) *ᵥ u) ((γ : Matrix (Fin r) (Fin r) E) *ᵥ v) =
      herm X.Gm u v) (v : Fin r → E) (τ : E →+* ℂ) (i : ℕ) :
    Formalism.L2.PjFree.perFr X (lact γ x) ((γ : Matrix (Fin r) (Fin r) E) *ᵥ v) τ i =
      Formalism.L2.PjFree.perFr X x v τ i := by
  have hm : ∀ τ : X.Ψ, mat (lact γ x) τ = (γ : Matrix (Fin r) (Fin r) E).map τ.1 * mat x τ := fun _ => rfl
  unfold Formalism.L2.PjFree.perFr
  simp only [hm, PerMove.emb_mulVec]
  split_ifs with h1 h2 h3 h4
  · have hu : IsUnit ((γ : Matrix (Fin r) (Fin r) E).map τ).det :=
      (Matrix.isUnit_iff_isUnit_det _).1 (γ.isUnit.map τ.mapMatrix)
    rw [Matrix.mul_inv_rev, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu,
      Matrix.mul_one]
  · rfl
  · rw [PerMove.col_mul, PerMove.hermC_unitary _ _ _ hγ]
  · rfl
  · rfl
end GlobalTheory.CongrOrbit
