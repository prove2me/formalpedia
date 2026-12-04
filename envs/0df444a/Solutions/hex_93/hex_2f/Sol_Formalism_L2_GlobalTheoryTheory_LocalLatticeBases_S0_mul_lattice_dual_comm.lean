-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.mul_lattice_dual_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:52:37.042465+00:00
-- url     : https://prove2.me/submissions/f7a226c0-1d9e-46f2-bc2e-06c6bf47366e

import Definitions.hex_3f.hex_fc.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CongruenceNoKernelOfLevelZeroIdentities
import Definitions.hex_69.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_DiamondCommDistinctPlaces
import Definitions.hex_b6.hex_71.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_PSplitT
import Definitions.hex_c6.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_AdmissibleStabilisersOfCompatibleForms
import Definitions.hex_42.hex_8f.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_ComplexSpanBlockActionStable
import Definitions.hex_c7.hex_a8.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_LocalUnitaryOfMatchingZero
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_4d.hex_ba.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_PClassE
import Definitions.hex_7b.hex_32.Def_Formalism_LocalToGlobal_GlobalTheory_EqGlobOfHat
import Definitions.hex_77.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_NaturalTranslateAdelicFunction
import Theorems.hex_7a.hex_6a.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_hermitian_form_unitary_mul
import Theorems.hex_6f.hex_71.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_mem_mul_lattice_iff
import Theorems.hex_f7.hex_a2.Thm_Formalism_L2_GlobalTheoryTheory_Comp_mem_dl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
    (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E) (g : GL (Fin n) E) (hg : g ∈ UJ (σ : E →+* E) J)
    (L : Submodule (𝓞 E) (Fin n → E)) :
    mulLat (g : Matrix (Fin n) (Fin n) E) (Formalism.L2.GlobalTheoryTheory.Comp.dl σ J L) =
      Formalism.L2.GlobalTheoryTheory.Comp.dl σ J (mulLat (g : Matrix (Fin n) (Fin n) E) L) := by
  have hgi : Formalism.UG.cT (σ : E →+* E) ((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) * J *
      ((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) = J := (UJ (σ : E →+* E) J).inv_mem hg
  ext y
  rw [mem_mul_lattice_iff, Formalism.L2.GlobalTheoryTheory.Comp.mem_dl, Formalism.L2.GlobalTheoryTheory.Comp.mem_dl]
  constructor
  · intro h x' hx'
    rw [mem_mul_lattice_iff] at hx'
    have := h _ hx'
    rwa [hermitian_form_unitary_mul (σ : E →+* E) J _ hgi x' y] at this
  · intro h x hx
    have hx' : (g : Matrix (Fin n) (Fin n) E) *ᵥ x ∈ mulLat (g : Matrix (Fin n) (Fin n) E) L := ⟨x, hx, rfl⟩
    have := h _ hx'
    rw [← hermitian_form_unitary_mul (σ : E →+* E) J _ hgi] at this
    rwa [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec] at this
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
