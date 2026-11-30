-- Prove2me | solution 1 for Formalism.MainNotions.PrimeDegreeVariant.thetaUpInV0_level_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:41:14.741027+00:00
-- url     : https://prove2.me/submissions/24b3851c-0b41-4e87-90f3-32e7dde7662b

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism.BasicNotions MvPolynomial
open NumberField IsDedekindDomain
attribute [local instance] finiteLevelGroupFintype
attribute [instance] GSp.nacg GSp.ips GSp.fd
attribute [instance] Prov.nacgEE Prov.ipsEE Prov.fdEE
variable {D : D7} {X : BaseLevelRowSide D}
namespace Formalism.MainNotions.PrimeDegreeVariant
theorem _root_.solution (Y : Prov D X) (hc : D.ntypes.e0 ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g D.nd)))
    (h1 : Conclusion1 Y) (he : ExponentBlockSplitting Y) : ThetaUpInV0Side Y.sK := by
  intro μ y hy
  obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
  obtain ⟨-, -, -, -, -, hth, -⟩ := h1
  have he' : Y.actEE.asAlgebraHom D.ntypes.e0 = 1 := he
  have hcomm : ∀ (a : MonoidAlgebra ℂ (G0g D.nd)) (v : Y.EEK),
      Y.sK.thetaUp μ (Y.actEE.asAlgebraHom a v) = (Y.actAmb μ).asAlgebraHom a (Y.sK.thetaUp μ v) := by
    intro a
    refine MonoidAlgebra.induction_on (motive := fun a => ∀ v : Y.EEK,
      Y.sK.thetaUp μ (Y.actEE.asAlgebraHom a v) = (Y.actAmb μ).asAlgebraHom a (Y.sK.thetaUp μ v)) a ?_ ?_ ?_
    · intro m v
      rw [Representation.asAlgebraHom_of, Representation.asAlgebraHom_of]
      exact hth μ m v
    · intro a b ha hb v
      have ha' := ha v
      have hb' := hb v
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha', hb']
    · intro r a ha v
      have ha' := ha v
      rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.map_smul, ha']
  have hx := hcomm D.ntypes.e0 x
  rw [he', Module.End.one_apply] at hx
  show Y.sK.thetaUp μ x ∈ LinearMap.range (Y.sK.eOp μ)
  refine LinearMap.mem_range.mpr ⟨Y.sK.thetaUp μ x, ?_⟩
  rw [Y.sK.eOp_tie μ, dif_pos hc, Y.cen_tie μ]
  exact hx.symm
end Formalism.MainNotions.PrimeDegreeVariant
