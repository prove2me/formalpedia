-- Prove2me | solution 1 for GlobalTheory.ModelSecExt.app_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T18:45:17.589526+00:00
-- url     : https://prove2.me/submissions/019aac8e-0ba4-4434-92af-445a72421a70

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_c7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSmulSecNonzeroOnSpecialFibre
import Definitions.hex_36.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionLowerHeight
import Definitions.hex_28.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfSpecializesOfFinite
import Definitions.hex_29.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroLocusSectionPullbackExtends
import Theorems.hex_c9.hex_35.Thm_GlobalTheory_ModelSecExt_genericPoint_mem_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ModelSecExt
open GlobalTheory.PrimSec GlobalTheory.AbLaw
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
namespace GlobalTheory.ModelSecExt
theorem _root_.solution (M : TrueGeo.Model Y) (W : M.X.Opens) : Function.Injective (M.j.app W).hom := by
  haveI := M.ar.isIntegral
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  by_contra hne
  obtain ⟨y, hy⟩ := genericPoint_mem_range M
  have hb : M.X.basicOpen a ≠ ⊥ := fun h => hne ((basicOpen_eq_bot_iff a).1 h)
  obtain ⟨x, hx⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).1 hb
  have hη : genericPoint M.X ∈ M.X.basicOpen a := ((genericPoint_spec M.X).mem_open_set_iff (M.X.basicOpen a).isOpen).2 ⟨x, trivial, hx⟩
  have : y ∈ M.j ⁻¹ᵁ M.X.basicOpen a := by rw [Scheme.Hom.mem_preimage, hy]; exact hη
  rw [Scheme.preimage_basicOpen] at this
  change y ∈ Y.X.basicOpen ((M.j.app W).hom a) at this
  rw [ha, Scheme.basicOpen_zero] at this
  exact this
end GlobalTheory.ModelSecExt
